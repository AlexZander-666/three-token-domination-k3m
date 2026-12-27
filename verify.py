"""Offline, serial rebuild of this archive. Uses only the Python standard library."""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
AX = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])[ \t]*$", re.M)

def need(value, message):
    if not value:
        raise ValueError(message)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def inventory():
    expected = {}
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        h, name = line.split('  ', 1)
        p = ROOT/name
        need(p.resolve().is_relative_to(ROOT) and p.is_file() and not p.is_symlink(), name)
        need(name not in expected and digest(p) == h, 'missing, duplicate, or altered file: '+name)
        expected[name] = h
    need({str(p.relative_to(ROOT)) for p in (ROOT/'formal'/'Token47').rglob('*') if p.is_file()} ==
         {k for k in expected if k.startswith('formal/Token47/')}, 'unexpected project source')
    return expected

def modules():
    sources = {'Token47.'+p.stem:p for p in sorted((ROOT/'formal'/'Token47').glob('*.lean'))}
    active, ordered = set(), []
    def visit(mod):
        if mod in ordered:
            return
        need(mod in sources and mod not in active, 'unknown or cyclic import: '+mod)
        active.add(mod)
        s = sources[mod].read_text()
        need(not re.search(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|native_decide|run_tac|implemented_by|extern)\b', s),
             'source inspection failed: '+mod)
        for dep in re.findall(r'^import (\S+)$', s, re.M):
            if not dep.startswith('Mathlib.'):
                visit(dep)
        ordered.append(mod)
        active.remove(mod)
    visit('Token47.Contract')
    need(set(ordered) == set(sources) and len(ordered) == 25, 'incomplete closure')
    return ordered

def check_axioms(s, targets):
    rows = AX.findall(s)
    need([n for n,_ in rows] == targets, 'incomplete, duplicate, or reordered audit')
    for name, fields in rows:
        atoms = [f.strip() for f in fields.split(',')] if fields else []
        need(set(atoms) <= ALLOWED and len(atoms) == len(set(atoms)), (name,atoms))
    return len(rows)

def validate(s, targets, ref):
    check_axioms(s, targets)
    need(s == ref, 'full type or definition text differs from baseline')

def negative_audit(s, targets):
    wrapped = s.replace('propext, Classical.choice, Quot.sound', 'propext,\n Classical.choice,\n Quot.sound', 1)
    need(wrapped != s, 'no multiline sample')
    check_axioms(wrapped, targets)
    spans = list(AX.finditer(s))
    a,b = spans[0].span()
    c,d = spans[1].span()
    faults = {
        'unexpected multiline axiom': wrapped.replace('\n Quot.sound', '\n sorryAx', 1),
        'truncated bracket': s[:b-1],
        'missing': s[:a]+s[b:],
        'duplicate': s[:b]+'\n'+s[a:],
        'wrong order': s[:a]+s[c:d]+s[b:c]+s[a:b]+s[d:],
        'wrong name':s.replace("'Token47.minimum'", "'Token47.notMinimum'",1),
        'definition body':s.replace('symmDiff p q =', 'symmDiff p p =', 1),
        'lemma type':s.replace('Token47.fiveCard : Token47.cost Token47.five = 8',
                               'Token47.fiveCard : Token47.cost Token47.five = 9',1),
        'top type':s.replace('Token47.minimum (m : ℕ) (hm : 3 ≤ m)',
                             'Token47.minimum (m : ℕ) (hm : 4 ≤ m)',1),
    }
    for name, bad in faults.items():
        need(s != bad, 'missing mutation for '+name)
        try:
            validate(bad, targets, s)
        except ValueError as err:
            print('rejected',name,str(err),flush=True)
        else:
            raise ValueError('accepted '+name)
    print('accepted complete multiline list; rejected',len(faults),'damaged reports')

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--packages', required=True, type=Path, help='existing .lake/packages directory')
    ap.add_argument('--out', type=Path, required=True, help='new directory, must not already exist')
    ap.add_argument('--fresh', action='store_true', help='also replay the transitive import tree of Statement')
    args = ap.parse_args()
    need(__debug__ and sys.version_info >= (3,10), 'use Python 3.10+ without optimization')
    os.chdir(ROOT/'formal')
    before = inventory()
    ordered = modules()
    out = (ROOT/args.out).resolve()
    lib = out/'lib'
    out.mkdir(parents=True,exist_ok=False)
    (lib/'Token47').mkdir(parents=True)
    tmp = out/'tmp'
    tmp.mkdir()
    print(dt.datetime.now(dt.timezone.utc).isoformat(),platform.platform(),sys.version,flush=True)
    env = {**os.environ, 'TMPDIR':str(tmp), 'GIT_OPTIONAL_LOCKS':'0', 'LEAN_NUM_THREADS':'1',
           'OMP_NUM_THREADS':'1', 'MKL_NUM_THREADS':'1', 'OPENBLAS_NUM_THREADS':'1'}
    for k in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_TRUST_LEVEL'):
        env.pop(k,None)
    def run(label, cmd, expect=0):
        started = time.monotonic()
        print(label,[str(x).replace(str(out),'<build>').replace(str(ROOT),'<source>').replace(str(args.packages.resolve()),'<packages>').replace(str(Path.home()),'<home>') for x in cmd],flush=True)
        result = subprocess.run(cmd,cwd=ROOT if cmd[0]==sys.executable else None,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (out/(label+'.log')).write_bytes(result.stdout)
        print(label,'exit',result.returncode,'elapsed',round(time.monotonic()-started,3),flush=True)
        text = result.stdout.decode()
        if result.returncode != expect:
            raise RuntimeError(label+' failed: '+text[:2000])
        return text
    lean = shutil.which('lean')
    checker = shutil.which('leanchecker')
    need(lean and checker,'put Lean and leanchecker on PATH')
    ver = run('version',[lean,'--version'])
    print(ver.strip())
    need('version 4.33.1,' in ver and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in ver,
         'unexpected Lean revision')
    prefix = Path(run('prefix',[lean,'--print-prefix']).strip())
    lean,checker = str(prefix/'bin/lean'),str(prefix/'bin/leanchecker')
    deps = json.loads((ROOT/'formal'/'lake-manifest.json').read_text())['packages']
    paths = [lib]
    for pkg in sorted(deps,key=lambda x:x['name']):
        path = (ROOT/args.packages/pkg['name']).resolve()
        git = ['git','--no-optional-locks','-C',str(path)]
        rev = run('rev-'+pkg['name'],git+['rev-parse','HEAD']).strip()
        need(pkg['type']=='git' and rev==pkg['rev'],pkg['name']+' checkout mismatch')
        dirty = run('status-'+pkg['name'],git+['status','--porcelain','--untracked-files=no'])
        need(not dirty,pkg['name']+' has tracked local changes')
        built = path/'.lake/build/lib/lean'
        print(pkg['name'],rev,'present',built.is_dir())
        if built.is_dir():
            need(not (built/'Token47').exists(),'unexpected overlapping module directory')
            paths.append(built)
    env['LEAN_PATH'] = os.pathsep.join(map(str,paths))
    print('isolated search path, roots',len(paths),flush=True)
    for name, log in [('check','direct'),('arithmetic','arithmetic'),('independent','independent')]:
        res = run(name,[sys.executable,'-IB',name+'.py'])
        need(res == (ROOT/(log+'.log')).read_text(), 'different certificate: '+name)
    print('Python certificates match',flush=True)
    lean_args = [lean,'-j1','-DwarningAsError=true']
    for mod in ordered:
        src = mod.replace('.','/')+'.lean'
        obj = lib/(mod.replace('.','/')+'.olean')
        run('build-'+mod,lean_args+['-o',str(obj),src])
        need(obj.is_file(),'missing object: '+mod)
    run('controls',lean_args+['../Controls.lean'])
    bound = run('bind',lean_args+['../Bind.lean'])
    check_axioms(bound, ['Token47.minimum'])
    audit = run('audit',lean_args+['../Audit.lean'])
    targets = re.findall(r'^#print axioms (\S+)$',(ROOT/'Audit.lean').read_text(),re.M)
    declared = ['Token47.'+name for p in sorted((ROOT/'formal'/'Token47').glob('*.lean'))
                for name in re.findall(r'^(?:@\[[^\]]+\] )?(?:lemma|theorem) (\w+)',p.read_text(),re.M)]
    need(len(set(targets))==len(targets)==168 and declared==targets, 'incomplete target list')
    validate(audit,targets,(ROOT/'expected-audit.txt').read_text())
    print('audit matched, theorem count',len(targets))
    negative_audit(audit,targets)
    fault = tmp/'WrongCost.lean'
    fault.write_text('import Token47.Statement\nopen Token47\nexample : cost five = 9 := by decide +kernel\n')
    err = run('wrong-cost',lean_args+[str(fault)],expect=1)
    need('WrongCost.lean:3:' in err and 'decide' in err and 'false' in err,'wrong rejection: '+err)
    for mod in ordered:
        response = run('replay-'+mod,[checker,'-v',mod])
        need(response.strip()=='replaying '+mod,'replay selection mismatch: '+response)
    if args.fresh:
        response=run('fresh',[checker,'-v','--fresh','Token47.Statement'])
        need(response.strip()=='replaying Token47.Statement with --fresh','wrong fresh target')
    need(before==inventory(),'sources changed during verification')
    print('PASS',len(ordered),'original modules compiled and replayed,',len(targets),
          'theorems audited, fresh =',args.fresh,dt.datetime.now(dt.timezone.utc).isoformat(),flush=True)

if __name__ == '__main__':
    main()
