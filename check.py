"""Direct, deterministic small-case certificates and checks against the four layers.
Points -i are x_i, positive numbers are right points. No solver dependencies.
"""
if not __debug__:
    raise SystemExit("This checker requires assertions. Run without -O or -OO.")

from itertools import combinations
from math import comb
from collections import Counter

def config(*t):
    return frozenset(t)

def graph(m,left=3):
    X=config(*range(-left,0))
    Y=config(*range(1,m+1))
    V=list(map(frozenset,combinations(sorted(X|Y),3)))
    E={config(i,j) for i in X for j in Y}
    N=[sum(1<<j for j,b in enumerate(V) if a==b or (a^b) in E) for a in V]
    return X,Y,V,E,N

def groups(m):
    q=m//2
    X=config(-1,-2,-3)
    D=set()
    for i,group in [(-1,range(1,q+1)),(-2,range(q+1,m+1))]:
        D.update((X-{i})|{v} for v in group)
        D.update(config(i,v,w) for v,w in combinations(group,2))
    return D

def indices(mask):
    while mask:
        a=mask&-mask
        yield a.bit_length()-1
        mask-=a

def missing(V,N,D,closed=True):
    mask=(1<<len(V))-1
    for a in D:
        i=V.index(a)
        mask &= ~(N[i] if closed else N[i]^(1<<i))
    return set(V[i] for i in indices(mask))

def control():
    X,Y,V,E,N=graph(3)
    assert missing(V,N,{X,Y})==set()
    assert missing(V,N,{X,Y},False)=={X,Y}
    print("K3,3 closed missing 0, open missing X,Y")
    X,Y,V,E,N=graph(4)
    a,b,c=config(-1,-2,4),config(-1,1,4),config(-3,1,4)
    assert (a^b) in E and (a^c) not in E
    print("K3,4 label test symdiff",sorted(a^b),sorted(a^c))
    X,Y,V,E,N=graph(4,2)
    D={config(-1,1,2),config(-1,3,4),config(-1,-2,4),config(1,2,3)}
    assert not missing(V,N,D)
    D.remove(config(1,2,3))
    assert config(-2,1,2) in missing(V,N,D)
    print("K2,4 Fig.3 projected pairs unchanged after deleting 123, x2.12 uncovered")
    X,Y,V,E,N=graph(5)
    # Z=1234, B_5={12}. All six ZZ pairs covered by D0.
    # A_34,A_15,A_25,A_12 plus D0 handle all one-left and all-right.
    D={config(1,2,3),config(1,2,4),config(3,4,5),config(-1,-2,5),
       config(-3,1,5),config(-3,2,5),config(-1,3,4),config(-1,1,2)}
    miss=missing(V,N,D)
    assert miss and all(len(a&X)==2 for a in miss)
    print("K3,5 dropped D2 check: miss",sorted(sorted(a) for a in miss))
    for m in (4,5,6,7,8,9):
        X,Y,V,E,N=graph(m)
        D=groups(m)
        assert len(D)==(m+1)**2//4 and not missing(V,N,D)
        print('construction',m,len(D),'directly covered',len(V))

def exact(m,k):
    X,Y,V,E,N=graph(m)
    full=(1<<len(V))-1
    D=({X,Y} if m==3 else {X}|set(map(frozenset,combinations(Y,3))) if m==4 else
       {X,config(-2,-3,1),config(-3,2,3),config(-1,1,4),config(-1,1,5),
        config(1,2,3),config(2,4,5),config(3,4,5)})
    assert len(D)==k and not missing(V,N,D)
    if m==5:
        print("eight-selected",sorted(sorted(a) for a in D))
        assert missing(V,N,D-{config(1,2,3)})
        assert not any(missing(V,N,D-{a})==set() for a in D)
    counts=Counter()
    def exists(U,L,t):
        counts['nodes']+=1
        if not U:return True
        if t==0:return False
        # L is the set of available centers; cover a vertex with fewest possible centers.
        rows=[N[j]&L for j in indices(U)]
        branch=min(rows,key=int.bit_count)
        if not branch:return False
        # A union cannot exceed the sum of the t largest individual coverages.
        sizes=sorted(((N[i]&U).bit_count() for i in indices(L)),reverse=True)
        if sum(sizes[:t])<U.bit_count():
            counts['volume']+=1
            return False
        # Distinct centers needed for vertices with disjoint candidate sets.
        used=0
        n=0
        for row in sorted(rows,key=int.bit_count):
            if row&used:continue
            n+=1
            if n>t:
                counts['packing']+=1
                return False
            used|=row
        for i in indices(branch):
            L ^= 1<<i
            if exists(U&~N[i],L,t-1):return True
        return False
    assert not exists(full,full,k-1)
    print('exact',m,k,'vertices',len(V),dict(counts),flush=True)

if __name__=="__main__":
    control()
    for m,k in [(3,2),(4,5),(5,8)]:
        exact(m,k)
