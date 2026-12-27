"""Second traversal, no import of the first verifier. Test inequalities
as written, with doubled terms (no floor/ceiling in the triangle tests)."""
if not __debug__:
    raise SystemExit("This checker requires assertions. Run without -O or -OO.")

from itertools import product

def panels(j):
    big=j==8
    delta={3:3,4:2,5:2}.get(j,1)
    q=j*j//4
    for z in range(1,10 if big else j+1):
        n=max(0,j-z)
        Z=z*(z-1)//2
        for d in range(3*z+1):
            for u in range(d+1):
                for w in range(z):
                    for c in ([0] if big else [0,1]):
                        if not big and j==z and c==0: continue
                        for R in range(z):
                            s=d+w+c+R+delta-z
                            if min(2*d+4*u+R-2*Z, 3*d-(9 if big else j+2*(j%2==0))*s)<0:continue
                            # force minimum triangle count independently
                            have=[t for t in range(d+1)
                                  if 3*t >= (9 if big else j+2*(j%2==0))*s
                                  and not (j==7 and s==2 and t<6)]
                            if not have:continue
                            for a in range(Z+1):
                                if 3*u < (z+2*(z%2==0))*(a-z*z//4):continue
                                if 2*(Z-a)>6*(d-have[0])+R:continue
                                if 2*(a+z*w+2*(d-u)-s-z*z//4)<z*n:continue
                                if not big and c==0 and a+q+s>z*(j-3)+2*R+n*(n-1)//2:continue
                                yield (j,z,w,c,s,d,R,u,a)

def independent():
    found=set()
    for j in range(3,9):
        for row in panels(j):
            found.add(row)
            _,z,w,c,s,d,R,u,a=row
            assert R==0
            if 3*u<z*((z-d+u)//2):continue
            n=j-z
            x=j*j//4+s-a-n*(n-1)//2
            if d==u:
                assert w==1 and x>=2 and x*(x-1)//2>z*(z-1)//2-a
                continue
            assert 3*u+d-u==z*(z-1)//2
            assert w==0 and n==2 and x>z and j*j//4+s-a>2*(d-u)
    print("independent rows",len(found))
    for t in sorted(found):print(*t)
    from pathlib import Path
    ref={tuple(map(int,l.split()[:9])) for l in Path('arithmetic.log').read_text().splitlines()
         if l and l[0].isdigit()}
    assert found==ref
    print("second traversal agrees")

if __name__=='__main__':independent()
