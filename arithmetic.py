"""Integer certificate for Section 4 of the accompanying paper (paper/main.tex). Python 3, standard library only.
The bin 8 denotes every m >= 8, not just m = 8.
"""
if not __debug__:
    raise SystemExit("This checker requires assertions. Run without -O or -OO.")

from itertools import product

def P(n): return n*(n-1)//2
def M(n): return n*n//4
def K(n): return n+2*(1-n%2)

def raw(j,bonus=True,shadow=True,incidence=True,delta_override=None):
    delta={3:3,4:2,5:2}.get(j,1)
    if delta_override is not None: delta=delta_override
    for z in range(1,(j if j<8 else 9)+1):
        n=max(j-z,0)
        for w,c in product(range(z),([0] if j==8 else [1] if j==z else [0,1])):
            for s in range(w+c+delta-z,3*z+1):
                t=max(0,3*s if j==8 else (K(j)*s+2)//3,
                      6 if bonus and j==7 and s==2 else 0)
                for d in range(t,z+s-w-c-delta+1):
                    R=z+s-w-c-delta-d
                    for u in range(d+1):
                        if 2*P(z)>2*d+4*u+R:continue
                        low=max(0,M(z)+(z*n+1)//2+s-z*w-2*(d-u))
                        if shadow:low=max(low,P(z)-3*(d-t)-R//2)
                        high=min(P(z),M(z)+3*u//K(z))
                        if incidence and not c and j<8:
                            high=min(high,z*(j-3)+2*R-M(j)-s+P(n))
                        for a in range(low,high+1):
                            yield j,z,w,c,s,d,R,u,a

def obstruction(row):
    j,z,w,c,s,d,R,u,a=row
    if R==0 and 3*u<z*((z-d+u)//2):
        return "local"
    if row==(6,4,0,0,1,4,0,1,3):
        return "outside"
    if j==7 and (z,w,c,s,d,R,u)==(5,1,0,1,4,0,4) and a in (7,8):
        return "inside"
    return None

def main():
    print("j z w c s d R u a   obstruction")
    for j in range(3,9):
        rows=list(raw(j))
        for row in rows:
            reason=obstruction(row)
            print(*row,reason)
            assert reason
        assert len(rows)==[0,0,0,3,5,1][j-3]
        print("bin",j, "raw",len(rows),"unresolved",0)
    # The explicit 8-set at m=5 must survive when the budget is raised from 7 to 8.
    witness=(5,4,0,1,1,3,0,2,5)
    assert witness not in list(raw(5))
    assert witness in list(raw(5,delta_override=1)) and not obstruction(witness)
    for flag in ("bonus","shadow","incidence"):
        residuals=[row for j in range(3,9) for row in raw(j,**{flag:False})
                   if not obstruction(row)]
        assert residuals
        print("remove",flag, "unresolved",len(residuals),"first",residuals[0])
    print("OK")
if __name__=='__main__':main()
