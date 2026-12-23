# Section 5 construction, integer version: k heavies of weight d, r voters of weight e, m unit voters; quota ceil(q*W)
from ev import E_fft
from math import comb, sqrt, ceil
def bin(k,q,j): return comb(k,j)*q**j*(1-q)**(k-j)
for (k,d,r,e,m,q) in [(10,1110,3,300,300,.37),(10,2220,3,600,300,.37),(10,1000,0,0,200,.3),
                      (10,1100,10,900,300,.11),(21,1000,2,500,300,.5),(100,1000,0,0,300,.5)]:
    cl=[(k,d)]+([(r,e)] if r else [])+[(m,1)]; W=k*d+r*e+m; Q=ceil(q*W-1e-9)
    E,s,dev=E_fft(cl,Q); j=ceil(k*q-1e-12); pred=bin(k,q,j)*(1-q)**r; Dm=d/W
    print(f"k={k} j={j} r={r} m={m} q={q} D={Dm:.4f}: s={m/W:.4f} P(light pivot)={m*s[-1]:.4f} proof's bound P(Bin=j)(1-q)^r={pred:.4f} E={E:.4f} 2(P-s)={2*(m*s[-1]-m/W):.4f} E*sqrt(q/D)={E*sqrt(min(q,1-q)/Dm):.3f}",flush=True)
