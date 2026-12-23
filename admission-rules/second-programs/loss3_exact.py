"""Exact certificate: loss system, 3 servers, 3 classes, lump reward r_c at departure, rates l*mu_c."""
import itertools,sys
from mdp import *
F=Fr
def run(m,lam,mu,r,al):
    C=len(lam); S=[s for s in itertools.product(range(m+1),repeat=C) if sum(s)<=m]
    def e(s,c,d=1): return s[:c]+(s[c]+d,)+s[c+1:]
    def ev(s):
        o=[]
        for c in range(C):
            alts=[(0,s)]
            if sum(s)<m: alts.append((0,e(s,c)))
            o.append((lam[c],alts))
            if s[c]: o.append((s[c]*mu[c],[(-r[c],e(s,c,-1))]))
        return o
    idx,Cc,E=compile_model(S,lambda s:0,ev); V,g,pol=solve_float(S,Cc,E,al)
    V,g,ties,gap=solve_exact(S,Cc,E,al,pol)
    d={s:[V[idx[s]]-V[idx[e(s,c)]] for c in range(C)] for s in S if sum(s)<m}   # gain of accepting (reward form)
    return d,-g,ties,gap
if __name__=="__main__":
    par=(3,[F(2),F(200),F(1)],[F(50),F(20),F(1,2)],[F(1),F(5),F(5000)])
    for al in (F(0),F(1,100),F(1)):
        d,g,ties,gap=run(*par,al)
        print("alpha",al,"gain",g if al==0 else "","ties",ties,"smallest gap",float(gap))
        for s in sorted(d): print("  ",s,"accept:",["yes" if x>0 else "no" for x in d[s]],[round(float(x),4) for x in d[s]])
        if al==0: print("   exact class-1 gain at 000:",d[(0,0,0)][0]," at 001:",d[(0,0,1)][0])
