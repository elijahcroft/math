# second route, no F_u formula: win probability from the definition by conditioning on the reached score distribution on a fine rational grid?  Use symmetric sums instead:
# P(player i wins) computed as sum over subsets T of the opponents that score 0 of prod p * prod(1-p) * P(uniform on [u_i,1] beats independent uniforms on [u_j,1], j not in T)
from mpmath import mp, mpf, exp, quad, findroot
from itertools import combinations
mp.dps=40
p=lambda u:1-exp(u)*(1-u)
def win(i,u):
    o=[t for j,t in enumerate(u) if j!=i]; tot=mpf(0)
    for r in range(len(o)+1):
        for T in combinations(range(len(o)),r):
            z=mpf(1); live=[]
            for j,t in enumerate(o):
                if j in T: z*=p(t)
                else: z*=1-p(t); live.append(t)
            f=lambda s: mp.fprod([max(s-t,0)/(1-t) for t in live])/(1-u[i])
            cuts=sorted({u[i],mpf(1)}|{t for t in live if t>u[i]})
            # polynomial integrand on each piece: Gauss-Legendre exact
            tot+=z*sum(mp.quad(f,[a,b],method='gauss-legendre',maxdegree=4) for a,b in zip(cuts,cuts[1:]))
    return (1-p(u[i]))*tot
n=7; b=findroot(lambda u:p(u)**(n-1)*(1+(n-1)*exp(u))-1,mpf('0.844'))
u=[b,mpf('0.823')]+[mpf('0.8455')]*(n-2)
z=mp.fprod([p(t) for t in u]); w=[win(0,u),win(1,u),win(2,u)]
print("sum check",mp.nstr(w[0]+w[1]+(n-2)*w[2]+z,25))
print("payoffs*(n-1): equilibrium player",mp.nstr(n*w[0]+z-1,10),"player with 0.823",mp.nstr(n*w[1]+z-1,10),"each of the five",mp.nstr(n*w[2]+z-1,10))
print("average of the six partners",mp.nstr((n*w[1]+z-1+5*(n*w[2]+z-1))/6,10))
