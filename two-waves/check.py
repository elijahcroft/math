# Rigorous check of the two-group example, in decimal arithmetic with all rounding on the safe side.
# Group shares p = (1/10, 9/10); an infected person of either group makes on average L[i][j] = b[i][j]*p[i] contacts with group i.
# If z_j is the share of group j infected in a wave with strength k: 1 - z_i = exp(-k * sum_j b[i][j] p_j z_j); b symmetric.
# Facts used: the wave size is the largest solution, it is increasing in k and in the susceptible shares;
#   y with G(y) <= y for a whole box above gives an upper bound (iterate from 1), y with G(y) >= y gives a lower bound.
from decimal import Decimal as D, getcontext, ROUND_DOWN, ROUND_UP
getcontext().prec=40; E=D(10)**-30
p=(D('0.1'),D('0.9')); b=((D(15),D('0.05')),(D('0.05'),D(40)/D(9)))
def G(y,s,k,up):                           # one step, rounded up or down
    out=[]
    for i in (0,1):
        x=k*sum(b[i][j]*p[j]*y[j] for j in (0,1)); x=x*(1+E) if up else x*(1-E)
        v=s[i]*(1-(-x).exp()*((1-E) if up else (1+E))); out.append(v+E if up else v-E)
    return out
def upper(s,k):                            # iterates from the top stay above the largest solution
    y=list(s)
    for _ in range(4000): y=G(y,s,k,True)
    return y
def lower(s,k,start):                      # verified: G(y) >= y in both coordinates, so the largest solution is above y
    y=[a-D(10)**-12 for a in start]; z=G(y,s,k,False); assert all(u>=v for u,v in zip(z,y)); return y
tot=lambda y:sum(a*c for a,c in zip(p,y)); one=(D(1),D(1))
# 1. At strength 0.74 the population is still above criticality, so the critical strength is larger and so is the first wave.
k=D('0.74'); u=upper(one,k); l=lower(one,k,u); s=[1-a for a in u]                     # s: lower bound for the susceptible shares
M=[[b[i][j]*p[j]*s[j] for j in (0,1)] for i in (0,1)]
assert M[0][0]>1                           # a matrix with non-negative entries has spectral radius at least each diagonal entry
print('strength 0.74: still above criticality (entry %.4f > 1), first wave alone infects at least %.4f of everybody'%(M[0][0],tot(l)))
# 2. At strength 0.4625 both waves together infect less.
k=D('0.4625'); u1=upper(one,k); l1=lower(one,k,u1); s=[1-a for a in l1]; u2=upper(s,D(1))
print('strength 0.4625: first wave at most %.4f, both waves together at most %.4f'%(tot(u1),tot(u1)+tot(u2)))
assert tot(u1)+tot(u2)<D('0.75')<D('0.87')<tot(l)
print('so ending the first wave exactly at herd immunity is not the best choice here')
