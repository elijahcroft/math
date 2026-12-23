# Theorem E: the middle shop hops just left of its neighbour. The formula for its new share against the exact solver, and the sign rule
from check import *
def R(s,g):
    r=F(0)
    for _ in range(s): r=1/(2+F(2)/g-r)
    return r
bad=cnt=0
for n in (4,6,8,10,14):
    m=n//2
    for g in (F(2*m-3,2),F(m*m),F(n**3,12),F(n**3,12)+n*n,F(3*n**3),F(6*n**4)):
        xs=cand(n,g); lm=xs[m-1]-(xs[m-2] if m>1 else 0); rest=xs[:m-1]+xs[m:]
        om=g*(1-R(m-1,g))+2; ka=(g-m+2)/(g*(m-1)); Om=(1+1/g)*om+1; Den=ka*(g+om)+Om
        eta=lm*(2+om/g)/Den; De=lm*(Om/g-ka)/Den; H=g*(g-2*m+3)-(m-1)*(g+1)*om
        cnt+=1; bad+= share_of(rest,xs[m-2]-eta,g)!=lm+De or (De>0)!=(H<0)
print('formula and sign rule, exact cases',cnt,'failures',bad)
