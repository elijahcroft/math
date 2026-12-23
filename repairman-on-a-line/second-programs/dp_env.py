# Dynamic program over skip-free orders: state (i,j) = i nearest left and j nearest right clients served.
# Cost-to-go of a suffix order rho from prefix mean m is A(rho) - B(rho)*m ; keep the lower envelope over m in [-a_i, b_j].
# mode 'check': exact (Fractions), compares with brute force over all skip-free orders.  mode 'size': floats, reports envelope sizes.
import sys,random
from fractions import Fraction as Fr
from itertools import permutations
from core import *
def envelope(lines,lo,hi):
    # lines (A,B): value A - B*m. lower envelope on [lo,hi]; exact arithmetic works with Fractions or floats
    if lo==hi:
        return [min(lines,key=lambda l:l[0]-l[1]*lo)]
    lines=sorted(set(lines),key=lambda l:(l[1],l[0]))   # slope -B decreasing: order of the lower envelope from left to right
    st=[]
    for A,B in lines:
        if st and st[-1][1]==B: continue                  # same slope, larger A
        while len(st)>=2:
            (A1,B1),(A2,B2)=st[-2],st[-1]
            # x12=(A2-A1)/(B2-B1), x13=(A-A1)/(B-B1), denominators positive; l2 is useless if x13<=x12
            if (A-A1)*(B2-B1)<=(A2-A1)*(B-B1): st.pop()
            else: break
        st.append((A,B))
    # clip to [lo,hi]
    out=[]
    for k,(A,B) in enumerate(st):
        l=lo if k==0 else (st[k][0]-st[k-1][0])/(st[k][1]-st[k-1][1])
        r=hi if k==len(st)-1 else (st[k+1][0]-st[k][0])/(st[k+1][1]-st[k][1])
        if max(l,lo)<=min(r,hi): out.append((A,B))
    return out
def solve(a,pa,b,pb,zero,one):
    s,t=len(a),len(b); tot=sum(pa)+sum(pb)
    env={(s,t):[(zero,zero)]}; K=1
    for i in range(s,-1,-1):
        for j in range(t,-1,-1):
            if (i,j)==(s,t): continue
            served=sum(pa[:i])+sum(pb[:j]); L=[]
            if i<s:
                W=one+tot-served-pa[i]
                for A,B in env[(i+1,j)]: L.append((A+pa[i]*(-a[i])*(-W-B), -pa[i]*W+(1-pa[i])*B))
            if j<t:
                W=one+tot-served-pb[j]
                for A,B in env[(i,j+1)]: L.append((A+pb[j]*b[j]*(W-B), pb[j]*W+(1-pb[j])*B))
            lo=-a[i-1] if i else zero; hi=b[j-1] if j else zero
            env[(i,j)]=envelope(L,lo,hi); K=max(K,len(env[(i,j)]))
    return env[(0,0)][0][0],K
mode=sys.argv[1]; rng=random.Random(int(sys.argv[2]))
if mode=='check':
    ok=0
    for it in range(int(sys.argv[3])):
        s=rng.randint(1,4); t=rng.randint(1,4)
        a=sorted(rng.sample(range(1,40),s)); b=sorted(rng.sample(range(1,40),t))
        pa=[Fr(rng.randint(1,10),10) for _ in a]; pb=[Fr(rng.randint(1,10),10) for _ in b]
        y=[Fr(-v) for v in a]+[Fr(v) for v in b]; p=pa+pb
        best=min(cost_pair(o,y,p) for o in permutations(range(s+t)) if not has_skip(o,y))
        v,K=solve([Fr(v) for v in a],pa,[Fr(v) for v in b],pb,Fr(0),Fr(1)); assert v==best,(a,b,pa,pb,v,best); ok+=1
    print('exact check: DP value equals brute-force minimum over skip-free orders in',ok,'instances')
else:
    for n in (10,20,40,80,120):
        mx=0;tot=0;R=int(sys.argv[3])
        for it in range(R):
            s=n//2;t=n-s
            a=sorted(rng.random()*100 for _ in range(s)); b=sorted(rng.random()*100 for _ in range(t))
            f=rng.choice([lambda:rng.random(),lambda:0.5,lambda:rng.choice([0.05,0.95]),lambda:rng.random()**4])
            pa=[min(1.0,max(1e-3,f())) for _ in a]; pb=[min(1.0,max(1e-3,f())) for _ in b]
            v,K=solve(a,pa,b,pb,0.0,1.0); mx=max(mx,K); tot+=K
        print('n',n,'instances',R,'largest envelope',mx,'mean of largest',round(tot/R,2))
