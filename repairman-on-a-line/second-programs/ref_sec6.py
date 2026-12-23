# Referee test 3: section 6 of rep_a. Own code.
import random,math
from fractions import Fraction as Fr
from itertools import permutations
from core import *
# (a) example against the simple DP
y=[Fr(-1),Fr(-2),Fr(-5),Fr(2)]; p=[Fr(1,10),Fr(1,2),Fr(9,10),Fr(1,10)]
tab={o:cost_pair(o,y,p) for o in permutations(range(4))}; best=min(tab,key=tab.get)
print('optimum',[int(y[v]) for v in best],tab[best],'| order -1,2,-2,-5:',tab[(0,3,1,2)])
def forward(a,pa,b,pb,cellfn,naive=False):
    # states (i,j); entries key -> (K,u,v,order). a,b sorted distances. cellfn(u,v)->key
    s,t=len(a),len(b); tot=sum(pa)+sum(pb); lay={(0,0):{None:(Fr(0),Fr(0),Fr(0),())}}
    for d in range(s+t):
        for i in range(max(0,d-t),min(s,d)+1):
            j=d-i
            for key,(K,u,v,o) in lay.get((i,j),{}).items():
                served=sum(pa[:i])+sum(pb[:j])
                for side in (0,1):
                    if side==0 and i<s:
                        q=pa[i]; W=1+tot-served-q; K2=K+q*W*(a[i]+u-v); e=(K2,(1-q)*u,(1-q)*v+q*a[i],o+(('L',i),)); st=(i+1,j)
                    elif side==1 and j<t:
                        q=pb[j]; W=1+tot-served-q; K2=K+q*W*(b[j]-u+v); e=(K2,(1-q)*u+q*b[j],(1-q)*v,o+(('R',j),)); st=(i,j+1)
                    else: continue
                    kk=side if naive else cellfn(e[1],e[2])
                    cur=lay.setdefault(st,{}).get(kk)
                    if cur is None or e[0]<cur[0]: lay[st][kk]=e
    return min(lay[(s,t)].values(),key=lambda e:e[0])
r=forward([Fr(1),Fr(2),Fr(5)],p[:3],[Fr(2)],[p[3]],None,naive=True)
print('simple DP (cheapest partial order per (i,j,last side)) returns',r[3],'cost',r[0])
# (b) approximation scheme: result <= (1+eps) * optimum over skip-free orders
rng=random.Random(7); worst=0; N=0
for it in range(400):
    s=rng.randint(1,4); t=rng.randint(1,4); n=s+t
    a=sorted(Fr(rng.choice([rng.randint(1,9),rng.randint(1,500)])) for _ in range(s)); b=sorted(Fr(rng.choice([rng.randint(1,9),rng.randint(1,500)])) for _ in range(t))
    pa=[Fr(rng.choice([1,1,5,9,10]),10) if rng.random()<.7 else Fr(1,rng.randint(20,500)) for _ in a]; pb=[Fr(rng.choice([1,1,5,9,10]),10) if rng.random()<.7 else Fr(1,rng.randint(20,500)) for _ in b]
    eps=rng.choice([1.0,0.5,0.1]); d=eps/(2*n)
    cell=lambda u,v:(None if u==0 else math.floor(math.log(float(u))/math.log(1+d)),None if v==0 else math.floor(math.log(float(v))/math.log(1+d)))
    ex=forward(a,pa,b,pb,lambda u,v:(u,v))[0]      # exact: every (u,v) its own cell
    ap=forward(a,pa,b,pb,cell)[0]
    yy=[-v for v in a]+list(b); pp=pa+pb
    bf=min(cost_pair(o,yy,pp) for o in permutations(range(n)) if not has_skip(o,yy)) if n<=7 else ex
    assert ex==bf and ex<=ap<=ex*Fr(1+eps),('scheme',a,b,pa,pb,eps,float(ex),float(ap)); worst=max(worst,float(ap/ex-1)/eps); N+=1
print('approximation scheme: exact forward DP = brute force and result within 1+eps in',N,'instances; largest (ratio-1)/eps =',worst)
# (c) weighted remark
from itertools import product
pts=[10,-10,9]; w=[100,20,1]; pr=[Fr(1,5),Fr(1),Fr(1)]
def wc(o):
    tot=Fr(0)
    for act in product((0,1),repeat=3):
        q=Fr(1)
        for k2,v in enumerate(o): q*=pr[v] if act[k2] else 1-pr[v]
        if q==0: continue
        pos=0;tm=0;sm=0
        for k2,v in enumerate(o):
            if act[k2]: tm+=abs(pts[v]-pos);pos=pts[v];sm+=w[v]*tm
        tot+=q*sm
    return tot
print('weighted:',{tuple(pts[v] for v in o):str(wc(o)) for o in permutations(range(3))})
