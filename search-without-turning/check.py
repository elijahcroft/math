# own checks: searching a line or a star for a target with known distribution (exact fractions)
import random,time,sys
from fractions import Fraction as F
from itertools import permutations,product
rnd=random.Random(23)
def best(rays):
    """rays: list of [(distance, mass), ...] increasing. least expected time of any search, by going through all states (how far each ray is explored).
    every leg goes out to a mass point; the target is found on the way out; each leg out and back costs 2x for everything not found yet."""
    from functools import lru_cache
    ED=sum(d*m for r in rays for d,m in r); L=[len(r) for r in rays]
    @lru_cache(None)
    def V(u):
        if all(a==b for a,b in zip(u,L)): return F(0)
        left=sum(m for r,a in zip(rays,u) for _,m in r[a:]); b=None
        for i,r in enumerate(rays):
            g=F(0)
            for j in range(u[i],L[i]):
                g+=r[j][1]; c=r[j][0]*(left-g)+V(u[:i]+(j+1,)+u[i+1:]); b=c if b is None or c<b else b
        return b
    return ED+2*V((0,)*len(rays))
def noturn(rays):
    ED=sum(d*m for r in rays for d,m in r); p=[sum(m for _,m in r) for r in rays]
    return ED+2*min(sum(rays[i][-1][0]*sum(p[j] for j in o[k+1:]) for k,i in enumerate(o)) for o in permutations(range(len(rays))))
R=[(F(1,2),F(11,20)),(F(1),F(7,60))]; Lf=[(F(9,20),F(3,10)),(F(1),F(1,30))]
def forward(rays):
    mu=sum(r[-1][0] for r in rays)
    for r in rays:
        h=sum(m for _,m in r); l=r[-1][0]; f=F(0)
        for d,m in r:
            f+=m
            if f>(d+max(h*mu-l,0))/(d+mu-l): return False
    return True
print("1. two-arc example: forward biased",forward([R,Lf]),"| best without turning",noturn([R,Lf]),"| best of all",best([R,Lf]))
def crit(rays):
    a,b=rays; pa=sum(m for _,m in a); pb=sum(m for _,m in b)
    if pa/a[-1][0]<pb/b[-1][0]: a,b=b,a
    b1=a[-1][0]; f=F(0); xs=[(F(0),F(0))]
    for d,m in a[:-1]: f+=m; xs.append((d,f))
    g=F(0); ys=[]
    for d,m in b: g+=m; ys.append((d,g))
    return all((x+y)*(1-fx)>=(b1+y)*fy for x,fx in xs for y,fy in ys)
def rand(k,n):
    raw=[]
    for _ in range(k):
        t=rnd.randint(1,n); ds=sorted(rnd.sample(range(1,13),t)); raw.append([(F(d,rnd.choice([4,6]) if t==1 else 6),rnd.choice([1,2,3,8,20])) for d in ds])
    s=sum(m for r in raw for _,m in r); return [[(d,F(m,s)) for d,m in r] for r in raw]
t0=time.time(); N=bad=bad2=opt=fb=fbno=0
while time.time()-t0<35:
    r=rand(2,4); o=noturn(r)==best(r); c=crit(r); N+=1; opt+=o; bad+= o!=c; f=forward(r); fb+=f; fbno+= f and not o; bad2+= o and not f
print("   criterion (*) against the true optimum:",N,"cases, wrong",bad,"| forward biased",fb,"of which turning is better",fbno,"| optimal but not forward biased",bad2)
r=[[(F(1),F(9,10))],[(F(1,5),F(1,20)),(F(1),F(1,20))]]; print("2. van Ee example: no turning",noturn(r),"best",best(r),"| K_2(1/5)",F(1,5)*F(1,10)*19,"K_2(1)",F(1,10)*9)
t0=time.time(); N=ok=bad=only=0
while time.time()-t0<35:
    k=rnd.choice([2,3,3,4]); r=rand(k,3 if k<4 else 2)
    if rnd.random()<.6:                         # push mass outwards until the condition holds
        q=[]
        for a in r:
            p=sum(m for _,m in a); b=a[-1][0]; c=b*(1-p)/p if p<1 else F(0); f=F(0); z=[]
            for d,m in a:
                h=min(f+m,d/(d+c)) if d<b else p; z.append((d,h-f)); f=h
            q.append(z)
        r=q
    cond=True
    for a in r:
        p=sum(m for _,m in a); b=a[-1][0]; f=F(0)
        for d,m in a: f+=m; cond&= d*p*(1/f-1)>=b*p*(1/p-1) if f else True
    o=noturn(r)==best(r); N+=1; ok+=cond; bad+=cond and not o; only+=o and not cond
print("   2 to 4 rays:",N,"cases, condition holds",ok,"and turning is better",bad,"| not turning optimal without the condition",only)
