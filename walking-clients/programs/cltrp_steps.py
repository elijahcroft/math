# Tests the steps of the wait-free proof by simulating paths from the definition (exact fractions).
import random, sys
from fractions import Fraction as F
def meet(t,x,d,side,s,v):
    # path x+d(T-t), T>=t. side +1: x'=s-vT ; side -1: x'=vT-s.  time of meeting (may be < t => None)
    T=(side*s-x+d*t)/(d+side*v)
    return T
def follow(t,x,h,instr,clients,v):
    """clients: dict id->(side,s,w) not yet met; instr: list of client ids at which to turn. returns weighted cost of meeting times"""
    cost=F(0); left=dict(clients); d=h; instr=list(instr)
    while True:
        T=None
        if instr:
            sd,s,w=clients[instr[0]]; T=meet(t,x,d,sd,s,v)
            assert T>=t
        for c,(sd,s,w) in list(left.items()):
            m=meet(t,x,d,sd,s,v)
            if m<t: raise ValueError("client passed")
            if T is None or m<=T:
                cost+=w*m; del left[c]
        if T is None: return cost
        x=x+d*(T-t); t=T; d=-d; instr.pop(0)
def trial(rng):
    v=rng.choice([F(11,10),F(3,2),F(2),F(5),F(20),1+F(rng.randint(1,50),10)])
    rho=(v-1)/(v+1); b=F(rng.randint(1,9)); xb=F(rng.randint(-9,9),10)
    p=F(rng.randint(1,5)); q=F(rng.randint(1,5))
    h=-1
    # random tight future
    t,x,d=b,xb,h; fut={}; instr=[]; doubles=0; n=rng.randint(0,5)
    for k in range(n):
        dt=F(rng.randint(1,20),rng.randint(1,7)); t+=dt; x+=d*dt
        kind=rng.choice("RLB"); ids=[]
        if kind in "RB": fut[f"R{k}"]=(1,v*t+x,F(rng.randint(1,5))); ids.append(f"R{k}")
        if kind in "LB": fut[f"L{k}"]=(-1,v*t-x,F(rng.randint(1,5))); ids.append(f"L{k}")
        if rng.random()<.6:
            z=None
            if kind=="B":
                z=f"R{k}" if d==1 else f"L{k}"; doubles+=1
            else: z=ids[0]
            instr.append(z); d=-d
    base=follow(b,xb,h,instr,fut,v)
    e=F(1,10**12)
    K=lambda dl: follow(b,xb+dl,h,instr,fut,v)-base     # shift dl from time b on
    kp=K(e)/e; km=-K(-e)/e
    assert K(e/2)==kp*e/2 and K(-e/2)==-km*e/2           # linear on each side
    assert kp<=km and ((kp<km)==(doubles>0))             # concave, strict iff a turn at a double meeting
    R=(1,v*b+xb,p); L=(-1,v*b-xb,q)
    full0=(p+q)*b+base
    # (i) meet right clients at b-e, then left
    c=dict(fut); c["L"]=L
    i=p*(b-e)+follow(b-e,xb+v*e,-1,instr,c,v)-full0
    assert i/e==-p+q*rho+(v-1)*kp
    # (ii) meet left clients at b-e, go right until the right clients are met, then left
    c=dict(fut); c["R"]=R
    ii=q*(b-e)+follow(b-e,xb-v*e,1,["R"]+instr,c,v)-full0
    assert ii/e==-q+p*rho-(v-1)*rho*km
    assert rho*i+ii<0
    # case 1: only right clients at b, either direction afterwards
    for et in (e,-e):
        phi=p*(b-et)+follow(b-et,xb+v*et,-1,instr,fut,v)-(p*b+base)
        lam=kp if et>0 else km
        assert phi/et==-p+(v-1)*lam
    # case 1': only left clients at b, direction -1 afterwards
    for et in (e,-e):
        phi=q*(b-et)+follow(b-et,xb-v*et,-1,instr,fut,v)-(q*b+base)
        lam=km if et>0 else kp
        assert phi/et==-q-(v+1)*lam
    return doubles
rng=random.Random(int(sys.argv[1])); N=int(sys.argv[2]); D=0
for _ in range(N): D+=trial(rng)>0
print("trials",N,"with turning doubles",D,"all steps hold")
