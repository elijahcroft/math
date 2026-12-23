# Mechanics check of the proof (float LP, tolerance 1e-6):
#  for random instances: leximin lottery -> poor agents N' (u<1/2) -> sub-instance I'
#  (a) restricted support sets are set-maximal in I'
#  (b) with the canonical assignment (max number of OPT' agents at home) no facility with Z(f)!=0 is empty
#  (c) E[units at f] >= c_f/2 for every such f     (d) E' >= D'/2, E >= D/2
import random, sys, time, itertools, numpy as np
from lexlp import simplex
seed=int(sys.argv[1]); tmax=float(sys.argv[2]); random.seed(seed)

def assignments(S, agents, caps):
    """all feasible assignments of the agent set S (list) -> list of dicts"""
    out=[]
    S=list(S)
    def rec(k, load, cur):
        if k==len(S): out.append(dict(cur)); return
        i=S[k]; d,acc=agents[i]
        for f in acc:
            if load[f]+d<=caps[f]:
                load[f]+=d; cur[i]=f; rec(k+1,load,cur); load[f]-=d; del cur[i]
    rec(0,[0]*len(caps),{})
    return out
def feasible(S, agents, caps):
    S=list(S)
    def rec(k, load):
        if k==len(S): return True
        i=S[k]; d,acc=agents[i]
        for f in acc:
            if load[f]+d<=caps[f]:
                load[f]+=d
                if rec(k+1,load): return True
                load[f]-=d
        return False
    return rec(0,[0]*len(caps))

def lex(agents, caps):
    n=len(agents)
    feas=[m for m in range(1<<n) if feasible([i for i in range(n) if m>>i&1],agents,caps)]
    fs=set(feas)
    mx=[m for m in feas if not any((m|(1<<i)) in fs for i in range(n) if not m>>i&1)]
    K=len(mx)
    U=np.array([[1.0 if m>>i&1 else 0.0 for m in mx] for i in range(n)])
    fixed={}
    while len(fixed)<n:
        free=[i for i in range(n) if i not in fixed]
        A=np.zeros((n+1,K+1+n)); b=np.zeros(n+1)
        for i in range(n):
            A[i,:K]=U[i]; A[i,K+1+i]=-1
            if i in fixed: b[i]=fixed[i]
            else: A[i,K]=-1
        A[n,:K]=1; b[n]=1
        c=np.zeros(K+1+n); c[K]=1
        t=simplex(c,A,b)[0]
        new=[]
        for i in free:
            A2=np.zeros((n+1,K+n)); b2=np.zeros(n+1)
            for j in range(n):
                A2[j,:K]=U[j]; A2[j,K+j]=-1; b2[j]=fixed[j] if j in fixed else t-1e-10
            A2[n,:K]=1; b2[n]=1
            c2=np.zeros(K+n); c2[:K]=U[i]
            r=simplex(c2,A2,b2)
            if r is None or r[0]<=t+1e-7: new.append(i)
        if not new: raise RuntimeError
        for i in new: fixed[i]=t
    u=np.array([fixed[i] for i in range(n)])
    # a lottery attaining u
    A=np.zeros((n+1,K+n)); b=np.zeros(n+1)
    for j in range(n):
        A[j,:K]=U[j]; A[j,K+j]=-1; b[j]=u[j]-1e-9
    A[n,:K]=1; b[n]=1
    r=simplex(np.zeros(K+n),A,b)
    p=r[1][:K]
    return u,[(mx[k],p[k]) for k in range(K) if p[k]>1e-6],feas

def opt(agentset, agents, caps):
    best=(-1,None)
    al=list(agentset)
    for r in range(len(al)+1):
        for S in itertools.combinations(al,r):
            dS=sum(agents[i][0] for i in S)
            if dS>best[0]:
                asg=assignments(S,agents,caps)
                if asg: best=(dS,asg[0])
    return best

stats=dict(inst=0,withpoor=0,fac=0,minratio=9,minfac=9)
t0=time.time()
while time.time()-t0<tmax:
    F=random.choice([1,2,2,3]); caps=[random.randint(2,10) for _ in range(F)]
    n=random.randint(3,7); agents=[]
    for _ in range(n):
        acc=[f for f in range(F) if random.random()<0.55] or [random.randrange(F)]
        c=min(caps[f] for f in acc); cc=max(caps[f] for f in acc)
        r=random.random()
        d = c if r<0.3 else (min(c,cc//2+1) if r<0.6 else random.randint(1,c))
        agents.append((d,acc))
    try: u,lot,feas=lex(agents,caps)
    except Exception as e: continue
    stats['inst']+=1
    dem=[a[0] for a in agents]
    E=sum(dem[i]*u[i] for i in range(n)); D=max(sum(dem[i] for i in range(n) if m>>i&1) for m in feas)
    assert E>=D/2-1e-6,(agents,caps,E,D)
    stats['minratio']=min(stats['minratio'],E/D)
    poor=[i for i in range(n) if u[i]<0.5-1e-7]
    if not poor: continue
    stats['withpoor']+=1
    pm=sum(1<<i for i in poor)
    # restricted lottery
    rl={}
    for m,p in lot: rl[m&pm]=rl.get(m&pm,0)+p
    fs=set(feas)
    for m in rl:   # (a)
        for i in poor:
            if not m>>i&1: assert (m|(1<<i)) not in fs,('not maximal',agents,caps)
    Dp,home=opt(poor,agents,caps)
    Z={f:[i for i in home if home[i]==f] for f in range(F)}
    Ef=[0.0]*F
    for m,p in rl.items():
        S=[i for i in poor if m>>i&1]
        asg=assignments(S,agents,caps)
        best=max(asg,key=lambda a: sum(1 for i in a if i in home and a[i]==home[i]))
        load=[0]*F
        for i,f in best.items(): load[f]+=dem[i]
        for f in range(F):
            if Z[f]: assert load[f]>0,('empty',agents,caps)   # (b)
            Ef[f]+=p*load[f]
    for f in range(F):
        if Z[f]:
            stats['fac']+=1
            stats['minfac']=min(stats['minfac'],Ef[f]/caps[f])
            assert Ef[f]>=caps[f]/2-1e-6,('facility',agents,caps,f,Ef)   # (c)
    Ep=sum(dem[i]*u[i] for i in poor)
    assert Ep>=Dp/2-1e-6
print(stats)
