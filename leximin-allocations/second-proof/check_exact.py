# Exact (fractions.Fraction) check of the theorem and of each step of the proof on random small instances.
# Written separately from lexlp.py / check_proof.py: own LP solver (dictionary simplex on the dual-free
# standard form, Bland's rule), own enumeration.
from fractions import Fraction as Fr
import random, sys, time, itertools
seed=int(sys.argv[1]); tmax=float(sys.argv[2]); random.seed(seed)

def lp_max(c, A, b):
    """max c.x  s.t. A x = b (b>=0), x>=0, exact. Returns (value, x) or None if infeasible."""
    m=len(A); n=len(c)
    T=[list(map(Fr,A[r]))+[Fr(int(r==k)) for k in range(m)]+[Fr(b[r])] for r in range(m)]
    basis=[n+r for r in range(m)]
    def pivot(r,j):
        pv=T[r][j]; T[r]=[v/pv for v in T[r]]
        for rr in range(m):
            if rr!=r and T[rr][j]!=0:
                fct=T[rr][j]; T[rr]=[a-fct*bv for a,bv in zip(T[rr],T[r])]
        basis[r]=j
    def run(cost, ncols):
        while True:
            # reduced costs
            y=[cost[basis[r]] for r in range(m)]
            ent=None
            for j in range(ncols):
                if j in basis: continue
                rc=cost[j]-sum(y[r]*T[r][j] for r in range(m))
                if rc>0: ent=j; break
            if ent is None: return True
            best=None
            for r in range(m):
                if T[r][ent]>0:
                    q=T[r][-1]/T[r][ent]
                    if best is None or q<best[0] or (q==best[0] and basis[r]<basis[best[1]]): best=(q,r)
            if best is None: return False
            pivot(best[1],ent)
    c1=[Fr(0)]*n+[Fr(-1)]*m
    run(c1,n+m)
    if sum(T[r][-1] for r in range(m) if basis[r]>=n)!=0: return None
    for r in range(m):
        if basis[r]>=n:
            for j in range(n):
                if T[r][j]!=0: pivot(r,j); break
    c2=list(map(Fr,c))+[Fr(0)]*m
    if not run(c2,n): return None
    x=[Fr(0)]*(n+m)
    for r in range(m): x[basis[r]]=T[r][-1]
    return sum(c2[j]*x[j] for j in range(n)), x[:n]

def all_assign(S, agents, caps):
    res=[]
    def go(k,load,cur):
        if k==len(S): res.append(dict(cur)); return
        i=S[k]; d,acc=agents[i]
        for f in acc:
            if load[f]+d<=caps[f]:
                load[f]+=d; cur[i]=f; go(k+1,load,cur); load[f]-=d; del cur[i]
    go(0,[0]*len(caps),{}); return res

def leximin_exact(agents,caps):
    n=len(agents)
    feas={}
    for m in range(1<<n):
        S=[i for i in range(n) if m>>i&1]
        if all(((m&~(1<<i)) in feas) for i in S) and all_assign(S,agents,caps): feas[m]=1
    mx=[m for m in feas if not any((m|(1<<i)) in feas for i in range(n) if not m>>i&1)]
    K=len(mx); fixed={}
    def rows(t_var):
        A=[];b=[]
        for i in range(n):
            row=[Fr(1) if mx[k]>>i&1 else Fr(0) for k in range(K)]
            if t_var: row.append(Fr(0) if i in fixed else Fr(-1))
            row+= [Fr(-1) if j==i else Fr(0) for j in range(n)]
            A.append(row); b.append(fixed.get(i,Fr(0)))
        A.append([Fr(1)]*K+([Fr(0)] if t_var else [])+[Fr(0)]*n); b.append(Fr(1))
        return A,b
    while len(fixed)<n:
        A,b=rows(True)
        t=lp_max([Fr(0)]*K+[Fr(1)]+[Fr(0)]*n,A,b)[0]
        new=[]
        for i in range(n):
            if i in fixed: continue
            A2=[];b2=[]
            for j in range(n):
                A2.append([Fr(1) if mx[k]>>j&1 else Fr(0) for k in range(K)]+[Fr(-1) if q==j else Fr(0) for q in range(n)])
                b2.append(fixed.get(j,t))
            A2.append([Fr(1)]*K+[Fr(0)]*n); b2.append(Fr(1))
            v=lp_max([Fr(1) if mx[k]>>i&1 else Fr(0) for k in range(K)]+[Fr(0)]*n,A2,b2)[0]
            assert v>=t
            if v==t: new.append(i)
        assert new
        for i in new: fixed[i]=t
    # exact lottery with utilities exactly u
    A=[[Fr(1) if mx[k]>>i&1 else Fr(0) for k in range(K)] for i in range(n)]+[[Fr(1)]*K]
    b=[fixed[i] for i in range(n)]+[Fr(1)]
    r=lp_max([Fr(0)]*K,A,b); assert r is not None
    return [fixed[i] for i in range(n)], [(mx[k],r[1][k]) for k in range(K) if r[1][k]>0], feas

half=Fr(1,2); st=dict(inst=0,withpoor=0,fac=0,minratio=Fr(9),minfac=Fr(9)); t0=time.time()
while time.time()-t0<tmax:
    F=random.choice([1,2,2,3]); caps=[random.randint(2,9) for _ in range(F)]
    n=random.randint(3,6); agents=[]
    for _ in range(n):
        acc=[f for f in range(F) if random.random()<0.55] or [random.randrange(F)]
        c=min(caps[f] for f in acc); cc=max(caps[f] for f in acc); r=random.random()
        agents.append((c if r<0.3 else (min(c,cc//2+1) if r<0.6 else random.randint(1,c)),acc))
    u,lot,feas=leximin_exact(agents,caps); dem=[a[0] for a in agents]
    st['inst']+=1
    E=sum(dem[i]*u[i] for i in range(n))
    D,Am=max((sum(dem[i] for i in range(n) if m>>i&1),m) for m in feas)
    assert 2*E>=D,(agents,caps,E,D)                         # the conjecture, exactly
    st['minratio']=min(st['minratio'],E/D)
    poor=[i for i in range(n) if u[i]<half]
    if not poor: continue
    st['withpoor']+=1; pm=sum(1<<i for i in poor)
    rl={}
    for m,p in lot: rl[m&pm]=rl.get(m&pm,0)+p
    for m in rl:                                            # Lemma 1
        for i in poor:
            if not m>>i&1: assert (m|(1<<i)) not in feas
    home={i:f for i,f in all_assign([i for i in range(n) if Am>>i&1],agents,caps)[0].items() if i in poor}  # A∩P with homes
    Z={f:[i for i in home if home[i]==f] for f in range(F)}
    Ef=[Fr(0)]*F
    for m,p in rl.items():
        S=[i for i in poor if m>>i&1]
        best=max(all_assign(S,agents,caps),key=lambda a:sum(1 for i in a if i in home and a[i]==home[i]))
        load=[0]*F
        for i,f in best.items(): load[f]+=dem[i]
        for f in range(F):
            if Z[f]: assert load[f]>0                       # never empty
            Ef[f]+=p*load[f]
    for f in range(F):
        if Z[f]:
            st['fac']+=1; st['minfac']=min(st['minfac'],Ef[f]/caps[f])
            assert 2*Ef[f]>=caps[f],(agents,caps,f)         # E[load_f] >= c_f/2
    assert 2*sum(dem[i]*u[i] for i in poor)>=sum(dem[i] for i in home)   # Lemma 2
print(st)
