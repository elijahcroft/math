# own check: is a random start always at least as good as a start drawn by temperature, for a weaker mutant? forward chain on all mutant sets
import sys,time
from fractions import Fraction as F
def fix(W,r,one=F(1)):
    """W[x][y] = chance that the child of x replaces y. returns fixation chances from single mutants, by elimination on the 2^n-2 mixed sets"""
    n=len(W); full=(1<<n)-1; N=full+1; rows={}
    for A in range(1,full):
        row={}; tot=0*one
        for x in range(n):
            f=r if A>>x&1 else one
            for y in range(n):
                w=W[x][y]
                if w and (A>>x&1)!=(A>>y&1): B=A^(1<<y); row[B]=row.get(B,0*one)+f*w; tot+=f*w
        rows[A]={B:p/tot for B,p in row.items()}          # jump chain
    # state elimination, largest sets first; keep singletons
    order=sorted(range(1,full),key=lambda A:(-bin(A).count('1'),A)); inc={}
    for A,row in rows.items():
        for B in row: inc.setdefault(B,set()).add(A)
    for A in order:
        ra=rows[A]; s=ra.pop(A,None)
        if s is not None: q=1/(one-s); ra={B:p*q for B,p in ra.items()}
        rows[A]=ra
        if bin(A).count('1')==1: continue
        for C in list(inc.get(A,())):
            if C==A or C not in rows: continue
            p=rows[C].pop(A,None)
            if p is None: continue
            for B,q in ra.items(): rows[C][B]=rows[C].get(B,0*one)+p*q; inc.setdefault(B,set()).add(C)
        if bin(A).count('1')>1: del rows[A]
    S=[1<<i for i in range(n)]; M=[[(one if i==j else 0*one)-rows[S[i]].get(S[j],0*one) for j in range(n)]+[rows[S[i]].get(full,0*one)] for i in range(n)]
    for i in range(n):
        p=next(k for k in range(i,n) if M[k][i]); M[i],M[p]=M[p],M[i]; q=1/M[i][i]; M[i]=[a*q for a in M[i]]
        for k in range(n):
            if k!=i and M[k][i]: w=M[k][i]; M[k]=[a-w*b for a,b in zip(M[k],M[i])]
    return [M[i][n] for i in range(n)]
def S(W,r,one=F(1)):
    n=len(W); T=[sum(W[u][v] for u in range(n)) for v in range(n)]; x=fix(W,r,one); return sum((1-t)*a for t,a in zip(T,x)),T,x
# test of the program: complete graph, known formula
n=5; K=[[F(0) if i==j else F(1,n-1) for j in range(n)] for i in range(n)]; r=F(1,2); assert fix(K,r)==[(1-1/r)/(1-1/r**n)]*n
a,b,c,d=0,1,2,3
W=[[F(0)]*4 for _ in range(4)]; W[0][2]=W[1][2]=F(1); W[2][2]=F(99,100); W[2][3]=F(1,100); W[3][0]=W[3][1]=F(1,300); W[3][3]=F(149,150)
assert all(sum(z)==1 for z in W)
s,T,x=S(W,F(1,10000)); print("4 places, r=1/10000: S =",s,float(s),"T",[str(t) for t in T]); print("   relative: mean x uniform",float(sum(x)/4),"temperature",float(sum(t*y for t,y in zip(T,x))/4))
for r in (F(3,10000),F(32,100000),F(33,100000),F(1,1000),F(1,10),F(1,2)): print("   r",float(r),"sign",(lambda v:(v>0)-(v<0))(S(W,r)[0]))
def ring(ws):          # doubled place a,a' -> 1 -> 2 -> ... -> last -> a and a'; ws = weights of a, 1, 2, ..., last (the last one to a and again to a')
    m=len(ws)-1; n=m+2; W=[[F(0)]*n for _ in range(n)]
    for i in (0,1): W[i][2]=ws[0]; W[i][i]=1-ws[0]
    for k in range(1,m+1):
        i=k+1; w=ws[k]
        if k<m: W[i][i+1]=w
        else: W[i][0]=W[i][1]=w; w=2*w
        W[i][i]=1-w
    return W
print("5 places, r=1/30:",float(S(ring([F(1),F(1),F(1,8),F(1,25)]),F(1,30))[0]))
s5,_,_=S(ring([F(1),F(1),F(1,8),F(1,25)]),F(1,30)); print('   exact',s5)
t0=time.time(); ws=[F(k,20) for k in (10,18,16,15,15,16,18,10)]; R=ring(ws); fl=[[float(q) for q in z] for z in R]
for r in (.1,.2,.3,.5,.55,.7):
    v,T,x=S(fl,r,1.0); n=9; print("9 places, r",r,"S",v,"uniform",sum(x)/n,"temperature",sum(t*y for t,y in zip(T,x))/n,round(time.time()-t0,1),"s",flush=True)

# own checks, second part: three places (exact), the undirected example (simulation), the cluster lemma (exact)
import random
rnd=random.Random(37); t0=time.time(); n=eq=0; low=None
while time.time()-t0<40:
    q=[[F(0) if i==j else (F(0) if rnd.random()<.2 else F(rnd.randint(1,9),10**rnd.randint(0,4))) for j in range(3)] for i in range(3)]
    m=max(sum(z) for z in q)
    if m==0: continue
    W=[[q[i][j]/m for j in range(3)] for i in range(3)]
    for i in range(3): W[i][i]=1-sum(W[i])
    reach=lambda a:{b for b in range(3) if b==a or W[a][b] or any(W[a][c] and W[c][b] for c in range(3))}
    if any(len(reach(a))<3 for a in range(3)): continue
    r=F(rnd.randint(1,9),10**rnd.randint(0,5)); s,T,x=S(W,r); n+=1; assert s>=0,(W,r); iso=all(t==1 for t in T); assert (s==0)==iso; eq+=iso
print("three places:",n,"random exact cases, never negative, zero only when all temperatures are 1 (",eq,"times )")
# undirected: K_{2,3} with paths of m edges; sign of -sum d d ET as r -> 0, by simulation of first passage times (unit clocks)
import heapq
def first(m,N):
    tot=0.0; sq=0.0; nodes=['a','A','b','c','d']; d={'a':3,'A':3,'b':-2,'c':-2,'d':-2}
    for _ in range(N):
        g={(u,v):rnd.gammavariate(m,1) for u in 'aA' for v in 'bcd'}; h={(v,u):rnd.gammavariate(m,1) for u in 'aA' for v in 'bcd'}; g.update(h); q=0.0
        for s in nodes:
            D={s:0.0}; H=[(0.0,s)]; done=set()
            while H:
                x,u=heapq.heappop(H)
                if u in done: continue
                done.add(u)
                for v in ('bcd' if u in 'aA' else 'aA'):
                    y=x+g[u,v]
                    if y<D.get(v,1e99): D[v]=y; heapq.heappush(H,(y,v))
            q+=d[s]*sum(d[v]*D[v] for v in nodes)
        tot+=q; sq+=q*q
    a=tot/N; return a,((sq/N-a*a)/N)**.5
for m in (1,4,8,12,20): a,e=first(m,20000); print("undirected, paths of",m,"edges,",6*m-1,"places: sum d d ET = %.2f +- %.2f"%(a,e),"-> fails for small r" if a>3*e else "")
