# Collaborative line repairman, zero processing times, fast clients (v>=1), no time constraints.
# For each order of rendezvous the problem is an LP in the times t_1<=...<=t_n:
#   f(t)=s-v t at a right client, f(t)=v t-s at a left client, |f(t_i)-f(t_{i-1})|<=t_i-t_{i-1}, f(0)=0.
# Exact optimum = min over all vertices of all these polyhedra (each interval: tight up, tight down, double, slack).
# Compared with the best wait-free solution (every interval tight).  Fractions throughout.
import sys, random, itertools
from fractions import Fraction as F
def solve(R,L,v,want=False):
    # R, L sorted lists of distances (>0). returns (best over all vertices, best wait-free, number of non-wait-free optimal vertices)
    n=len(R)+len(L)
    best=[None,None]; bestnw=None
    # represent current time as affine  t = a + b*p  with at most one free parameter p (slack opened, not yet closed by a double)
    def rec(i,j,t,x,free,cost,wf):
        nonlocal bestnw
        # t,x,cost are pairs (const,coef)
        if i==len(R) and j==len(L):
            if free: return
            c=cost[0]
            if wf:
                if best[1] is None or c<best[1]: best[1]=c
            else:
                if bestnw is None or c<bestnw[0]: bestnw=(c,)
            return
        for side in (0,1):
            if side==0:
                if i==len(R): continue
                s=R[i]; sg=1
            else:
                if j==len(L): continue
                s=L[j]; sg=-1
            # client line: x' = sg*(s - v t')
            ni,nj=(i+1,j) if side==0 else (i,j+1)
            for d in (1,-1):
                # x' = x + d (t'-t)  -> sg*s - sg*v t' = x + d t' - d t
                den=d+sg*v
                if den==0: continue
                t2=tuple(((sg*s if k==0 else 0)-x[k]+d*t[k])/den for k in (0,1))
                x2=tuple((sg*s if k==0 else 0)-sg*v*t2[k] for k in (0,1))
                step(ni,nj,t,x,t2,x2,free,cost,wf)
            # double: t'=t, x'=x ; needs a free parameter (else a coincidence, covered by tight)
            if free:
                # sg*(s - v t) = x  -> solve for p
                c0=sg*(s-v*t[0])-x[0]; c1=-sg*v*t[1]-x[1]
                if c1!=0:
                    p=-c0/c1
                    fin(ni,nj,p,t,x,cost)
            else:
                # slack: new free parameter p = t'
                t2=(F(0),F(1)); x2=(sg*s,-sg*v)
                pending.append(None)
                chain.append((t,x,t2,x2))
                rec(ni,nj,t2,x2,True,(cost[0]+t2[0],cost[1]+t2[1]),False)
                chain.pop(); pending.pop()
    chain=[]; pending=[]
    def ok(t,x,t2,x2):
        return t2>=t and abs(x2-x)<=t2-t
    def step(ni,nj,t,x,t2,x2,free,cost,wf):
        c=(cost[0]+t2[0],cost[1]+t2[1])
        if not free:
            if not ok(t[0],x[0],t2[0],x2[0]): return
            rec(ni,nj,t2,x2,False,c,wf)
        else:
            chain.append((t,x,t2,x2)); rec(ni,nj,t2,x2,True,c,wf); chain.pop()
    def fin(ni,nj,p,t,x,cost):
        for (a,b,c,d) in chain:
            ev=lambda q:q[0]+q[1]*p
            if not ok(ev(a),ev(b),ev(c),ev(d)): return
        tt=(t[0]+t[1]*p,F(0)); xx=(x[0]+x[1]*p,F(0))
        c=(cost[0]+cost[1]*p+tt[0],F(0))
        sv=chain[:]; chain.clear()
        rec(ni,nj,tt,xx,False,c,False)
        chain.extend(sv)
    z=(F(0),F(0))
    rec(0,0,z,z,False,z,True)
    return best[1],(bestnw[0] if bestnw else None)
if __name__=="__main__":
    seed=int(sys.argv[1]); N=int(sys.argv[2]); nmax=int(sys.argv[3]); random.seed(seed)
    bad=0; eq=0; gapmin=None
    for it in range(N):
        n=random.randint(2,nmax); nl=random.randint(1,n-1)
        M=random.choice([3,6,12,40])
        v=random.choice([F(1),F(11,10),F(3,2),F(2),F(3),F(5),F(10),F(50),F(random.randint(20,200),20)])
        R=sorted(F(random.randint(1,M)) for _ in range(n-nl)); L=sorted(F(random.randint(1,M)) for _ in range(nl))
        w,nw=solve(R,L,v)
        if nw is not None:
            if nw<w: bad+=1; print("WAITING BETTER",v,R,L,w,nw)
            elif nw==w: eq+=1
    print("cases",N,"waiting strictly better:",bad,"ties:",eq)
