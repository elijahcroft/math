# own check: clients who walk towards the server; exact linear programmes against the best schedule without standing still
import random,time
from fractions import Fraction as F
from itertools import permutations,product
rnd=random.Random(29)
# 3. repairman and walking clients: linear programme for each order (dual simplex) against the best way without standing still
def lp(c,A,b):
    m,n=len(A),len(c); T=[A[i][:]+[F(i==j) for j in range(m)]+[b[i]] for i in range(m)]; z=c[:]+[F(0)]*(m+1); B=list(range(n,n+m))
    while True:
        row=[i for i in range(m) if T[i][-1]<0]
        if not row: return -z[-1]
        i=min(row,key=lambda i:B[i]); cand=[(z[j]/-T[i][j],j) for j in range(n+m) if T[i][j]<0]
        j=min(cand)[1]; p=T[i][j]; T[i]=[x/p for x in T[i]]
        for k in range(m):
            if k!=i and T[k][j]!=0: w=T[k][j]; T[k]=[x-w*y for x,y in zip(T[k],T[i])]
        w=z[j]; z=[x-w*y for x,y in zip(z,T[i])]; B[i]=j
t0=time.time(); N=bad=0
while time.time()-t0<60:
    n=rnd.choice([2,3,3,4]); v=F(rnd.randint(5,24),rnd.choice([4,4,2])); s=[F(rnd.randint(-12,12)) for _ in range(n)]; w=[F(rnd.choice([1,1,1,2,5])) for _ in s]; L=G=None
    if v<1: continue
    for o in permutations(range(n)):
        c=[]; A=[]; b=[]
        for k,i in enumerate(o): c+=[w[i],F(0),F(0)]
        for k,i in enumerate(o):
            for sg in(1,-1):
                q=[F(0)]*(3*n); q[3*k+1]=F(sg); q[3*k+2]=F(-sg); q[3*k]=F(-1)
                if k: q[3*k-2]=F(-sg); q[3*k-1]=F(sg); q[3*k-3]=F(1)
                A.append(q); b.append(F(0)); q=[F(0)]*(3*n); q[3*k+1]=F(sg); q[3*k+2]=F(-sg); q[3*k]=-v; A.append(q); b.append(sg*s[i])
        y=lp(c,A,b); L=y if L is None or y<L else L
        # never standing still: between two meetings the server drives in one direction (towards the next client, or away while he catches up)
        for e in product((1,-1),repeat=n):
            t=x=cost=F(0)
            for i,di in zip(o,e):
                d=s[i]-x; gap=abs(d)-v*t
                if gap>0: tau=gap/(v+1 if d*di>0 else v-1); t+=tau; x+=di*tau
                cost+=w[i]*t
            G=cost if G is None or cost<G else G
    N+=1; bad+=G!=L
print("3. repairman and walking clients, no service times:",N,"cases, waiting strictly better in",bad)
