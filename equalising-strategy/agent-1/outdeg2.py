# Same finite exact check as outdeg.py, organised for n = 9, 10: integers only, table of (G,E) saved to disk, V-range split in slices.
# usage: outdeg2.py n table | outdeg2.py n check part parts
import sys,time,pickle,os
from math import comb
from itertools import combinations_with_replacement as cwr
n=int(sys.argv[1]); mode=sys.argv[2]
binom=[[comb(n-b,d) for d in range(n+1)] for b in range(n+1)]
fn='tab%d.pkl'%n
LIM=float(sys.argv[3]) if mode=='table' and len(sys.argv)>3 else 100
def counts(t):
    c={}
    for x in t: c[x]=c.get(x,0)+1
    return sorted(c.items())
if mode=='table':
    t0=time.time()
    if os.path.exists(fn): G,E,done=pickle.load(open(fn,'rb'))
    else: G,E,done={},{},0
    # sizes 0..n in order; keys = sorted tuples of out-degrees
    for size in range(done,n+1):
        i=0
        for M in cwr(range(n+1),size):
            i+=1
            if M in G: continue
            cs=counts(M); tot=1
            for d,c in cs: tot*=binom[0][d]**c
            s=e=0
            subs=[((),1,())]
            for d,c in cs:
                subs=[(m+(d,)*j,w*comb(c,j),r+((d,c-j),) if c>j else r) for (m,w,r) in subs for j in range(c+1)]
            for m,w,r in subs:
                if not r: continue
                x=w*G[m]
                if x:
                    b=binom[len(m)+1]
                    for d,k in r: x*=b[d]**k
                    s+=x; e+=(len(m)+1)*x
            G[M]=tot-s; E[M]=e+(size+1)*(tot-s)
            if i%2000==0 and time.time()-t0>LIM:
                pickle.dump((G,E,size),open(fn,'wb'),-1); print('partial size',size,len(G)); sys.exit()
    pickle.dump((G,E,n+1),open(fn,'wb'),-1); print('table done',len(G),'%.1fs'%(time.time()-t0))
else:
    part,parts=int(sys.argv[3]),int(sys.argv[4]); t0=time.time()
    G,E,done=pickle.load(open(fn,'rb')); assert done==n+1; del G
    cnt=neg=zero=0; worst=(9,None)
    for idx,V in enumerate(cwr(range(n+1),n+1)):
        if idx%parts!=part: continue
        cs=counts(V)
        # e-sums over ordered removals of 1,2,3 distinct people, common denominator prod_V C(n,d)
        def rem(t,d): 
            i=t.index(d); return t[:i]+t[i+1:]
        S1=S2=S3=0
        for d,c in cs:
            A=rem(V,d); fa=c*binom[0][d]; S1+=fa*E[A]
            for d2,c2 in counts(A):
                B=rem(A,d2); fb=fa*c2*binom[0][d2]; S2+=fb*E[B]
                for d3,c3 in counts(B):
                    S3+=fb*c3*binom[0][d3]*E[rem(B,d3)]
        N=n+1
        # Dbar*P = N*S1/N - 2(N-1)*S2/(N(N-1)) + (N-2)*S3/(N(N-1)(N-2))
        num=S1*N*(N-1)-2*S2*(N-1)+S3        # = N(N-1) * P * Dbar
        cnt+=1
        if num<0: neg+=1
        elif num==0: zero+=1
        P=1
        for d,c in cs: P*=binom[0][d]**c
        th=S1-N*P                                # N*P*(ebar-1) = N*P*n*theta
        if th>0:
            r=num/th/(N-1)*n                      # (N(N-1)P D)/(N P n theta) * n/(N-1)
            if r<worst[0]: worst=(r,V)
    print('n',n,'slice',part,'/',parts,'multisets',cnt,'negative',neg,'zero',zero,'min Dbar/theta %.5f'%worst[0],worst[1],'%.1fs'%(time.time()-t0),flush=True)
