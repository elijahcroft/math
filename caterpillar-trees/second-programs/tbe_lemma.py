# Lemma test, exact integers. window I_d = {x: |2x-2delta|<=2d'}; twice values: D2=2d', e=2delta=n-2p
# W_m(x): +-1 paths from 0 staying in I ; claim trunc(W_a*W_b) >= W_{a+b} pointwise; and bridge version
def W(m,lo,hi):
    out=[{0:1}]
    for _ in range(m):
        q={}
        for x,c in out[-1].items():
            for s in(-1,1):
                if lo<=x+s<=hi: q[x+s]=q.get(x+s,0)+c
        out.append(q)
    return out
def conv(f,g,lo,hi):
    q={}
    for x,c in f.items():
        for y,k in g.items():
            if lo<=x+y<=hi: q[x+y]=q.get(x+y,0)+c*k
    return q
import sys
M=26
for e in range(0,6):      # total sum = e (e=0: n even p=n/2; e=1: n odd)
    bad=0;tot=0;ex=None; badB=0;exB=None
    for K in range(1,14):     # window [e/2 - r, e/2 + r], integer points lo..hi with lo+hi=e
        hi=K; lo=e-K
        if lo>-1: continue
        w=W(M,lo,hi)
        for a in range(1,M):
            for b in range(1,M+1-a):
                f=conv(w[a],w[b],lo,hi); tot+=1
                for x in range(lo,hi+1):
                    if f.get(x,0)<w[a+b].get(x,0):
                        bad+=1; ex=ex or (K,a,b,x,f.get(x,0),w[a+b].get(x,0)); break
    print('e',e,'cases',tot,'bad',bad,ex)
