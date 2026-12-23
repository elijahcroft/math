# Exact integers: g(M,P)=C(M+P,P)*V(M,P) satisfies g(M,P)=max(0,g(M,P-1)+g(M-1,P)+C(N-1,P-1)-C(N-1,P)); floor: g=0 at S=M-P=-b (forced stop), unrestricted: no floor.
import sys
from math import comb
def table(P,top,b=None):
    # returns dict row P -> list over S ; keeps only the last row; yields (q, dict)
    prev={}
    for q in range(0,P+1):
        cur={}; s0=-q if b is None else max(-b,-q)
        c1=None
        for S in range(s0,top+1):
            M=q+S; N=M+q
            if q==0: cur[S]=0; continue
            if b is not None and S==-b: cur[S]=0; continue
            if M==0: cur[S]=q; continue
            if S==s0+1 or c1 is None: cA=comb(N-1,q-1); cB=comb(N-1,q)
            else: # N->N+1 for fixed q : C(N,q-1)=C(N-1,q-1)*N/(N-q+1)
                cA=cA*(N-1)//(N-q); cB=cB*(N-1)//(N-1-q)
            c1=1
            x=prev[S+1]+cur[S-1]+cA-cB if S+1 in prev else cur[S-1]+cA-cB
            cur[S]=x if x>0 else 0
        yield q,cur
        prev=cur
if __name__=='__main__':
    P=int(sys.argv[1]); d=int(sys.argv[2]); k=int(sys.argv[3])
    top=d+3
    for q,cur in table(P,top): last=cur
    N=2*P+d
    print('p',P,'V(p+d,p)',last[d]/comb(N,P),'>0:',last[d]>0,' V(p+d+1,p)=0:',last[d+1]==0)
    for kk in (k-1,k):
        b=kk-d
        for q,cur in table(P,top,b): last=cur
        print(' k',kk,'G>0:',last[d]>0,'G=',last[d]/comb(N,P))
