# Own method. Reflexive Delta(1,q), q=(r,x): N=1+sum x_i r_i, N=c_i r_i, so 1 = 1/N + sum x_i/c_i with c_1>c_2>...>c_d>=2: finite.
# Enumerate every such c (smallest first), keep those with the wanted divisibility pattern, then decide IDP by box points.
import sys,time
from fractions import Fraction as F
from math import gcd
def divisors(n):
    s=[d for d in range(1,int(n**.5)+2) if n%d==0]; return sorted(set(s+[n//d for d in s]))
from itertools import combinations
def allr(x):
    d=len(x); out=[]
    def rec(k,cs,R):                      # choose c_k (index k-1), cs = [c_{k+1},...] smallest last
        lo=int(x[k-1]/R)+1
        if cs: lo=max(lo,cs[0]+1)
        if k==1:
            p,q=R.numerator,R.denominator # 1/N + x1/c1 = R, N=m*c1 -> m*c1*p = q*(1+m*x1), so m | q
            for m in divisors(q):
                t=q*(1+m*x[0])
                if t%(m*p)==0:
                    c1=t//(m*p); N=m*c1
                    if (not cs or c1>cs[0]) and all(N%c==0 for c in cs): out.append((N,tuple(N//c for c in [c1]+cs)))
            return
        hi=int((sum(x[:k])+1)/R)
        for c in range(max(lo,2),hi+1):
            S=R-F(x[k-1],c)
            if S>0: rec(k-1,[c]+cs,S)
    rec(d,[],F(1)); return out
pat=lambda r:tuple((i+1,j+1) for i,j in combinations(range(len(r)),2) if r[j]%r[i]==0)
def nec(r,x): return all(1+sum(m*(a%b) for a,m in zip(r,x))==b for b in r)      # Corollary 1 of the paper: IDP => this
def idp(r,x,N):
    w=(1,)+r; mult=(1,)+x; H=[sum(m*(b*a%N) for a,m in zip(w,mult))//N for b in range(N)]
    one=[b for b in range(1,N) if H[b]==1]; O=[[b*a%N for a in w] for b in one]; ok=[True]+[False]*(N-1)
    for b in range(1,N):                  # b splits iff some height-one e lies below it in every coordinate and b-e splits
        if H[b]==1: ok[b]=True; continue
        v=[b*a%N for a in w]
        for e,o in zip(one,O):
            if e>b: break
            if ok[b-e] and all(s<=t for s,t in zip(o,v)): ok[b]=True; break
        if not ok[b]: return False,b,H[b]
    return True,None,None
if __name__=='__main__':
    P=((1,3),(1,4),(2,3),(2,5)); t=time.time()
    D={}
    for N,r in allr((1,1,1,1)):
        if nec(r,(1,1,1,1)) and N<3000 and idp(r,(1,1,1,1),N)[0]: D.setdefault(pat(r),[]).append(r)
    print('control d=4:',{k:v for k,v in D.items() if len(v)>1},'patterns',len(D),flush=True)
    for y in map(int,sys.argv[1:]):
        x=(1,1,1,1,y); A=allr(x); M=[(N,r) for N,r in A if pat(r)==P]; K=[(N,r) for N,r in M if nec(r,x)]
        print('x',x,'reflexive',len(A),'with pattern',len(M),'pass Cor 1',[(r,N,idp(r,x,N)) for N,r in K],'%.0fs'%(time.time()-t),flush=True)
