# Exact V_n of the thesis recursion (4.4) with one demand state (constant rate), m=2. Fractions via integers.
# V_{n+1}(x) = [ c(|x|) + lam*(min(ce+V_n(x),V_n(x+e1)) if |x|<M else ce+V_n(x)) + x1 V_n(x-e1+e2) + x2 V_n(x-e2) + (2M-x1-x2) V_n(x) ]/Lam , Lam=lam+2M, mu1=mu2=1
from fractions import Fraction as Fr
def V(lam,M,slopes,ce,n):
    c=[0]
    for k in range(M): c.append(c[-1]+slopes[min(k,len(slopes)-1)])
    Lam=lam+2*M; W={(a,b):Fr(0) for a in range(M+1) for b in range(M+1-a)}
    for _ in range(n):
        N={}
        for (a,b),v in W.items():
            r=c[a+b]+lam*(min(ce+v,W[a+1,b]) if a+b<M else ce+v)+(2*M-a-b)*v
            if a:r+=a*W[a-1,b+1]
            if b:r+=b*W[a,b-1]
            N[a,b]=r/Lam
        W=N
    return W
if __name__=='__main__':
    ce=Fr(117,5);W=V(60,8,[5,5,5,9,16,82],ce,39)
    u=W[1,0]-W[0,0];u2=W[1,1]-W[0,1]
    print('n=39: D1V(0,0)-ce=',float(u-ce),' D1V(0,1)-ce=',float(u2-ce),' reject at (0,0):',u>ce,' accept at (0,1):',u2<ce,' digits of denominator',len(str(u.denominator)))
    print('exact D1V(0,0)-ce mod check:',(u-ce).numerator%1000003,(u-ce).denominator%1000003,' D1V(0,1)-ce:',(u2-ce).numerator%1000003,(u2-ce).denominator%1000003)
