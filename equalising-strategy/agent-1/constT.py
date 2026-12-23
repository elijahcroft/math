# Constant infectious period, contact probability p=y/(1+y).  (1+y)^{n(n+1)/2} Delta_n is an integer polynomial in y;
# check that all coefficients are >= 0.  Polynomials are packed into big integers (y = 2^B).
import sys,time
from math import comb
NMAX=int(sys.argv[1]); t0=time.time()
B=(NMAX+1)*NMAX//2+4*NMAX.bit_length()+20      # every coefficient of the positive parts is < 2^(B-2)
y=1<<B; one=1+y
pw=[None]*(NMAX+2)                               # (1+y)^{m(m-1)/2}
def P(m): 
    if pw[m] is None: pw[m]=one**(m*(m-1)//2)
    return pw[m]
conn=[0,1]
for k in range(2,NMAX+2):
    conn.append(P(k)-sum(comb(k-1,j-1)*conn[j]*P(k-j) for j in range(1,k)))
Phi=[0]+[sum(k*(k-1)*comb(n,k)*conn[k]*P(n-k) for k in range(2,n+1)) for n in range(1,NMAX+2)]
mask=y-1
def coefs(x):
    b=x.to_bytes((x.bit_length()+7)//8+1,'little')   # unpack through a binary string
    s=bin(x)[2:]; s='0'*((-len(s))%B)+s
    return [int(s[i:i+B],2) for i in range(len(s)-B,-1,-B)]
ok=True; mx=0
for n in range(1,NMAX+1):
    pos=Phi[n+1]+one**(2*n-1)*Phi[n-1]; neg=2*one**n*Phi[n]
    a=coefs(pos); b=coefs(neg); b+=[0]*(len(a)-len(b))
    mx=max(mx,max(v.bit_length() for v in a+b))
    bad=[i for i,(u,v) in enumerate(zip(a,b)) if u<v]
    if bad or len(b)>len(a): ok=False; print('n',n,'negative coefficients at',bad[:5])
    if n in (1,2,3): print('n',n,[u-v for u,v in zip(a,b)])
print('n <=',NMAX,'all coefficients nonnegative:',ok,'| packing safe:',mx<B-1,'| %.1fs'%(time.time()-t0))
