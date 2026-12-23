# e^lambda * F^P(r,lambda), exact rational partial sum + tail bound: true maximiser M(lambda) vs floor(lambda/2-1) (arXiv:1809.06390 p.20)
from fractions import Fraction as F
def vals(l):
    K=8*l+40; t=[F(1)]
    for k in range(1,K+1): t.append(t[-1]*F(l,k))
    tail=2*t[K]  # sum_{k>K} l^k/k! < t[K]*(l/K)/(1-l/K) < t[K]
    v=[t[1]+sum(F(2,k)*t[k] for k in range(2,K+1))]+[sum(F(2*r*(k-r),k*(k-1))*t[k] for k in range(r+1,K+1)) for r in range(1,l+2)]
    return v,tail
bad=[]
for l in range(2,41):
    v,tail=vals(l); M=max(range(len(v)),key=lambda r:v[r]); assert all(v[M]-x>tail for i,x in enumerate(v) if i!=M)
    if M!=(l-2)//2: bad.append((l,M,(l-2)//2))
print('integer lambda in 2..40 with M != floor(lambda/2-1): (lambda, M, floor):',bad)
v,_=vals(5); print('lambda=5, e^5*F for r=0..4',[round(float(x),4) for x in v[:5]])
v,_=vals(4); print('lambda=4, e^4*F for r=0..3',[round(float(x),4) for x in v[:4]])
