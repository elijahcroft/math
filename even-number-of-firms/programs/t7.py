# T5: first-order gain formulas ; T6: threshold formulas g*(n), g_loc(n)
from core import *
import sys, time
def d(xs):
    n=len(xs); e=[F(0)]
    for i in range(1,n): e.append(e[-1]-(abs(F(i,n)-xs[i])-abs(F(i,n)-xs[i-1])))
    m=sum(e)/n; return [v-m for v in e]
def Gamma(n,k,y):      # closed forms (k<=m, 1-based), y in [0,1]
    m=n//2; Y=y*n
    if k==m and Y>m: Y=n-Y
    if Y<=k:
        j=max(1,-(-Y//1)); j=int(j); s=Y-(j-1)       # Y in [j-1,j]
        return (-(1-s)*(1-F(2*j-1,n))-(k-j)*(1-F(k+j,n)))/n
    if Y<=m: return -(Y-k)*(1-F(1,n))/n
    i=int(Y//1); i=min(i,n-1); s=Y-i
    if i==m: return (-s/n-(m-k)*(1-F(1,n)))/n
    return (s+i+k-n-(k+i*i-m*m-m+(2*i+1)*s)/n)/n
cnt=0
for n in range(2,31,2):
    m=n//2
    lim=[F(i,n) for i in range(1,m+1)]+[F(i-1,n) for i in range(m+1,n+1)]
    base=d(lim)
    for k in range(1,m+1):
        assert base[k-1]==(F(m+1,2)-k)/n
        rest=lim[:k-1]+lim[k:]
        for t in range(0,4*n+1):
            y=F(t,4*n); ys=sorted(rest+[y]); dd=d(ys)
            gam=dd[ys.index(y)]-base[k-1]
            assert gam==Gamma(n,k,y),(n,k,y,gam,Gamma(n,k,y))
            if not (F(k-1,n)<y<F(k+1,n)) and not (k==m and F(m-1,n)<y<F(m+1,n)): assert gam<=-F(1,n*n),(n,k,y,gam)
            cnt+=1
print('first-order formulas ok',cnt)
def rhop(s,g):
    r=F(0)
    for _ in range(s): r=1/(2+2/g-r)
    return r
def hop_ok(n,g):       # predicted: no gain from hop of firm m over firm m-1
    m=n//2; w=g*(1-rhop(m-1,g))+2
    return (m-1)*(g+1)*w<=g*(g-2*m+3)
def loc_ok(n,g):       # predicted local stability (D_m(c^-)>=0)
    m=n//2
    return F(m-2,m-1)+2/g<=rhop(m-1,g)
def root(f,n,lo,hi):
    for _ in range(60):
        mid=(lo+hi)/2
        if f(n,mid): hi=mid
        else: lo=mid
    return hi
if __name__=='__main__':
    for n in range(4,41,2):
        m=n//2
        gs=root(hop_ok,n,F(1),F(10**7)); gl=root(loc_ok,n,F(1),F(10**7))
        print(n,'g*=%.6f'%gs,' g_loc=%.6f'%gl,' n(n-2)/2=%d'%(n*(n-2)//2),' n^3/12=%.1f'%(n**3/12),' 6n^4=%d'%(6*n**4))
