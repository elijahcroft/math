# derivative criterion: moving capacity from all others to server 1. exact fractions / mp decimals
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
getcontext().prec=60
def crit(k,rho,T=D):
    a=T(k)*rho
    p=[T(1)]
    for n in range(1,k+1): p.append(p[-1]*a/n)
    S=sum(p); p=[x/S for x in p]
    Fc=[]; s=T(0)
    for x in p: s+=x; Fc.append(s)
    v=[T(0)]*(k+2)
    for n in range(k-1,-1,-1): v[n]=(p[n+1]+n*v[n+1])/(a+n)
    Dk=sum(Fc[n-1]/(n*p[n])*(p[n]-v[n]-n*p[n]/k) for n in range(1,k+1))
    bk=p[k]
    a1=T(k+1)*rho; b=T(1)
    for n in range(1,k+2): b=a1*b/(n+a1*b)
    rhs=(1-bk)*(bk-b)/(bk*(1-b))
    return Dk,rhs
if __name__=="__main__":
    # sanity vs exact finite difference
    from loss1 import beta,erl
    r=F(1,5);k=4;h=F(1,10**9); t=(1-h/k)/k
    print(float((erl(k,r)-beta([1-(k-1)*t]+[t]*(k-1),r))/erl(k,r)/h), float(crit(k,r,F)[0]))
    for k in (4,5,6,7,8,10,15,20,30,50,100,200,400,800):
        lo,hi=D(0),D(3)
        # is region an interval? scan
        g=[(D(i)/50) for i in range(1,151)]
        sg=[crit(k,x)[0]>crit(k,x)[1] for x in g] if k<=200 else None
        ch=[str(g[i]) for i in range(1,len(g)) if sg[i]!=sg[i-1]] if sg else None
        lo=D('0.0001')
        hi=D(3)
        ok=crit(k,lo)[0]>crit(k,lo)[1]
        for _ in range(40):
            m=(lo+hi)/2
            d,q=crit(k,m)
            if d>q: lo=m
            else: hi=m
        print(k,ok,"rho*",float(lo),"sign changes",ch)
