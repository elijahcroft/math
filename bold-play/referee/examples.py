# Exact worked examples of the extended families (independent of family_exact.py's assertions: prints numbers)
from boldlib import *
def ex_lt1(r,a,w):
    A=1+a; rho=A/(1+r); q=1-w
    assert r<1 and rho<r and F(1,2)<w<=1/(1+r)
    d=1
    while rho*(1+rho**d)>=1: d+=1
    m=1
    while rho*(1+r*rho**m+r*rho**(m+d))>=1: m+=1
    t1=rho*(1+r*rho**m); t2=rho**(m+d+1); f=rho*(t1+r*t2); s=rho*(t1-t2)
    dl,dh=dev(f,s,r,a,w,4*(m+d)+60); bl,bh=Vb(f,r,a,w,4*(m+d)+60)
    print("r=%s a=%s w=%s (%s) rho=%.4f  m=%d d=%d  f=%.6f s=%.6f bold stake=%.6f"%(r,a,w,"fair" if w*(1+r)==1 else "subfair",rho,m,d,f,s,min(f,(A-f)/r)))
    print("   deviation = %.12f   bold <= %.12f   difference >= %.3e   %s"%(dl,bh,dl-bh,"BOLD NOT OPTIMAL" if dl>bh else "no"))
def ex_gt1(r,a,w):
    A=1+a; rho=A/(1+r); q=1-w
    assert r>1 and rho<F(1,2) and 1/(1+r*A)<w<=1/(1+r)
    m=1
    while rho*(1+2*r*rho**m)>=1: m+=1
    t1=rho*(1+r*rho**m); t2=rho**(m+1); f=rho*(t1+r*t2); s=rho*(t1-t2)
    dl,dh=dev(f,s,r,a,w,100); bl,bh=Vb(f,r,a,w,100)
    import math
    K=math.floor(math.log(w)/math.log(1-w)); abar=max(0,(1+r)*float(r)**(-(1+1/K))-1)
    print("r=%s a=%s w=%s (%s) rho=%.4f m=%d f=%s s=%s  K=%d abar=%.4f a<abar:%s"%(r,a,w,"fair" if w*(1+r)==1 else "subfair",rho,m,f,s,K,abar,a<abar))
    print("   deviation = %.12f   bold <= %.12f   difference >= %.3e   %s"%(dl,bh,dl-bh,"BOLD NOT OPTIMAL" if dl>bh else "no"))
ex_lt1(F(4,5),F(43,100),F(5,9))          # close to the boundary a = r^2+r-1 = 0.44
ex_lt1(F(7,10),F(18,100),F(10,17))       # boundary 0.19
ex_lt1(F(63,100),F(2,100),F(100,163))    # boundary 0.0269
ex_lt1(F(9,10),F(7,10),F(10,19))         # boundary 0.71
ex_lt1(F(9,10),F(3,10),F(51,100))        # subfair, w barely above 1/2
ex_gt1(F(2),F(9,50),F(3,10))             # subfair counterexample to Conjecture 2 (abar=0.19)
ex_gt1(F(11,10),F(4,100),F(10,21))       # r just above 1
ex_gt1(F(5),F(1,100),F(1,6))
