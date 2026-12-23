# exact Fractions: every line of the proofs for Sato 1997 (T1,T2,T3) and Sato 1996 (T4,T5)
import random, sys, time
from fractions import Fraction as F
def e_seq(z,p,y):               # e_i = u(i,w)-z(i)
    e=[F(0)]
    for i in range(1,len(z)): e.append(max(F(0),p*e[-1]+y-(z[i]-z[i-1])))
    return e
def u_seq(z,p,y):               # directly from the paper's (2.2)
    u=[z[0]]
    for i in range(1,len(z)): u.append(max(z[i],p*u[-1]+y+(1-p)*z[i-1]))
    return u
def model97(q,r,m,a,b,W,T,I):
    p=(1-q)*(1-r); V=[];Z=[];U=[]
    for t in range(T+1):
        n=I+(T-t)*m
        z=[F(0)]*n if t==0 else [max(b*V[-1][i],b*V[-1][i+m]-a) for i in range(n)]
        us=[u_seq(z,p,q*w) for w,_ in W]
        for (w,_),u in zip(W,us): assert [x-y for x,y in zip(u,z)]==e_seq(z,p,q*w)
        V.append([sum(f*u[i] for (_,f),u in zip(W,us)) for i in range(n)]); Z.append(z); U.append(us)
    return p,V,Z,U
def mcon(x,m): return all(x[i+1]-x[i]>=x[i+m+1]-x[i+m] for i in range(len(x)-m-1))
rnd=random.Random(int(sys.argv[1])); R=lambda d=12:F(rnd.randint(0,d),d)
def dist():
    k=rnd.randint(1,3); ws=[F(1)]+[R() for _ in range(k)]; g=[rnd.randint(1,6) for _ in ws]; s=sum(g); return [(w,F(x,s)) for w,x in zip(ws,g)]
t0=time.time(); n97=n96=0; hq=None
while time.time()-t0<28:
    q=F(rnd.randint(1,12),12); r=R(); m=rnd.randint(1,4); b=F(rnd.randint(3,12),12); W=dist(); a=R(24)*b*m*q; ep=F(1,rnd.choice([3,20,500])); T=rnd.randint(1,4); I=m+4
    p,V,Z,U=model97(q,r,m,a,b,W,T,I); _,V2,Z2,U2=model97(q,r,m,a+ep,b,W,T,I)
    for t in range(T+1):
        assert mcon(V[t],m) and mcon(Z[t],m)                                   # T1
        n=len(V[t]); eta=[x-y for x,y in zip(V[t],V2[t])]; ze=[x-y for x,y in zip(Z[t],Z2[t])]
        for s in (eta,ze):
            assert all(x>=0 for x in s) and all(s[i]>=s[i+1] for i in range(n-1)) and all(s[i]-s[i+m]<=ep for i in range(n-m))  # T2
        for (w,_),u,u2 in zip(W,U[t],U2[t]):
            e=[x-y for x,y in zip(u,Z[t])]; e2=[x-y for x,y in zip(u2,Z2[t])]
            assert all(e[i+m]>=e[i] for i in range(n-m)) and all(x>=y for x,y in zip(e,e2)); th=[x-y for x,y in zip(u,u2)]
            assert all(th[i]>=th[i+1] for i in range(n-1)) and all(th[i]-th[i+m]<=ep for i in range(n-m))
    n97+=1
    # 1996
    mu=sum(w*f for w,f in W)
    if mu==1: continue
    for q6 in (F(1),q):
        c=R()*b*q6*mu; p6=(1-q6)*(1-r); b2=min(F(1),b+R()/4); c2=c*R()
        def m96(b,c):
            z=[F(0)]*7; out=[]
            for t in range(6):
                v=[sum(f*u_seq(z,p6,q6*w)[i] for w,f in W) for i in range(7)]; out.append((z,v)); z=[F(0)]+[max(b*v[i]-c,b*z[i]) for i in range(1,7)]
                assert all(z[i]==b*v[i]-c for i in range(1,7))
            return out
        A=m96(b,c)
        if q6==1:
            for z,v in A[1:]: assert all(z[i]-z[i-1]>=z[i+1]-z[i] for i in range(1,6))      # T4: h_t(i)=z(i)-z(i-1)
        for B in (m96(b2,c),m96(b,c2)):                                                   # T5: increments larger for larger b, smaller c
            for (z,v),(z2,v2) in zip(A,B): assert all(z2[i]-z2[i-1]>=z[i]-z[i-1] for i in range(1,7))
        n96+=1
print('1997 models',n97,'1996 models',n96,'all proof lines hold')
