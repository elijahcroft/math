from mpmath import mp, mpf, quad, log, findroot
mp.dps=30
def formulaA(b,f,L):
    g=lambda D: b*sum(fi*li/(1+li*D) for fi,li in zip(f,L))-1
    lo,hi=mpf(0),mpf(b)*10
    for _ in range(120):
        mid=(lo+hi)/2
        if g(mid)>0: lo=mid
        else: hi=mid
    D=lo; return sum(fi*log(1+li*D) for fi,li in zip(f,L))-D/b
def ell(r): return r*log(r)-r+1 if r>0 else mpf(1)
def trial(b,f,L,m):
    e=b-1; M2=sum(fi*li**2 for fi,li in zip(f,L)); bad=[0]
    def integrand(x):
        xd=-(mpf(2)*m/(m+1))*x*(e-x); tot=mpf(0)
        for fi,li in zip(f,L):
            Y=(x+2*x*(e-x)*(1-li/M2))/(1+e); Yp=(1+2*(e-2*x)*(1-li/M2))/(1+e)
            W=x*(1-Y); a=W*(1-li*2*m*(e-x)/((m+1)*M2)); 
            if a<0 or Y>1 or Y<0: bad[0]=1; return mpf(10)
            s=W*ell(a/W)
            for v in range(1,m+1):
                c=mpf(2*v)/(m+1)-1
                y=(Y+c*x*(e-x)); yp=(Yp+c*(e-2*x))/m*xd     # y = m*y_iv
                a-=yp
                if y<=0 or a<0: bad[0]=1; return mpf(10)
                s+=y*ell(a/y)
            tot+=fi*s
        return tot/(-xd)
    return quad(integrand,[0,e/4,e/2,3*e/4,e]),bad[0]
if __name__=='__main__':
    for m in (2,3,10):
      for f,L in (((mpf(1)/2,)*2,(mpf(1)/2,mpf(3)/2)),((mpf(1)/2,)*2,(mpf(1)/5,mpf(9)/5))):
        for b in ('1.02','1.05','1.1','1.2','1.4'):
            b=mpf(b); e=b-1; S,bad=trial(b,f,L,m); A=formulaA(b,f,L)
            M2=sum(fi*li**2 for fi,li in zip(f,L));M3=sum(fi*li**3 for fi,li in zip(f,L))
            print(m,[float(z) for z in L],float(b),'S',mp.nstr(S,12),'A',mp.nstr(A,12),'(S-A)/e^3',mp.nstr((S-A)/e**3,6),'pred',mp.nstr(-(m-1)*(M3-M2**2)/(9*(m+1)*M2**3),6),bad)
