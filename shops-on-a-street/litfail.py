# sign of (right-end factor) - (left-end factor) for n=4B+3  (A=B+1 pairs left of the single, B pairs right)
from sympy import *
z,Y,a,b=symbols('z Y a b',positive=True)
s=(z-1)/(z+1); al=4*z/(z+1)**2
assert simplify(1-al-s**2)==0
def tau_m(Y1):   # m pairs, Y1=z^m : tanh h * coth(2mh)
    return s*(Y1**2+1)/(Y1**2-1)
def single(t,k): return 1-al**2/(1+t), al-al**2/(1+t)+al*k/(1+t)
def chain(t0,k0,Ye):  # e pairs in front, Ye=z^e
    E0=(t0+s)/(t0-s); E=Ye**2*E0
    return s*(E+1)/(E-1), k0*Ye*(E0-1)/(E-1)
def end(Ye,Yb):  # e pairs, single, b pairs -> (tau,kappa)
    t0,k0=single(tau_m(Yb),0); return chain(together(t0),together(k0),Ye)
def factor_minus1(t,k):
    d=k/(2-al+2*t); return (1-al)/(al+2*t)*(1-t+2*d)/(1+d)
if __name__=='__main__':
    # numeric check against the exact program
    import sys; sys.path.insert(0,'.')
    from scan import pairs,table; from eq1 import F
    for n in (7,11):
        B=(n-3)//4; A=B+1
        zz=Rational(5,2); av=4*zz/(zz+1)**2
        L=factor_minus1(*end(z**(A-1),z**B)).subs(z,zz); R=factor_minus1(*end(z**(B-1),z**A)).subs(z,zz)
        S,M=pairs(n); T=table(S,M,F(int(av.p),int(av.q)))
        print(n,nsimplify(L)+1,T[1][0],nsimplify(R)+1,T[n-1][0])
    L=factor(together(factor_minus1(*end(Y,Y)))); R=factor(together(factor_minus1(*end(Y/z,Y*z))))
    D=factor(together(R-L)); num,den=fraction(D)
    print('den',factor(den)); print('num',num)
    for name,q in (('num',num),('den',den)):
        for f,m in factor_list(q)[1]:
            p=Poly(expand(f.subs(Y,z**2*(1+b)).subs(z,1+a)),a,b); c=p.coeffs()
            print(name,m,'terms',len(c),'min coeff',min(c),'max',max(c))
