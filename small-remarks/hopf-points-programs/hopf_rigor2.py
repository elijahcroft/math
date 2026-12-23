from hopf_rigor import *
import random
PI2=dn(pi/2)
def tau_up(e,mu): return up(up(-log1p(-e.b)*(1+1e-14))/float(mu)*(1+1e-14))    # upper bound of tau on the e-box
def test(e,mu):   # returns the name of the criterion that certifies the whole box, else None
    g1,g2,g3,M,y,X,sg,F,c2,c1,c0=quantities(e,mu)
    if c1.a>0: return 'A1'                                   # phi>0 for all w (c2>0,c0>0 proven algebraically)
    if c2.a>0 and X.a>0:                                     # roots of phi have z=w^2<=|c1|/c2 ; lemma with phase<=ph<pi
        w=up(sqrt(up(-c1.a/c2.a))) if c1.a<0 else 5e-324; ph=up(w*tau_up(e,mu))
        if ph<3.0:
            k=dn(dn(sin(ph)*(1-1e-14))/ph)                   # sin(x)/x>=k on (0,ph]
            lhs=I(k)*(1-I(e.b)); rhs=I(e.b)+I(Fr(mu))/g2+(g1+g3+y+y*(I(Fr(mu))+w)/g2)/X
            if g3.b<=g1.a and lhs.a>rhs.b: return 'B'
    if c2.a>0 and c0.a>0 and c1.sq().b<(4*c0*c2).a: return 'A2'  # c2 z^2+c1 z+c0>0, hence phi>0
    if c2.a>0 and c0.a>0 and c1.b<0:                         # min of phi over z>0 at zc=-c1/(c2+sqrt(c2^2-3 c1))
        z=(-c1)/(c2+(c2.sq()-3*c1).sqrt()); f=((z+c2)*z+c1)*z+c0
        if f.a>0: return 'A3'
    return None
def cover(mu):
    mu=Fr(mu); g1,g2,g3=xi+mu,al+xi+mu,be+mu
    # upper bound of e_crit: Mc solves U M^2-M-V=0, U=aK/g2+1, V=g1 g3 kap/(B G) ; use rational bisection
    U=aK/g2+1; V=g1*g3/BG; lo,hi=Fr(0),Fr(1)
    for _ in range(50):
        m=(lo+hi)/2
        if U*m*m-m-V<0: lo=m
        else: hi=m
    ec=up(float(1-lo)); cnt={'A1':0,'A2':0,'A3':0,'B':0}; bmax=0; amin=1; st=[(0.0,1e-7)]; x=1e-7
    while x<ec: n=min(ec,x*1.5); st.append((x,n)); x=n
    depth=0
    while st:
        a,b=st.pop(); r=None
        try: r=test(I(a,b),mu)
        except AssertionError: r=None
        if r is None:
            m=(a+b)/2
            if not a<m<b or b-a<1e-15: return 'FAILED at',a,b,cnt
            st+=[(a,m),(m,b)]; continue
        cnt[r]+=1
        if r=='B': bmax=max(bmax,b)
        else: amin=min(amin,a)
        if sum(cnt.values())>900000: return 'too many boxes',cnt,a,b
    return 'COVERED [0,e_c], e_c<=%.6f'%ec,cnt,'method B used up to e=',bmax,'A from',amin
# exact algebra checks behind the lemma: (9) = (10), and the forms of c2,c0
def exact_checks():
    random.seed(1)
    class Cx:
        def __init__(s,a,b=0): s.a,s.b=Fr(a),Fr(b)
        def __add__(s,o): o=o if isinstance(o,Cx) else Cx(o); return Cx(s.a+o.a,s.b+o.b)
        __radd__=__add__
        def __neg__(s): return Cx(-s.a,-s.b)
        def __sub__(s,o): return s+(-(o if isinstance(o,Cx) else Cx(o)))
        def __rsub__(s,o): return Cx(o)-s
        def __mul__(s,o): o=o if isinstance(o,Cx) else Cx(o); return Cx(s.a*o.a-s.b*o.b,s.a*o.b+s.b*o.a)
        __rmul__=__mul__
        def eq(s,o): return s.a==o.a and s.b==o.b
    r=lambda:Fr(random.randint(1,60),random.randint(1,60))
    for _ in range(300):
        g1,g3,al_,m,R,p,M=r(),r(),r(),r(),r(),r(),Fr(random.randint(1,40),41); G_=r(); g2=g1+al_   # choose K,B,kappa from the equilibrium relations
        # R: al p + M G m R = G m R + g1 R  ; choose p accordingly
        p=(g1+(1-M)*G_*m)*R/al_; K_=g2*p/(M*G_*m*R); ka=r(); B_=m*(g3+(1-M)*G_*R)*(ka+p)/M; H=B_/(ka+p)**2
        l=Cx(0,r()); L=Cx(r(),-r()); W=1-L*M; X=G_*R; y=G_*m
        a=[[l+g1+y*W,Cx(-al_),X*W],[-(K_*y*M)*L,l+g2,-(K_*X*M)*L],[y*W,Cx(M*H),l+g3+X*W]]
        det=a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])+a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0])
        ten=X*((l+g1)*((l+g2)*W+(K_*M*M*H)*L))+(l+g3)*(l*l+l*(g1+g2+y*W)+(g2*(g1+y))*(1-L)); assert det.eq(ten)
        sg=p/(ka+p); e=1-M; assert X*K_*M*M*H==g2*sg*(g3+e*X)
        # phi coefficients
        F=g2*sg*(g3+e*X); A=lambda l:X*M*(l+g1)*(K_*M*H-(l+g2))-(l+g3)*(M*y*l+g2*(g1+y)); Bf=lambda l:(l+g2)*(X*(l+g1)+(l+g3)*(l+g1+y))
        w=l.b; Av,Bv=A(l),Bf(l); ph=Bv.a**2+Bv.b**2-Av.a**2-Av.b**2; z=w*w
        q0=X*g1+g3*(g1+y); Qb=(g1+y)**2+g3*g3+X*X+2*X*(y+g3); c2=g2*g2+g1*g1+2*g1*y+g3*g3+2*X*g3+e*(1+M)*(X+y)**2
        a2=-M*(X+y); a1=F-X*M*(g1+g2)-g2*(g1+y)-g3*M*y; a0=g1*F-X*M*g1*g2-g3*g2*(g1+y); s0=g1*F+X*e*g1*g2
        assert ph==z**3+c2*z*z+(g2*g2*Qb+q0*q0-a1*a1+2*a0*a2)*z+s0*(2*g2*q0-s0) and s0>0 and 2*g2*q0-s0>0 and c2>0
    return 'exact identities ok (300 random rational cases)'
if __name__=="__main__":
    import time; t=time.time()
    print(exact_checks()); print('mu=1/10000:',cover(Fr(1,10000)),'%.1fs'%(time.time()-t))
    for m in [Fr(x) for x in __import__("sys").argv[1:]]: print('mu',m,cover(m))
