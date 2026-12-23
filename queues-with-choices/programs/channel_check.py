# checks of the proof that call-gapping is optimal for two channels (all policies, average reward)
import math, random
from channel_pi import run
def gval(tau,l,m,c):
    r=l+m;pi=l/r;kap=r/(m+r);x=math.exp(-r*tau)
    # D = d0 + d1 g ; plug in the second equation
    den=1-pi*kap*x*x; d0=((1-x)/r+x/m)/den; d1=-(x/m)/den; E=(1/x-1)/r
    # -c+pi(1-x)D = g tau - l tau/r - l (D-1/r) E
    # g (tau - l d1 E - pi(1-x) d1) = -c + pi(1-x) d0 + l tau/r + l(d0-1/r)E
    g=(-c+pi*(1-x)*d0+l*tau/r+l*(d0-1/r)*E)/(tau-l*d1*E-pi*(1-x)*d1)
    return g,d0+d1*g
if __name__=="__main__":
    random.seed(11); worst=9; wl=0
    for it in range(3000):
        l=10**random.uniform(-1.5,1.5);m=10**random.uniform(-1.5,1.5);r=l+m;pi=l/r;c=pi/r*random.uniform(.003,.97)
        a,b=1e-6/r,30/r
        ts=[a*(b/a)**(i/400) for i in range(401)]; j=max(range(401),key=lambda i:gval(ts[i],l,m,c)[0]); lo,hi=ts[max(j-1,0)],ts[min(j+1,400)]
        for _ in range(100):
            u,v=lo+(hi-lo)*.382,lo+(hi-lo)*.618
            if gval(u,l,m,c)[0]<gval(v,l,m,c)[0]: lo=u
            else: hi=v
        tau=(lo+hi)/2; g,D=gval(tau,l,m,c); x=math.exp(-r*tau); kap=r/(m+r); G0=(1-g)/m
        L=2*r*kap*D*pi*x-r*(g-pi)/m; wl=max(wl,abs(L)/g)
        assert g>pi*(1-1e-9) and D>0
        S0=lambda p:-c+p*D
        d=lambda t:1/r+(D-1/r)*math.exp(r*t)
        h=lambda t:g*t-l*t/r-l*(D-1/r)*(math.exp(r*t)-1)/r   # h(0)=0
        assert abs(h(tau)-S0(pi*(1-x)))<1e-6*(1+D)
        A1=S0(1)+G0+D*(pi-1)*kap; H1=S0(1)
        for i in range(41):
            p=i/40
            if p<pi*(1-x): t=-math.log(1-p/pi)/r; H=h(t);A=H+d(t)
            else: H=S0(p);A=H+G0+D*(pi-p)*kap; assert 2*r*kap*D*(pi-p)-r*(g-pi)/m<=1e-5*(1+r)
            assert H>=S0(p)-1e-7*(1+D); s1=-c+p*A1+(1-p)*H1; worst=min(worst,(A-s1)/c); assert A-s1>=c*(1-1e-6)
    print("3000 parameter sets: all optimality inequalities hold; |L(tau*)|/g <=",wl,"min (A-S1)/c =",worst)
    for l,m,c in ((1.,1.,.05),(.5,2.,.02),(3.,1.,.1)):
        best=max((gval(t/1000/(l+m),l,m,c)[0],t/1000) for t in range(10,8000,5))
        for dt in (.05,.025): g,p=run(l,m,c,dt/(l+m),int(6/dt)); print(l,m,c,"formula g*",round(best[0],5),"r tau*",best[1],"| policy iteration dt",dt,round(g,5))
