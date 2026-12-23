# Referee tests for the proof in exact-rule.md, written independently (own code for V and its inverse).
import numpy as np, sys
from lib2 import Vg
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def Cn(u, r, a, w, N, base):
    """N-fold application of the recursion to base function (callable on [0,1]); u>=0 any size (homogeneous)."""
    A=1+a; p=A/(1+r); q=1-w
    u=np.array(u,float).copy()
    scale=np.ones_like(u)
    # bring into (0,1]
    for _ in range(60):
        m=u>1; u[m]*=w; scale[m]/=p
    ks=[];
    x=u.copy(); zero_at=np.full(u.shape,-1)
    for lev in range(N):
        k=np.zeros(u.shape)
        for _ in range(400):
            m=(x<=w)&(x>0)
            if not m.any(): break
            x[m]/=w; k[m]+=1
        ks.append((k, x<=0))
        x=np.where(x>0,(x-w)/q,0.0); x=np.clip(x,0,1)
    val=base(x)
    for lev in range(N-1,-1,-1):
        k,z=ks[lev]
        val=np.where(z,0.0,p**k*np.minimum(1.0,p+p*r*val))
    return scale*val
def run(ntr=40,npts=3000):
    worst={}
    def rec(name,val):
        worst[name]=min(worst.get(name,9),float(np.min(val)))
    for tr in range(ntr):
        # ---- Section 3 regime: r<=1, w in [1/2, p0]
        r=rng.uniform(0.05,1.0); p0=1/(1+r); w=p0 if tr%3==0 else rng.uniform(0.5,p0)
        a=r*rng.uniform(0.001,0.999); A=1+a; p=A*p0; q=1-w; lam=q/w
        idf=lambda x:x
        C =lambda u: Cn(u,r,a,w,70,idf)
        C0=lambda u: Cn(u,r,0.0,w,70,idf)
        u=rng.random(npts); v=u*rng.random(npts)
        rec("1.1 V(C(u))>=u", Vg(np.minimum(C(u)*(1+1e-12),1),r,a,w,150)-u+1e-9)
        rec("1.1 V(C(u)-)<u", u-Vg(C(u)*(1-1e-9),r,a,w,150)+1e-6)
        rec("(M) lower", C0(u)-u); rec("(M) upper", u+(p0-w)/q-C0(u))
        uu=rng.random(npts)*3
        rec("(R0)", C0(lam*uu)-r*C0(uu)); 
        vv=uu*rng.random(npts)
        rec("(T0)", C0(uu)+r*C0(vv)-C0(uu+lam*vv)); rec("(S0)", C0(uu)+C0(vv)-C0(uu+vv))
        rec("(L)", C(u)-np.minimum(1,A*C0(u))); rec("(U)", A*C0(u)+a/r-C(u))
        Y=1+rng.random(npts)*(1/w-1)
        k=int(np.floor(np.log(1/lam)/np.log(1/w)+1e-12))
        if k>=1: rec("3.3 C(Y)<=A C0(Y) (k>=1)", A*C0(Y)-C(Y))
        B = Cn(np.array([1/lam]),r,a,w,70,idf)[0] <= 1/r+1e-12
        if p>=r: rec("3.3 (B) when p>=r", 1/r-Cn(np.array([1/lam]),r,a,w,70,idf)[0])
        if B:
            rec("(S) given B", C(uu)+C(vv)-C(uu+vv)); rec("(T) given B", C(uu)+r*C(vv)-C(uu+lam*vv))
            kap=np.log(p)/np.log(p0)
            for n in (0,1,2,5):
                Cn_=lambda t: Cn(t,r,a,w,n,lambda x:Cn(x,r,0.0,w,60,idf)**kap)
                rec("(S_n) sec3", Cn_(uu)+Cn_(vv)-Cn_(uu+vv))
        # ---- Section 4 regime: w<=1/2, r<=lam
        w=rng.uniform(0.05,0.5); q=1-w; lam=q/w
        r=rng.uniform(0.05,lam) if tr%2 else rng.uniform(0.05,min(lam,1.5)); p0=1/(1+r)
        a=r*10**rng.uniform(-3,0)*0.999; A=1+a; p=A*p0
        if p*r>=1: continue
        C =lambda t: Cn(t,r,a,w,90,idf)
        if C(np.array([1/lam]))[0] > 1/r: 
            worst["sec4 skipped (B fails)"]=worst.get("sec4 skipped (B fails)",0)+1; continue
        worst["sec4 tested"]=worst.get("sec4 tested",0)+1
        kap=np.log(p)/np.log(w)
        uu=rng.random(npts)*3; vv=uu*rng.random(npts)
        rec("(T) sec4", C(uu)+r*C(vv)-C(uu+lam*vv)); rec("(S) sec4", C(uu)+C(vv)-C(uu+vv))
        u=rng.random(npts); v=1-u*rng.random(npts)
        l=rng.random(npts)/lam
        for n in (0,1,2,3,6,20):
            Cm =lambda t: Cn(t,r,a,w,n,lambda x:x**kap)
            Cm1=lambda t: Cn(t,r,a,w,n+1,lambda x:x**kap)
            rec("(S_n)", Cm(uu)+Cm(vv)-Cm(uu+vv)); rec("(T_n)", Cm(uu)+r*Cm(vv)-Cm(uu+lam*vv))
            rec("(A_n)", Cm(u)+Cm(v)-1-Cm(u+v-1))
            rec("(R_n)", Cm1(lam*uu)-r*Cm(uu))
            rec("(E)", 2-1/p+r*Cm(1-l)-Cm1(1-lam*l))
            rec("C_n<=C_n+1", Cm1(uu)-Cm(uu))
    for k,v in worst.items(): print(f"{k:32s} {v:+.3e}")
if __name__=="__main__": run()
