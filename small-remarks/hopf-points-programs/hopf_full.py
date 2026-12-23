# correct counter: Case II set in e=1-M may be a union of intervals
import numpy as np, math
from hopf_core import coef, roots
def gparams(al,K,BG,KoG,be,xi,mu): return (xi+mu,al+xi+mu,be+mu,K*al,BG,1.0,KoG)
def ecrit(p):
    g1,g2,g3,aK,BG,kap,KoG=p; U=aK/g2+1; V=g1*g3*kap/BG; return 1-(1/(2*U)+math.sqrt(1/(4*U*U)+V/U))
def two_(e,p): 
    c=coef(np.atleast_1d(np.asarray(e,float)),*p); return roots(c[0],c[1],c[2],2)[0]
def intervals(p,n=4000):
    ec=ecrit(p)
    if ec<=0: return [],ec
    g=np.unique(np.concatenate([[0.],ec*10**np.linspace(-12,-1e-9,n),ec*np.linspace(0,1,n)[1:-1]])); t=two_(g,p); out=[]; i=0
    while i<len(g):
        if not t[i]: i+=1; continue
        j=i
        while j+1<len(g) and t[j+1]: j+=1
        def bis(a,b): # a true, b false
            for _ in range(60):
                m=(a+b)/2
                if two_(m,p)[0]: a=m
                else: b=m
            return a
        out.append((g[i] if i==0 else bis(g[i],g[i-1]), g[j] if j==len(g)-1 else bis(g[j],g[j+1]))); i=j+1
    return out,ec
def branch(e,p,mu):
    c2,c1,c0,A,B,ok,st=coef(e,*p); two,w1,w2=roots(c2,c1,c0,60); tau=-np.log1p(-e)/mu; F=[]
    for w in (w1,w2):
        th=np.angle(-B(w)/A(w)); th=np.where(th>0,th-2*np.pi,th); F.append((w*tau+th)/(2*np.pi))
    return two,w1,w2,tau,F
def count(p,mu,n=1500):
    I,ec=intervals(p); tot=0; info=[]
    for a,b in I:
        u=np.linspace(0,1,n+2)[1:-1]
        if a==0: e=np.unique(np.concatenate([b*10**(-10*(1-u)),b*(1-(1-u)**2)]))
        else: e=np.unique(np.concatenate([a+(b-a)*(np.sin(np.pi*u/2)**2), ]))
        two,w1,w2,tau,F=branch(e,p,mu); e=e[two]; F=[f[two] for f in F]
        pth=np.concatenate([F[0],F[1][::-1]]) if a==0 else np.concatenate([F[0],F[1][::-1],F[0][:1]])
        c=int(np.abs(np.diff(np.floor(pth))).sum()); tot+=c; info.append((a,b,c,round(float(pth.min()),3),round(float(pth.max()),3)))
    return tot,info
if __name__=="__main__":
    base=10**np.array([-1.438,2.187,-3.213,-4.395,-4.977,-0.762])
    for mu in (1e-7,1e-6,1e-5,3e-5,1e-4,2e-4,5e-4,1e-3,2e-3,3e-3,5e-3):
        print('mu',mu,*count(gparams(*base,mu),mu))
    print('paper',[count(gparams(0.9729,0.0650,0.45*0.9602/92.3346,0.0650/(0.9602*92.3346),0.00233,0.0233,m),m) for m in (5e-5,7e-5,1.8e-4)])
