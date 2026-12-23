# exact check of Lemma P(n) for GENERAL finite reward laws F (special), G (others) with F >=st G, nondecreasing utility phi
from fractions import Fraction as Q
import random,time
def rnd(d,D=20):
    c=sorted(random.randint(0,D) for _ in range(d-1)); c=[0]+c+[D]; return [Q(c[i+1]-c[i],D) for i in range(d)]
random.seed(3); t=time.time(); cnt=0; bad=0; skipped=0; mainbad=0
while time.time()-t<50:
    d=random.choice([2,3,4]); m=random.choice([2,3,4]); n=random.choice([1,2,3,4] if d<4 else [1,2,3])
    f,g=rnd(d),rnd(d); 
    cf=[sum(f[i:]) for i in range(d)]; cg=[sum(g[i:]) for i in range(d)]
    f=[max(cf[i],cg[i])-(max(cf[i+1],cg[i+1]) if i+1<d else 0) for i in range(d)]
    if f==g or min(f)<0: continue
    y=sorted(random.sample(range(0,12),d)); phi_=[0]
    for _ in range(12*5): phi_.append(phi_[-1]+random.choice([0,0,1,5,random.randint(0,40)]))
    phi=lambda c:phi_[c]
    w=tuple(Q(random.randint(1,9999)) for _ in range(m))
    def upd(w,i,o): return tuple(w[l]*(f[o] if l==i else g[o]) for l in range(m))
    ties=[0]
    def arg(w):
        M=max(w); 
        if M>0 and w.count(M)>1: ties[0]+=1
        return w.index(M)
    def A(h,i,w,n,c):   # law under H_h, first arm i then myopic
        law=f if i==h else g; r=Q(0)
        for o in range(d):
            if law[o]:
                w2=upd(w,i,o)
                r+=law[o]*(Q(phi(c+y[o])) if n==1 else A(h,arg(w2),w2,n-1,c+y[o]))
        return r
    def V(w,n,c):
        if n==0: return sum(w)*phi(c)
        return max(sum(V(upd(w,i,o),n-1,c+y[o]) for o in range(d)) for i in range(m))
    def Myo(w,n,c):
        if n==0: return sum(w)*phi(c)
        i=arg(w); return sum(Myo(upd(w,i,o),n-1,c+y[o]) for o in range(d))
    M=max(range(1,m),key=lambda i:w[i])
    x=A(0,0,w,n,0)-A(0,M,w,n,0)
    if ties[0]: skipped+=1
    else:
        cnt+=1; bad+= x<0
    if d**n*m**n<20000: mainbad+= V(w,n,0)!=Myo(w,n,0)
print("lemma tests",cnt,"fail",bad,"ties skipped",skipped,"myopic optimal fails (general rewards, utility)",mainbad)
