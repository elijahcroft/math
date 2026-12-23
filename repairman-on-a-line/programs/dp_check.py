# (a) exact DP with concave piecewise linear value functions, (b) trimmed DP with guarantee 1+eps ; both against brute force over ALL orders
import random,time,sys,math
from fractions import Fraction as Fr
from itertools import permutations
from check_ineq import cost
def envelope(L):
    L=sorted(set(L),key=lambda l:(-l[0],l[1]));st=[]
    for a,b in L:
        if st and st[-1][0]==a:continue
        while len(st)>1 and (b-st[-1][1])*(st[-2][0]-st[-1][0])<=(st[-1][1]-st[-2][1])*(st[-1][0]-a):st.pop()
        st.append((a,b))
    return st
def exact(l,pl,r,pr):
    a,b=len(l),len(r);phi={(a,b):[(Fr(0),Fr(0))]};W=lambda i,j:sum(pl[i:],Fr(0))+sum(pr[j:],Fr(0));mx=1
    for i in range(a,-1,-1):
        for j in range(b,-1,-1):
            if (i,j)==(a,b):continue
            Ls=[]
            if j<b:
                p=pr[j];c=p*(1+W(i,j+1));Ls+=[((1-p)*s-c,t+s*p*r[j]+c*r[j]) for s,t in phi[i,j+1]]
            if i<a:
                p=pl[i];c=p*(1+W(i+1,j));Ls+=[((1-p)*s+c,t-s*p*l[i]+c*l[i]) for s,t in phi[i+1,j]]
            phi[i,j]=envelope(Ls);mx=max(mx,len(phi[i,j]))
    return min(t for s,t in phi[0,0]),mx
def trimmed(l,pl,r,pr,eps):
    a,b=len(l),len(r);n=a+b;d=eps/(2*n);W=lambda i,j:sum(pl[i:],Fr(0))+sum(pr[j:],Fr(0));st={(0,0):{None:(Fr(0),Fr(0),Fr(0))}};kept=0
    cell=lambda z:None if z==0 else math.floor(math.log(z)/math.log1p(float(d)))
    for s in range(n):
        for i in range(max(0,s-b),min(a,s)+1):
            j=s-i
            for K,u,v in st[i,j].values():
                for side in (0,1):
                    if (i<a) if side==0 else (j<b):
                        p,y=(pl[i],l[i]) if side==0 else (pr[j],r[j]);key=(i+1,j) if side==0 else (i,j+1)
                        dist=(y+u-v) if side==0 else (y-u+v);K2=K+p*dist*(1+W(*key));u2=(1-p)*u+(p*y if side else 0);v2=(1-p)*v+(0 if side else p*y)
                        D=st.setdefault(key,{});c=(cell(u2),cell(v2))
                        if c not in D or K2<D[c][0]:D[c]=(K2,u2,v2)
    return min(x[0] for x in st[a,b].values())
if __name__=='__main__':
    random.seed(4);t0=time.time();c=0;w=0;mxx=0
    while time.time()-t0<50:
        n=random.randint(2,5);a=random.randint(0,n);l=sorted(Fr(random.randint(1,12)) for _ in range(a));r=sorted(Fr(random.randint(1,12)) for _ in range(n-a))
        pl=[random.choice([Fr(1,10),Fr(1,2),Fr(9,10),Fr(1),Fr(1,3)]) for _ in l];pr=[random.choice([Fr(1,10),Fr(1,2),Fr(9,10),Fr(1),Fr(1,3)]) for _ in r]
        y=[-z for z in l]+r;p=pl+pr;B=min(cost(o,y,p) for o in permutations(range(n)))
        E,mx=exact(l,pl,r,pr);assert E==B,(y,p,E,B);t=trimmed(l,pl,r,pr,Fr(1,2));assert B<=t<=B*Fr(3,2);w=max(w,t/B);mxx=max(mxx,mx);c+=1
    print('instances',c,'exact DP = brute force over all orders in every one; trimmed DP eps=1/2 worst ratio',float(w),'max pieces',mxx)
    y=[-1,-2,-5,2];p=[Fr(1,10),Fr(1,2),Fr(9,10),Fr(1,10)]
    res=sorted((cost(o,y,p),[y[i] for i in o]) for o in permutations(range(4)))
    print('instance for the simple DP: best',res[0],'second',res[1],'exact DP',exact([1,2,5],[Fr(1,10),Fr(1,2),Fr(9,10)],[2],[Fr(1,10)])[0])
