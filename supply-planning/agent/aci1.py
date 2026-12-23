# Jaksic thesis Conj 2.1/2.2 (advance capacity information). exact DP over integers with Fractions
from fractions import Fraction as Fr
from functools import lru_cache
import random, time, sys
def ystar(h,b,al,Ds,q,ymax,eps=None):
    """periods 0..n ; Ds[t]=dict demand->prob ; q=(q1..qn) future capacities. returns smallest minimiser of J_0 over integers, and J values"""
    n=len(q)
    def C(t,y): return sum(p*(h*(y-d) if y>=d else b*(d-y)) for d,p in Ds[t].items())
    @lru_cache(None)
    def J(t,y): 
        v=C(t,y)
        if t<n: v+=al*sum(p*f(t+1,y-d) for d,p in Ds[t].items())
        return v
    @lru_cache(None)
    def f(t,x): return min(J(t,x+z) for z in range(q[t-1]+1))
    vals=[J(0,y) for y in range(-2,ymax+1)]; m=min(vals); return vals.index(m)-2, vals
if __name__=="__main__":
    Ds=[{0:Fr(4,5),10:Fr(1,5)},{0:Fr(1)},{2:Fr(1)}]
    for q in ((1,1),(0,1),(1,0)):
        y,v=ystar(Fr(1),Fr(2),Fr(1),Ds,q,14); print('q',q,'base stock',y,'J(0..4)=',[str(z) for z in v[2:7]], 'unique',v.count(min(v))==1)
    rnd=random.Random(1); t0=time.time(); c=[0]*5; ex={}
    while time.time()-t0<50:
        n=rnd.choice([2,2,3]); st=rnd.random()<.5; mx=rnd.choice([3,5,8])
        def dist():
            k=rnd.randint(1,3); s=rnd.sample(range(mx+1),k); w=[rnd.randint(1,9) for _ in s]; t=sum(w); return {a:Fr(z,t) for a,z in zip(s,w)}
        D0=dist(); Ds=[D0]*(n+1) if st else [dist() for _ in range(n+1)]
        h=Fr(1); b=Fr(rnd.randint(1,20),rnd.choice([1,2])); al=rnd.choice([Fr(1),Fr(9,10)]); eta=rnd.randint(1,3); q=[rnd.randint(eta,eta+3) for _ in range(n)]
        cut=lambda i: tuple(z-(eta if j==i else 0) for j,z in enumerate(q))
        Y=lambda qq: ystar(h,b,al,Ds,qq,(n+1)*mx+2)[0]
        y0=Y(tuple(q)); ys=[Y(cut(i)) for i in range(n)]; c[0]+=1; c[1]+=st
        if any(ys[i]<ys[i+1] for i in range(n-1)): c[2]+=1; c[3]+=st; ex.setdefault(('2.1',st),(Ds,str(b),str(al),eta,q,y0,ys)) 
        if any(y-y0>eta for y in ys): c[4]+=1; ex.setdefault('2.2',(Ds,str(b),str(al),eta,q,y0,ys))
    print('instances',c[0],'stationary',c[1],'| 2.1 violated',c[2],'of which stationary',c[3],'| 2.2 violated',c[4])
    for k,v in ex.items(): print(k,[{a:str(p) for a,p in d.items()} for d in v[0]],v[1:])
