# T4: structural claims on exact instances
from core import *
import core, random
random.seed(11)
def slope(x,k,sgn,g):
    """one-sided derivative dL_k/dy of firm k (index) moving in direction sgn; None if blocked by the wall"""
    rest=x[:k]+x[k+1:]; y0=x[k]
    if not (0<=y0+sgn*F(1,10**9)<=1): return None
    eps=F(1,10**6)
    while True:
        y1=y0+sgn*eps
        c0,c1,lo,hi=core._piece(rest,g,y1)
        if lo<=min(y0,y1) and hi>=max(y0,y1): return c1
        eps/=1000
def bounds(x,L):
    b=[F(0)]
    for l in L: b.append(b[-1]+l)
    return b
st=dict(out=0,pair=0,triple=0,any=0)
for _ in range(4000):
    n=random.randint(2,8); g=F(random.randint(1,300),random.randint(1,60))
    x=sorted(F(random.randint(0,10),10) for _ in range(n)); L=solve(x,g); b=bounds(x,L)
    i=0
    while i<n:
        j=i
        while j+1<n and x[j+1]==x[i]: j+=1
        a=x[i]
        if j==i:
            if b[i+1]<a:   # right-outside: moving left gains
                s=slope(x,i,-1,g); assert s is not None and s<0; st['out']+=1
            if b[i]>a:
                s=slope(x,i,1,g); assert s is not None and s>0; st['out']+=1
        else:
            # group i..j at a.  last firm's left boundary b[j] > a -> last moves right gains ; first firm's right boundary b[i+1]<a -> first moves left gains
            hit=False
            if b[j]>a:
                s=slope(x,j,1,g); assert s is not None and s>0; hit=True
            if b[i+1]<a:
                s=slope(x,i,-1,g); assert s is not None and s<0; hit=True
            if j-i>=2: assert hit; st['triple']+=1
            elif hit: st['pair']+=1
        i=j+1
print('structural ok',st)

# odd n: the three surviving families; even n: candidate.  predicted profitable local move must be profitable for every g
def geo(n,g):
    r=g/(1+g); return r
tested=0
for n in (3,5,7,9):
    q=(n+1)//2
    for g in [F(1,50),F(1,3),F(1),F(3),F(10),F(50),F(400),F(5000)]:
        r=g/(1+g)
        # family (b): pair (q,q+1) at b_q, others single at ends.  L_i=L1 r^(i-1) (i<=q), L_{q+1}=L_q, L_{n+1-i}=Ln r^(i-1) (i<=q-1), Ln r^(q-2) = L_{q+1}
        Ll=[r**i for i in range(q)]              # L_1..L_q up to factor
        Lq1=Ll[-1]; Ln=Lq1/r**(q-2) if q>=2 else None
        Lr=[Ln*r**(i) for i in range(q-1)]       # L_n, L_{n-1}, ..., L_{q+1}
        Ls=Ll+Lr[::-1]; s=sum(Ls); Ls=[v/s for v in Ls]; b=bounds(None,Ls)
        x=[b[i+1] for i in range(q)]+[b[i] for i in range(q,n)]     # x_i=b_i (i<=q), x_i=b_{i-1} (i>=q+1)
        assert x==sorted(x) and x[q-1]==x[q]
        L=solve(x,g); assert L==Ls
        s_=slope(x,q-1,-1,g); assert s_<0, (n,g,'b')
        # family (a): all single; firm q strictly inside [x_{q-1},x_{q+1}] at fraction f
        for f in (F(1,7),F(1,2),F(5,6)):
            # unknown scale: L_i=A r^(i-1) i<=q-1 ; L_{n+1-i}=B r^(i-1) i<=q-1 ; L_q=C ; x_q=b_{q-1}+f*C
            # g(C - A r^(q-2)) = -f C ; g(B r^(q-2) - C) = (1-f) C
            C=F(1); A=(C+f*C/g)/r**(q-2) if q>=2 else None; B=(C+(1-f)*C/g)/r**(q-2)
            Ls=[A*r**i for i in range(q-1)]+[C]+[B*r**i for i in range(q-1)][::-1]; s=sum(Ls); Ls=[v/s for v in Ls]; b=bounds(None,Ls)
            x=[b[i+1] for i in range(q-1)]+[b[q-1]+f*Ls[q-1]]+[b[i] for i in range(q,n)]
            assert x==sorted(x)
            L=solve(x,g); assert L==Ls,(n,g,f)
            sr=slope(x,q-1,1,g); sl=slope(x,q-1,-1,g)
            assert sr>0 and sl<0,(n,g,f,sr,sl)
            tested+=1
print('odd families ok',tested)
