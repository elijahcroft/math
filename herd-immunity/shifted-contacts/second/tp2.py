# joint law of (C_0, C') structure: h(m,d) from sum_j C(m,j) h(j,d) phi1(d+j)^(m-j) = phi0(d)^m ; test TP2 of H(d,k)=h(k-d,d)/(k-d)!
from fractions import Fraction as Fr
from math import comb, factorial
import random, sys
def hvals(M, d, phi0, phi1):
    h=[]
    for m in range(M+1):
        s = phi0(d)**m - sum(comb(m,j)*h[j]*phi1(d+j)**(m-j) for j in range(m))
        h.append(s)
    return h
def gconn(N, phi):   # g_k = P(all reach 1 in k-household): sum_k C(n-1,k-1) g_k phi(k)^(n-k) = 1
    g=[None]
    for n in range(1,N+1):
        g.append(1 - sum(comb(n-1,k-1)*g[k]*phi(k)**(n-k) for k in range(1,n)))
    return g
def test(N, phi0, phi1, desc):
    H = {}
    for d in range(1,N+1):
        h = hvals(N-d, d, phi0, phi1)
        for m in range(N-d+1): H[(d,d+m)] = h[m]/factorial(m)
    assert all(v>=0 for v in H.values()), desc
    bad=[]
    for d1 in range(1,N+1):
        for d2 in range(d1+1,N+1):
            for k1 in range(d1,N+1):
                for k2 in range(k1+1,N+1):
                    a = H.get((d1,k1),0)*H.get((d2,k2),0); b = H.get((d2,k1),0)*H.get((d1,k2),0)
                    if a < b: bad.append((d1,d2,k1,k2,float(a),float(b)))
    # also a(k) check & stochastic monotonicity of C_0 | conn'_k
    c = gconn(N, phi0); g1 = gconn(N, phi1)
    sto=[]; prevtail=None; av=[]
    for k in range(1,N+1):
        w = [comb(k-1,d-1)*c[d]*H[(d,k)]*factorial(k-d) for d in range(1,k+1)]
        tot = sum(w); assert tot == g1[k], (desc,k,tot,g1[k])
        av.append(sum((d+1)*w[d] for d in range(k))/tot)
        tail = [sum(w[d-1:])/tot for d in range(1,k+1)]
        if prevtail and any(tail[i] < prevtail[i] for i in range(len(prevtail))): sto.append(k)
        prevtail = tail
    mono = all(av[i+1]>=av[i] for i in range(N-1))
    return bad, sto, mono
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); nb=0; ns=0; nm=0; tot=0
for trial in range(int(sys.argv[3])):
    kind = random.choice(['const','exp','atoms','atoms','atoms'])
    if kind=='const':
        u = Fr(random.randint(1,99),100); a=random.randint(1,4); b=a+random.randint(0,6)
        phi0=lambda k,u=u,a=a: u**(a*k); phi1=lambda k,u=u,b=b: u**(b*k); desc=('const',u,a,b)
    elif kind=='exp':
        l0=Fr(random.randint(1,300),100); l1=l0*Fr(random.randint(10,80),10)
        phi0=lambda k,l=l0: 1/(1+k*l); phi1=lambda k,l=l1: 1/(1+k*l); desc=('exp',l0,l1)
    else:
        u = Fr(random.randint(1,99),100); a=random.randint(1,3); b=a+random.randint(0,5)
        na=random.choice([2,3]); ts=[random.choice([0,1,1,2,3,5,10,30]) for _ in range(na)]
        ws=[random.choice([1,1,1,10,100,1000]) for _ in range(na)]; W=sum(ws)
        if max(ts)==0: continue
        phi0=lambda k,u=u,a=a,ts=ts,ws=ws,W=W: sum(Fr(w,W)*u**(a*k*t) for w,t in zip(ws,ts))
        phi1=lambda k,u=u,b=b,ts=ts,ws=ws,W=W: sum(Fr(w,W)*u**(b*k*t) for w,t in zip(ws,ts))
        desc=('atoms',u,a,b,ts,ws)
    bad,sto,mono = test(N,phi0,phi1,desc); tot+=1
    if bad: nb+=1; (nb<=3) and print('TP2 FAIL', desc, bad[:3])
    if sto: ns+=1; (ns<=3) and print('STOCH FAIL', desc, sto)
    if not mono: nm+=1; print('MEAN FAIL', desc)
print('tested',tot,'tp2 fails',nb,'stoch fails',ns,'mean fails',nm)
