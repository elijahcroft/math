# second, separate check: E min of k iid hitting times = sum_t S(t)^k by direct iteration, bigger chains, k up to 64
import numpy as np
rng=np.random.default_rng(11);worst=0;cnt=0;tight=9
for t in range(400):
    n=int(rng.integers(2,25));A=(rng.random((n,n))<rng.uniform(.1,.9))*np.exp(rng.normal(size=(n,n))*rng.uniform(0,3))
    if rng.random()<.6:A=A+A.T
    for i in range(n):A[i,(i+1)%n]+=.05;A[(i+1)%n,i]+=.05
    P=A/A.sum(1,keepdims=True);h=np.zeros((n,n))
    for v in range(n):
        o=[i for i in range(n) if i!=v];h[o,v]=np.linalg.solve(np.eye(n-1)-P[np.ix_(o,o)],np.ones(n-1))
    M=h.max();u,v=np.unravel_index(h.argmax(),h.shape)
    if M>20000:continue
    o=[i for i in range(n) if i!=v];Q=P[np.ix_(o,o)];s=np.ones(n-1);iu=o.index(u);S=[]
    while s.max()>1e-14 and len(S)<400000:S.append(s[iu]);s=Q@s
    S=np.array(S)
    for k in (2,3,5,16,64):
        e=(S**k).sum();b=1/(1-(1-1/M)**k);cnt+=1;worst=max(worst,M/e/k);tight=min(tight,e/b);assert e>=b*(1-1e-9) and M/e<=k*(1+1e-9)
print("cases",cnt,"largest speed-up/k",worst,"smallest value/sharp bound",tight)
