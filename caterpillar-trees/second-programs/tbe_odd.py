import sys; sys.path.insert(0,'code')
from tbe_dom import *
from collections import Counter
for n in (7,9,11,13):
    T=unrooted(n); c='L'
    for _ in range(n-2): c=('L',c)
    Ks=range(2,n+1); gc=[count(c,1,1-K,K) for K in Ks]; S=Counter(); ta=0; pr=[0]*len(Ks); prb=[0]*len(Ks)
    for k,t in T.items():
        g=[count(t,1,1-K,K) for K in Ks]; d=[a-b for a,b in zip(g,gc)]
        if n<=11: print(n,d[:8],sum(d))
        tails=[sum(d[i:]) for i in range(len(d))]
        if min(tails)<0: ta+=1
        for i in range(len(d)-1):
            if d[i]+d[i+1]<0: pr[i]+=1
        for i in range(len(d)):
            if d[i]<0: prb[i]+=1
    print('n',n,'tail sums negative',ta,'pair sums negative by K',pr,'single negative by K',prb)
