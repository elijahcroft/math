import random,subprocess,itertools
from collections import Counter
random.seed(3)
def brute(d,T):
    q=Counter(d); ks=sorted(q); n=0
    for w in itertools.product(ks,repeat=T):
        ok=True
        for x in ks:
            p=[t for t,y in enumerate(w) if y==x]; m=len(p)
            if m==0: ok=False;break
            k=q[x]
            # k-th next copy at most x slots later in the infinite repetition
            for i in range(m):
                j=i+k; 
                if p[j%m]+T*(j//m)-p[i]>x: ok=False;break
            if not ok: break
        n+=ok
    return n
c=0;nz=0
while c<40:
    n=random.randint(3,5); d=sorted(random.randint(2,9) for _ in range(n))
    if sum(1/x for x in d)>1 or len(set(d))>4: continue
    Tm=11 if len(set(d))<4 else 9
    b=[brute(d,T) for T in range(1,Tm+1)]
    o=subprocess.run(['java','-Xmx200m','-cp','cls','Trace',str(Tm)]+list(map(str,d)),capture_output=True,text=True).stdout.split()
    o=list(map(int,o)) if o else [0]*Tm
    assert b==o,(d,b,o); c+=1; nz+=any(b)
print('40 limit vectors agree; with at least one word:',nz)
