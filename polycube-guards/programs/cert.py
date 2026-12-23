# usage: cert.py absfile g index  -> make concrete polycubes from an abstract shape, certify exactly that g guards are needed
import sys,json,itertools,random
from fractions import Fraction as Fr
from exact_vis import Poly,hit
D=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
f,g,idx=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]);random.seed(5)
key=json.load(open(f))[idx]
A=[]
for t in key.split(','):
    t=int(float(t));h=t%8;t//=8;A.append(((t>>12,(t>>6)&63,t&63),h))
sol=[a[0] for a in A];S=set(sol)
def conc():
    c=list(sol)
    for v,h in A:
        nb=[tuple(v[i]+d[i] for i in range(3)) for d in D];par=[q for q in nb if q in S]
        opts=[]
        for q in nb:
            if q in c: continue
            straight=any(all(2*v[i]-p[i]==q[i] for i in range(3)) for p in par)
            other=sum(tuple(q[i]+d[i] for i in range(3)) in c for d in D)-1
            opts.append((straight,other,random.random(),q))
        opts.sort()
        for k in range(h):
            if k>=len(opts): return None
            c.append(opts[k][3])
    return c
for att in range(6):
    c=conc()
    if c is None: continue
    P=Poly(c);cs=set(c);leaf=[q for q in c if sum(tuple(q[i]+d[i] for i in range(3)) in cs for d in D)==1]
    W=[]
    for q in leaf:
        b=[p for p in c if sum(abs(p[i]-q[i]) for i in range(3))==1][0]
        dr=[q[i]-b[i] for i in range(3)]
        for s in itertools.product([Fr(1,17),Fr(16,17)],repeat=2):
            s=list(s);p=[]
            for i in range(3):
                o=Fr(16,17) if dr[i]==1 else Fr(1,17) if dr[i]==-1 else s.pop()
                p.append(q[i]+o+Fr(1,1009*(i+2)))
            p=tuple(p);m=0
            for j,X in enumerate(P.c):
                if P.sees(X,p) is not None:m|=1<<j
            W.append((p,m))
    ms=[w[1] for w in W]
    if not hit(ms,g-1):
        # try to pick g points no two of which share a guard
        order=sorted(W,key=lambda w:bin(w[1]).count('1'));best=[]
        def rec(i,used,ch):
            global best
            if len(ch)>len(best):best=ch[:]
            if len(best)>=g or i>=len(order):return
            for j in range(i,len(order)):
                if len(best)>=g:return
                if not order[j][1]&used:rec(j+1,used|order[j][1],ch+[order[j]])
        if g<=12: rec(0,0,[])
        print(json.dumps({'m':len(c),'g':g,'cubes':c,'disjoint_witnesses':len(best)>=g,'points':[[str(x) for x in w[0]] for w in best] if len(best)>=g else None}));break
else: print(f,idx,'no certificate found')
