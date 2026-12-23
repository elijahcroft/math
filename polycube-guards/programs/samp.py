# second, independent check of "cube A does not see p": dense random search for a point a of A whose segment to p stays in P
import json,random,sys,time,glob
random.seed(3)
def inside(S,q): # q float point in closed union
    import itertools
    r=[[int(x//1)] if abs(x-round(x))>1e-12 else [round(x)-1,round(x)] for x in q]
    return any(t in S for t in itertools.product(*r))
def seg(S,p,a):
    ts={0.0,1.0}
    for i in range(3):
        d=a[i]-p[i]
        if d:
            for k in range(-2,40):
                t=(k-p[i])/d
                if 0<t<1: ts.add(t)
    ts=sorted(ts)
    return all(inside(S,[p[i]+(u+v)/2*(a[i]-p[i]) for i in range(3)]) for u,v in zip(ts,ts[1:]))
from fractions import Fraction as Fr
t0=time.time();tot=viol=0
for f in sorted(glob.glob('cert_*.json')):
    d=json.load(open(f));S=set(map(tuple,d['cubes']));P=[[float(Fr(x)) for x in p] for p in d['points']]
    seen=[[] for _ in P]
    for i,p in enumerate(P):
        for A in S:
            if max(abs(A[j]+.5-p[j]) for j in range(3))>6: continue
            hit=False
            for _ in range(250):
                a=[A[j]+random.choice([0,1,random.random()]) for j in range(3)]
                tot+=1
                if seg(S,p,a): hit=True;break
            if hit: seen[i].append(A)
    al=[a for s in seen for a in s];print(f,'m',d['m'],'g',d['g'],'size ok',len(S)==d['m'],'cubes seeing two witnesses (sampled):',len(al)-len(set(al)),[len(s) for s in seen])
