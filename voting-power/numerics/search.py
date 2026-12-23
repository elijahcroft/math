# T4: hill climb for large E*sqrt(min(q,1-q)/D), up to 4 weight classes on different scales
from core import *
import random,time,sys
random.seed(int(sys.argv[1])); T0=time.time(); best=(0,)
def val(cl,Q):
    W=sum(c*w for c,w in cl); D=max(w for c,w in cl if c)/W
    e,_=E_float(cl,Q); return e*sqrt(min(Q,W-Q)/W/D)
def rnd():
    m=random.choice([2,3,4]); s=sorted({random.choice([1,1,2,3,5,8,10,15,25,40,60]) for _ in range(m)},reverse=True)
    cl=[(random.choice([1,2,3,5,8,12,16]),w) for w in s]; W=sum(c*w for c,w in cl); return (cl,random.randint(max(1,W//10),W-1)) if W>=3 else rnd()
tops={}
while time.time()-T0<float(sys.argv[2]):
    cl,Q=rnd(); v=val(cl,Q); bad=0
    while bad<40 and time.time()-T0<float(sys.argv[2]):
        c2=[list(x) for x in cl]; i=random.randrange(len(c2)); r=random.random()
        if r<.35: c2[i][0]=max(1,c2[i][0]+random.choice([-3,-1,1,3]))
        elif r<.6: c2[i][1]=max(1,c2[i][1]+random.choice([-5,-1,1,5]))
        W=sum(c*w for c,w in c2); Q2=min(W-1,max(1,Q+random.choice([0,-8,-3,-1,1,3,8])))
        if W>1600 or W<2 or sum(c for c,_ in c2)>70: bad+=1; continue
        c2=[tuple(x) for x in c2]; v2=val(c2,Q2)
        if v2>v+1e-12: cl,Q,v,bad=c2,Q2,v2,0
        else: bad+=1
    W=sum(c*w for c,w in cl);D=max(w for _,w in cl)/W; key=int(1/D)//4
    if v>tops.get(key,(0,))[0]: tops[key]=(v,cl,Q,W,D)
for k in sorted(tops): print("1/D in",(4*k,4*k+4),round(tops[k][0],4),tops[k][1:4])
