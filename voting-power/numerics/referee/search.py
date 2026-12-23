# random structured games, all quotas: look for large E*sqrt(p/D), E*sqrt(q(1-q)/D), and light sum vs block
import sys, time, random, numpy as np
from allq import dev_allq
random.seed(int(sys.argv[1])); T=float(sys.argv[2]); t0=time.time()
best={"Ep":(0,),"Eqq":(0,),"gap":(0,),"Ep_smallD":(0,),"Eqq_smallD":(0,)}; cnt=0
def game():
    style=random.choice("abcde")
    M=random.choice([30,60,120,250,500,1000]); K=random.choice([4,6,8,12,16,24,40])
    cl=[(K,M)]
    if style=="b": cl.append((random.choice([2,4,8,16]),M-random.choice([1,2,3,M//3,M//2])))
    if style=="c": cl.append((random.choice([1,2,3,5,10]),max(2,M//random.choice([3,5,8,12]))))
    if style=="d":
        m=max(2,int(M**0.5)); cl.append((random.choice([K,2*K,4*K]),m))
    if style=="e":
        cl.append((random.choice([2,4,8]),M//2)); cl.append((random.choice([2,4,8,16]),max(2,M//4)))
    nl=len(cl); lw=random.sample([1,2,3,4,5,7,9],random.choice([1,2,3]))
    cap=max(1,M//(3*sum(lw)))
    for a in lw:
        if all(a!=x for _,x in cl) and a<min(x for _,x in cl): cl.append((random.choice([1,3,10,30,100,200]) if random.random()<.5 else random.randint(1,min(200,cap*3)),a))
    return cl,list(range(nl,len(cl)))
while time.time()-t0<T:
    cl,li=game()
    if not li: continue
    W=sum(c*a for c,a in cl); n=sum(c for c,_ in cl)
    if W>30000 or n>700: continue
    d=dev_allq(cl); cnt+=1; Dw=max(a for _,a in cl); D=Dw/W
    Qa=np.arange(W+1); p=np.minimum(Qa,W-Qa)/W; qq=Qa*(W-Qa)/W**2
    E=np.abs(d).sum(0); ok=(np.minimum(Qa,W-Qa)>=Dw)
    Ls=np.abs(d[li]).sum(0); Lb=np.abs(d[li].sum(0))
    for key,arr in (("Ep",E*np.sqrt(p/D)*ok),("Eqq",E*np.sqrt(qq/D)*ok),("gap",(Ls-Lb)*np.sqrt(p/D)*ok)):
        j=int(np.argmax(arr))
        if arr[j]>best[key][0]: best[key]=(float(arr[j]),cl,j,W,float(E[j]))
        if D<0.03 and key!="gap" and arr[j]>best[key+"_smallD"][0]: best[key+"_smallD"]=(float(arr[j]),cl,j,W,float(E[j]))
print("games:",cnt)
for k,v in best.items(): print(k,v)
