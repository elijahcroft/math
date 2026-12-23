# T3: for multi-scale games, sum_i |V_i[Psi_k](x)| * sqrt(q N_k) level by level (heavies and lights separately); smoothing constant Lam
from lemmas import *
from math import ceil
def run(ws,q,Lam=20,xs=5):
    ws=sorted(ws,reverse=True); W=sum(ws); n=len(ws); D=ws[0]/W
    N=[1/D]; k=1
    while 2**k*ceil(1/D)<=n: N.append(2**k*ceil(1/D)); k+=1
    lam=[Lam*ws[0]]+[Lam*ws[Nk-1] for Nk in N[1:]]+[0]
    vals=sorted(set(ws),reverse=True); cnt={v:ws.count(v) for v in vals}
    ts,tw=[],[]
    for a,b in ((q/4,q/2),(q/2,3*q/2),(3*q/2,7*q/4)):
        u,v=gl(24 if b-a<q/2 else 60,a,b); ts+=list(u); tw+=list(v)
    Q0=int(q*W); out=[]
    Kt={}
    y=np.arange(-W-1,W+2)-.5
    for l in set(lam): Kt[l]=Kf(y,l)
    dists={}
    for v in vals:
        r=list(ws); r.remove(v); dists[v]=[dist(r,t) for t in ts]
    et=beta(np.array(ts),q)*np.array(tw)
    res=[]
    for k in range(len(N)):
        Psi=Kt[lam[k+1]]-Kt[lam[k]]; H=2*N[k] if k else 2*ceil(1/D)
        H=min(n,H) if k<len(N)-1 else n
        rank=0; best=0
        for Q in range(Q0-xs,Q0+xs+1):
            heavy=light=0; seen=0
            for v in vals:
                V=0
                for e,d in zip(et,dists[v]):
                    s=np.arange(len(d)); a=Psi[(Q-s)+W+1]; b=Psi[np.clip((Q-v-s)+W+1,0,len(Psi)-1)]
                    V+=e*(d@(a-b))
                h=max(0,min(cnt[v],H-seen)); heavy+=h*abs(V); light+=(cnt[v]-h)*abs(V); seen+=cnt[v]
            best=max(best,(heavy+light)*sqrt(q*N[k]))
        res.append((round(N[k],1),round(best,4)))
    return D,res
if __name__=="__main__":
    for name,ws,q in [("two class",[30]*21+[1]*15,.5),("two class q=.2",[30]*21+[1]*15,.2),
        ("three scales",[100]*10+[10]*20+[1]*200,.5),("three scales b",[120]*12+[11]*12+[1]*100,.4),
        ("near equal",[21]*20+[19]*20,.5),("geometric",[2**j for j in range(8) for _ in range(6)],.5)]:
        print(name,run(ws,q),flush=True)
