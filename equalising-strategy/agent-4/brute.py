# Independent brute-force check (all graphs on N = n+1 <= 6 vertices, exact Fractions) of
#  Delta_n = 2 r + 4(n-1) pi2 + 2(n-1)(n-2) pi3 - (n-1)(n-2) sigma     (formula F)
#  P(a and b both separate 1 from 2, in the order 1,a,b,2) = pi3        (identity I)
# vertices: 0 = a, 1 = b, 2,3,4 = persons "1","2","3".
from fractions import Fraction as Fr
from itertools import combinations
import sys
def comps(N, adj, removed):
    lab=[-1]*N
    for s in range(N):
        if s in removed or lab[s]>=0: continue
        lab[s]=s; st=[s]
        while st:
            v=st.pop()
            for u in range(N):
                if u not in removed and lab[u]<0 and adj[v][u]:
                    lab[u]=s; st.append(u)
    return lab
def R(N,adj,removed):
    lab=comps(N,adj,removed); cnt={}
    for v in range(N):
        if lab[v]>=0: cnt[lab[v]]=cnt.get(lab[v],0)+1
    return sum(c*c for c in cnt.values())
def run(N,p):
    q=1-p; n=N-1
    edges=list(combinations(range(N),2)); E=len(edges)
    tot=dict(D=Fr(0),r=Fr(0),pi2=Fr(0),pi3=Fr(0),sig=Fr(0),ser=Fr(0),a=[Fr(0)]*3)
    for mask in range(1<<E):
        adj=[[0]*N for _ in range(N)]; m=0
        for i,(u,v) in enumerate(edges):
            if mask>>i&1: adj[u][v]=adj[v][u]=1; m+=1
        pr=p**m*q**(E-m)
        tot['D']+=pr*(R(N,adj,())-R(N,adj,(0,))-R(N,adj,(1,))+R(N,adj,(0,1)))
        full=comps(N,adj,()); noa=comps(N,adj,(0,)); nob=comps(N,adj,(1,)); noab=comps(N,adj,(0,1))
        if N>=2 and full[1]==full[0]: tot['r']+=pr          # b ~ a  (same law as 1 ~ a)
        if N>=3:
            # pi2: persons 1 (=vertex 1, i.e. b used as an ordinary vertex) and 2 connected to a, separated by a
            if full[1]==full[0] and full[2]==full[0] and noa[1]!=noa[2]: tot['pi2']+=pr
        if N>=4:
            x,y,z=1,2,3
            if full[x]==full[0] and full[y]==full[0] and full[z]==full[0] and len({noa[x],noa[y],noa[z]})==3: tot['pi3']+=pr
            # sigma: persons u=2,v=3 ; in G-a-b in different comps, each comp adjacent to a and to b
            u,v=2,3
            if noab[u]!=noab[v]:
                def adjto(c,t): return any(adj[t][s] for s in range(2,N) if noab[s]==c)
                if adjto(noab[u],0) and adjto(noab[u],1) and adjto(noab[v],0) and adjto(noab[v],1): tot['sig']+=pr
            # series: u ~ v in G, a separates u from b and v ; b separates v from a and u  (order u,a,b,v)
            if full[u]==full[v]:
                if noa[u]!=noa[v] and noa[u]!=noa[1] and nob[u]!=nob[v] and nob[v]!=nob[0]: tot['ser']+=pr
    return tot
if __name__=="__main__":
    for N in (3,4,5,6):
        for p in ([Fr(1,3),Fr(1,2),Fr(7,10)] if N<6 else [Fr(2,5)]):
            t=run(N,p); n=N-1
            F=2*t['r']+4*(n-1)*t['pi2']+2*(n-1)*(n-2)*t['pi3']-(n-1)*(n-2)*t['sig']
            print("N",N,"p",p,"Delta",float(t['D']),"formula F equal:",F==t['D'],"| series==pi3:",t['ser']==t['pi3'], float(t['ser']),float(t['pi3']),flush=True)
