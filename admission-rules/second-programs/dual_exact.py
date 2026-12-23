"""Exact: Lewis 2001, h(i+1,0)-h(i,0) is NOT increasing in q (prob. that a rejection is honoured)."""
from mdp import *
F=Fr
def run(q,N=12,extra=3,lam=F(5),beta=F(20),mu=(F(1),F(8)),p=(F(2,5),F(3,5)),R=(F(20),F(20)),C=F(0)):
    M=N+extra; st=[(0,0)]+[(i,j) for i in range(1,M+1) for j in range(3)]
    hold=lambda i: F(i,1000)+1000*max(0,i-N)      # convex, increasing, 0 at 0, -> infinity
    def ev(s):
        i,j=s; e=[]
        alts=[(0,s)]
        if i<M: alts.append((0,(i+1,j)))
        e.append((lam,alts))
        if i:
            dn=(i-1,0)
            if j: e.append((mu[j-1],[(0,dn)]))
            else:
                for c in (1,2):
                    if q<1: e.append((beta*p[c-1]*(1-q),[(-R[c-1],(i,c))]))
                    if q>0: e.append((beta*p[c-1]*q,[(-R[c-1],(i,c)),(C,dn)]))
        return e
    idx,Cc,E=compile_model(st,lambda s:hold(s[0]),ev); V,g,pol=solve_float(st,Cc,E,0)
    V,g,ties,gap=solve_exact(st,Cc,E,0,pol); h=lambda i,j=0:-V[idx[(i,j)]]
    lim=[next(i for i in range(0 if j==0 else 1,M+1) if i==M or h(i+1,j)<h(i,j)) for j in range(3)]
    serve=[[i for i in range(1,N+1) if R[c-1]+h(i,c)>h(i-1)-C] for c in (1,2)]
    return -g,[h(i+1)-h(i) for i in range(N+1)],ties,gap,lim,serve
if __name__=="__main__":
    r={}
    for q in (F(0),F(9,10),F(19,20),F(1)):
        g,d,ties,gap,lim,serve=run(q); r[q]=d
        print("q",q,"gain",float(g),"ties",ties,"gap",float(gap),"admission limits (assessing,class1,class2)",lim,"serve class1 at",serve[0],"class2 at",serve[1]); print("   ",[round(float(x),5) for x in d])
    a,b=r[F(9,10)][1],r[F(1)][1]; print("h(2,0)-h(1,0): q=9/10",float(a),"q=1",float(b),"exactly larger at 9/10:",a>b,"digits",len(str(b)))
