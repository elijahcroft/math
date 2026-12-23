from kj_exact import *
import itertools
hits=[]
for l1,l2,l3,m1,m2,m3,al in itertools.product((1,),(1,),(1,2,5,10,20),(1,2,5,10),(1,2,5,10),(1,2),(1,)):
  for R2 in (3,4,5,6,8):
    for R1 in range(R2+1,61):
        res=[]
        for r3 in (0,R2-1):
            par=([F(l1),F(l2),F(l3)],[F(m1),F(m2),F(m3)],[F(1,2),F(0)],[1,1,1],[F(1),F(1),F(r3)],[F(R1),F(R2)])
            st,idx,V,g=solve(par,float(al)); res.append([V[idx[(x,0,1)]]-V[idx[(x,0,0)]] for x in (0,1)])
        for x in (0,1):
            if res[0][x]<R2-1e-6 and res[1][x]>R2+1e-6: hits.append((min(R2-res[0][x],res[1][x]-R2),x,(l1,l2,l3),(m1,m2,m3),R1,R2,al,res[0][x],res[1][x]))
        if res[0][1]>R2: break
hits.sort(reverse=True); print(len(hits),hits[:4])
_,x,l,mm,R1,R2,al,_,_=hits[0]
for r3 in (0,1,2,R2-1):
    par=([F(z) for z in l],[F(z) for z in mm],[F(1,2),F(0)],[1,1,1],[F(1),F(1),F(r3)],[F(R1),F(R2)])
    thr,D,g,ties,gap,N=T(par,F(al)); print("r3",r3,"T2(x1=%d,1)="%x,thr(1,(x,1)),"T3=",thr(2,(x,1)),"Delta",D((x,0,0)),float(D((x,0,0))),"ties",ties)
