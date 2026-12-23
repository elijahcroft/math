# Uniformed patroller on the path L4: exact value of an explicit chain that is lazy at the leaves, bounded delay D.
from fractions import Fraction as Fr
def chain(dl,ep): return [[dl,1-dl,0,0],[1-dl-ep,dl,ep,0],[0,ep,dl,1-dl-ep],[0,0,1-dl,dl]]
def value(P,m,D):
    n=len(P); best=None
    for i in range(n):
        v=[Fr(P[i][j]) if j!=i else Fr(0) for j in range(n)]; S=[sum(v)]      # S[t-1] = P(away from i at times 1..t)
        for _ in range(D+m-1):
            v=[sum(v[k]*P[k][j] for k in range(n)) if j!=i else Fr(0) for j in range(n)]; S.append(sum(v))
        for d in range(1,D+1):
            c=1-S[d+m-2]/S[d-1]
            if best is None or c<best[0]: best=(c,i+1,d)
    return best
if __name__=="__main__":
    for D in (2,3,5,15,30):
        dl=Fr(1,100); ep=dl**(D+1); P=chain(dl,ep); assert all(sum(r)==1 for r in P)
        for m in (2,3,6):
            c,i,d=value(P,m,D); bound=(1-dl-ep)*(1-(D-1)*ep/dl**(D-1)) ; b2=(1-dl)*(1-ep/((1-dl-ep)*dl**(D-1)))
            print("D",D,"m",m,"value",float(c),"worst attack node",i,"delay",d,"> 1/2:",c>Fr(1,2)," >= hand bound:",c>=min(bound,b2))
