from fractions import Fraction as F
def fr(s): return [F(x) for x in s.split()]
def g(X,x): return sum(w*max(a-x,F(0)) for a,w in X)
def pmul(a,b):
    r=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def pint(p,l,r): return sum(c*(r**(i+1)-l**(i+1))/(i+1) for i,c in enumerate(p))
def integ(X,k,extra=[F(1)],top=None):            # integral of g^k * extra(x) dx from 0 to top
    pts=sorted({F(0)}|{a for a,_ in X}|({top} if top is not None else set())); t=F(0)
    for l,r in zip(pts,pts[1:]):
        if top is not None and r>top: break
        up=[(a,w) for a,w in X if a>=r]; lin=[sum(a*w for a,w in up),-sum(w for _,w in up)]
        q=extra
        for _ in range(k): q=pmul(q,lin)
        t+=pint(q,l,r)
    return t
J=lambda X,k: integ(X,k)
mom=lambda X,j: sum(w*a**j for a,w in X)
def pair(z):                                       # nodes -> the two halves with equal moments
    W=[]
    for i,a in enumerate(z):
        q=F(1)
        for j,b in enumerate(z):
            if i!=j: q*=a-b
        W.append(1/q)
    P=[(a,w) for a,w in zip(z,W) if w>0]; N=[(a,-w) for a,w in zip(z,W) if w<0]; s=sum(w for _,w in P)
    P=[(a,w/s) for a,w in P]; N=[(a,w/s) for a,w in N]; n=len(z)-2
    assert all(mom(P,j)==mom(N,j) for j in range(n+1)); return P,N
def split(z):                                      # principal one: contains the smallest node
    P,N=pair(z); return (P,N) if P[0][0]==z[0] else (N,P)
if __name__=='__main__':
    D=list(zip(fr('0 3 5'),fr('1/20 1/2 9/20'))); G=list(zip(fr('1 4 6'),fr('3/20 3/4 1/10')))
    print('J3(G)',J(G,3),'J2',J(G,2),J(D,2)); L=F(1,3000); m1,m2=mom(D,1),mom(D,2)
    lo=J(G,2)-2*L/3*J(G,3); up=J(D,2)/(1-L*m1-L*L*m2/2); print('rate 1/3000: longer wait proved:',lo>up,float(lo),float(up))
    for z in ('0 1 3 4 5 6','0 1 4 6 7 10','0 1 5 7 8 12'):
        A,B=split(fr(z)); print('n=4 nodes',z,'gap %.3f%%'%float(100*(J(B,2)/J(A,2)-1)))
    # n odd: the half with the smallest node is NOT D_* ; D_* (claimed minimum) is the other half
    for k,z in ((2,'0 1 3 4 5 7 8'),(3,'0 1 5 9 10 14 16'),(4,'0 4 229 341 364 651 652')):
        A,B=split(fr(z)); print('n=5 k=%d: claimed minimum %s, other %s, claim broken: %s, gap %.4f%%'%(k,J(B,k)>J(A,k),'',J(A,k)<J(B,k),float(100*(1-J(A,k)/J(B,k)))))
    # n>=6, every k: exact sign of p-phi just right of 0 for atoms 0,2e,3e,1 (even n=6)
    def phi(X,k,y): return k*(y*integ(X,k-1,[F(1)],y)-integ(X,k-1,[F(0),F(1)],y))
    def dphi(X,k,y): return k*integ(X,k-1,[F(1)],y)
    def test(k,e,y):
        X=[(F(0),F(1,4)),(2*e,F(1,4)),(3*e,F(1,4)),(F(1),F(1,4))]
        nodes=[F(0)]; val=[phi(X,k,F(0))]
        rows=[]; rhs=[]
        for a,_ in X:
            rows.append([a**i for i in range(7)]); rhs.append(phi(X,k,a))
            if a>0: rows.append([i*a**(i-1) if i else F(0) for i in range(7)]); rhs.append(dphi(X,k,a))
        M=[r+[c] for r,c in zip(rows,rhs)]
        for c in range(7):
            q=next(i for i in range(c,7) if M[i][c]!=0); M[c],M[q]=M[q],M[c]; M[c]=[v/M[c][c] for v in M[c]]
            for i in range(7):
                if i!=c: M[i]=[s-M[i][c]*t for s,t in zip(M[i],M[c])]
        return sum(M[i][7]*y**i for i in range(7))<phi(X,k,y)
    for k in range(2,13): print('n=6 k=%d fails near D*:'%k,[ (str(e),test(k,e,e*F(1,4))) for e in (F(1,10),F(1,100),F(1,1000))])
    P=[(list(zip(fr('3 5 24'),fr('200/399 180/361 1/7581'))),list(zip(fr('0 4 9'),fr('5/171 18/19 4/171')))),(list(zip(fr('3 5 9'),fr('3/8 9/16 1/16'))),list(zip(fr('0 4 8'),fr('1/64 27/32 9/64'))))]
    for a,b in P: print('busy-load pair, equal moments 0..4:',all(mom(a,j)==mom(b,j) for j in range(5)),[str(mom(a,j)) for j in range(1,5)])
