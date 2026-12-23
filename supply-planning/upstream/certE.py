"""Certified integration of the optimality equation (continuous time, finite horizon, V_0=0), integers only.
V' = F(V),  F(V)(x)= c(|x|) + lam*min(ce, V(x+e1)-V(x)) [ce at |x|=M] + x1 (V(x-e1+e2)-V(x)) + x2 (V(x-e2)-V(x)).
The flow of F is non-expansive in the maximum norm (it is the value of a control problem), so for any curve U with U(0)=V(0),
   max|U(t)-V(t)| <= integral of max|U'-F(U)| (the defect) + sizes of the jumps of U.
On each step the accept/reject choice pi is frozen, U is the Taylor polynomial of order P of the linear equation, coefficients rounded to 2^-SH.
Defect <= |A T_P| (s/h)^P + rounding + lam*(violation of the frozen choice), all bounded from above in integers below.
Values are multiplied by 5 so that ce is an integer."""
import sys,time
SH=90; ONE=1<<SH
def cert(lam,slopes,ce5,M,tnum,tden_log,P=14,tolabs=2e-9,show=((0,1),)):
    st=[(a,L-a) for L in range(M+1) for a in range(L+1)]; id={s:i for i,s in enumerate(st)}; n=len(st)
    c=[0]
    for k in range(M): c.append(c[-1]+slopes[min(k,len(slopes)-1)])
    up=[id.get((a+1,b),-1) for a,b in st]; s1=[id[(a-1,b+1)] if a else 0 for a,b in st]; s2=[id[(a,b-1)] if b else 0 for a,b in st]
    X=[a for a,b in st];Y=[b for a,b in st]; cost=[5*c[a+b]*ONE for a,b in st]; CE=ce5*ONE
    V=[0]*n; T=tnum<<(60-tden_log); t=0; j=8; err=0; steps=0; tol=int(tolabs*ONE)
    while t<T:
        acc=[u>=0 and V[u]-V[i]<CE for i,u in enumerate(up)]
        while True:
            while (1<<(60-j))>T-t: j+=1
            terms=[V];rnd=0
            for k in range(P):
                Q=terms[-1];d=(k+1)<<j;N=[0]*n
                for i in range(n):
                    q=Q[i];r=X[i]*(Q[s1[i]]-q)+Y[i]*(Q[s2[i]]-q)
                    if acc[i]: r+=lam*(Q[up[i]]-q)
                    if k==0: r+=cost[i]+(0 if acc[i] else lam*CE)
                    N[i]=r//d
                terms.append(N);rnd+=k+1
            Q=terms[-1];m=0
            for i in range(n):
                q=Q[i];r=X[i]*(Q[s1[i]]-q)+Y[i]*(Q[s2[i]]-q)
                if acc[i]: r+=lam*(Q[up[i]]-q)
                m=max(m,abs(r))
            e=(m>>j)//(P+1)+1+rnd                       # integral of the Taylor tail and of the rounding
            mis=0
            for i,u in enumerate(up):
                if u<0: continue
                g0=V[u]-V[i]-CE; g1=terms[1][u]-terms[1][i]; rest=sum(abs(terms[k][u]-terms[k][i]) for k in range(2,P+1)) if abs(g0)<=abs(g1)+(8*ONE) else sum(abs(terms[k][u]-terms[k][i]) for k in range(2,P+1))
                w=(max(g0,g0+g1)+rest) if acc[i] else (max(-g0,-g0-g1)+rest)
                if w>mis: mis=w
            e+=((lam*mis)>>j)+1
            if e<=tol or j>=58: break
            j+=1
        V=[sum(terms[k][i] for k in range(P+1)) for i in range(n)]
        t+=1<<(60-j); err+=e; steps+=1
        if t>=T: break
        # largest admissible step aligned with t
        if j>6 and t%(1<<(60-j+1))==0: j-=1
    f=lambda z:z/ONE/5
    print('lam',lam,'slopes',slopes,'ce',ce5/5,'M',M,'t',tnum/2**tden_log,'steps',steps,'error bound on V: %.3e'%f(err))
    for a,b in show:
        D=V[id[a+1,b+1]]-V[id[a,b+1]]-V[id[a+1,b]]+V[id[a,b]]
        print('  D12V',(a,b),'= %.9e'%f(D),' certain sign:',abs(D)>4*err,'  D1V=%.9f D1V(x+e2)=%.9f'%(f(V[id[a+1,b]]-V[id[a,b]]),f(V[id[a+1,b+1]]-V[id[a,b+1]])),' D22V=%.6e'%f(V[id[a,b+2]]-2*V[id[a,b+1]]+V[id[a,b]]))
    return V,err,id
if __name__=='__main__':
    t0=time.time();cert(150,[3,4,4,1000],46,8,65,5);print(time.time()-t0)
