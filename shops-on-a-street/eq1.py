"""Exact client equilibrium of Kohlberg's model, positions scaled so the market is [0,M].
Border equation at b_j:  a*(l_j - l_{j+1}) = (1-a)*g_j(b_j),  g_j(z)=|s_{j+1}-z|-|s_j-z|, l_j=b_j-b_{j-1}.
States per border: 'U' s_j<=b_j<=s_{j+1};  'L' b_j<=s_j;  'H' b_j>=s_{j+1}.  (s_j=s_{j+1}: g=0)
Works with Fraction or float."""
from fractions import Fraction as F

def tri(diag, off, rhs):
    # solve diag_j b_j - off_j (b_{j-1}+b_{j+1}) = rhs_j ; rhs entries are tuples (const, xcoef)
    m=len(diag); c=[0]*m; d0=[0]*m; d1=[0]*m
    for j in range(m):
        if j==0: den=diag[0]; r0,r1=rhs[0]
        else:
            den=diag[j]-off[j]*c[j-1]; r0=rhs[j][0]+off[j]*d0[j-1]; r1=rhs[j][1]+off[j]*d1[j-1]
        c[j]=off[j]/den; d0[j]=r0/den; d1[j]=r1/den
    for j in range(m-2,-1,-1):
        d0[j]+=c[j]*d0[j+1]; d1[j]+=c[j]*d1[j+1]
    return d0,d1

def solve_states(P,X,st,a,M):
    """P[j]=(const) positions, X[j] in {0,1}: position = P[j]+X[j]*x. returns (b0,b1): b=b0+b1*x"""
    n=len(P); diag=[];off=[];rhs=[]
    for j in range(n-1):
        p0,p1=P[j],X[j]; q0,q1=P[j+1],X[j+1]
        if st[j]=='U':
            D=2+0*a; r0=(1-a)*(p0+q0); r1=(1-a)*(p1+q1)
        else:
            D=2*a; sg=1 if st[j]=='L' else -1
            r0=sg*(1-a)*(q0-p0); r1=sg*(1-a)*(q1-p1)
        if j==n-2: r0=r0+a*M
        diag.append(D);off.append(a);rhs.append((r0,r1))
    return tri(diag,off,rhs)

def equilibrium(s,a,M,st=None,maxit=2000,eps=0):
    """s sorted list; returns borders b_1..b_{n-1} and states"""
    n=len(s); X=[0]*n
    if st is None: st=['U' if s[j]<s[j+1] else 'L' for j in range(n-1)]
    for it in range(maxit):
        b,_=solve_states(s,X,st,a,M)
        new=[]
        for j in range(n-1):
            if s[j]==s[j+1]: new.append('L')
            elif st[j]=='U' and b[j]<s[j]-eps: new.append('L')
            elif st[j]=='U' and b[j]>s[j+1]+eps: new.append('H')
            elif st[j]!='U' and ((st[j]=='L' and b[j]<=s[j]+eps) or (st[j]=='H' and b[j]>=s[j+1]-eps)): new.append(st[j])
            else: new.append('U')
        if new==st: return b,st
        if it>25:
            j=next(j for j in range(n-1) if new[j]!=st[j]); st=st[:j]+[new[j]]+st[j+1:]
        else: st=new
    raise RuntimeError('no convergence')

def check(s,a,M,b):
    bb=[0*a]+list(b)+[M]
    r=0*a
    for j in range(len(s)-1):
        z=b[j]; lhs=a*((bb[j+1]-bb[j])-(bb[j+2]-bb[j+1])); rh=(1-a)*(abs(s[j+1]-z)-abs(s[j]-z))
        r=max(r,abs(lhs-rh))
    return r

def loads(b,M):
    bb=[0]+list(b)+[M]; return [bb[i+1]-bb[i] for i in range(len(bb)-1)]

def gap_max(others,k,a,M,eps=0,trace=False):
    """mover inserted at 0-based rank k (others[k-1] <= x <= others[k]); exact maximum of its load over that gap.
    returns (best load, x, info)"""
    n=len(others)+1
    lo=others[k-1] if k>0 else 0*a; hi=others[k] if k<n-1 else M
    if hi<=lo: return None
    P=others[:k]+[0*a]+others[k:]; X=[0]*n; X[k]=1
    # start at the middle and walk both ways
    best=None; pts=[]
    mid=(lo+hi)/2
    s=others[:k]+[mid]+others[k:]
    b,st0=equilibrium(s,a,M,eps=eps)
    for direction in (1,-1):
        x=mid; st=list(st0); guard=0
        while True:
            guard+=1
            if guard>400: raise RuntimeError('trace')
            b0,b1=solve_states(P,X,st,a,M)
            # validity interval of this regime in the direction
            end=hi if direction==1 else lo; ev=None
            for j in range(n-1):
                p0,p1=P[j],X[j]; q0,q1=P[j+1],X[j+1]
                if p0==q0 and p1==q1: continue
                cons=[]
                if st[j]=='U': cons=[(b0[j]-p0,b1[j]-p1,'L'),(q0-b0[j],q1-b1[j],'H')]
                elif st[j]=='L': cons=[(p0-b0[j],p1-b1[j],'U')]
                else: cons=[(b0[j]-q0,b1[j]-q1,'U')]
                for c0,c1,to in cons:   # need c0+c1*x>=0
                    if c1*direction<0:
                        xe=-c0/c1
                        if (xe-end)*direction<0: end=xe; ev=[(j,to)]
                        elif xe==end and ev is not None: ev.append((j,to))
            u=lambda x:(b0[k]+b1[k]*x if k<n-1 else M)-(b0[k-1]+b1[k-1]*x if k>0 else 0*a)
            if (end-x)*direction<0: end=x
            for xx in (x,end):
                uu=u(xx); pts.append((xx,uu))
                if best is None or uu>best[0]: best=(uu,xx,''.join(st))
            x=end
            if ev is None: break
            for j,to in ev: st[j]=to
    if trace: return best,sorted(set(pts))
    return best
