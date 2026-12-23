# CERTIFICATE, program A (python, exact rationals + rational enclosures of ln).
# A path from y* to 0 with constant fluxes on each segment: y is piecewise linear, its cost is a finite sum of logs of rationals.
# Input: rounded data (h_j, nodes y_{i,v}(j), infection fluxes a_i(j)); progression/recovery fluxes follow by conservation.
import json,sys
from fractions import Fraction as Fr
def rnd(x,sig):            # round to sig significant decimal digits, exact rational
    return Fr('%.*e'%(sig-1,x))
P=10**40
def down(q): return Fr((q.numerator*P)//q.denominator,P)
def up(q): return -down(-q)
def ln_pos(q,_c={}):       # enclosure (lo,hi) of ln q for rational q>0
    if q in _c: return _c[q]
    k=0; r=q
    while r>Fr(4,3): r/=2;k+=1
    while r<Fr(2,3): r*=2;k-=1
    def atl(r):            # ln r = 2 atanh((r-1)/(r+1)), |z|<=1/5, series with explicit remainder
        z=(r-1)/(r+1); neg=z<0; z=abs(z); lo=hi=Fr(0); 
        zl,zh=down(z),up(z); pl,ph=zl,zh
        for n in range(0,60):
            lo+=down(pl/(2*n+1)); hi+=up(ph/(2*n+1)); pl=down(pl*zl*zl); ph=up(ph*zh*zh)
        hi+=up(ph/(121*(1-zh*zh)))+Fr(1,P)
        lo,hi=2*lo,2*hi
        return (-hi,-lo) if neg else (lo,hi)
    a=atl(r)
    if k:
        l3=_c.get('l2') or tuple(x+y for x,y in zip(atl(Fr(4,3)),atl(Fr(3,2)))) ; 
        # ln2 = ln(4/3)+ln(3/2); 3/2 has z=1/5
        _c['l2']=l3
        t=(k*l3[0],k*l3[1]) if k>0 else (k*l3[1],k*l3[0]); a=(a[0]+t[0],a[1]+t[1])
    _c[q]=a; return a
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def sc(c,a): return (c*a[0],c*a[1]) if c>=0 else (c*a[1],c*a[0])
def xlnx(q): return (Fr(0),Fr(0)) if q==0 else sc(q,ln_pos(q))
def meanln(p,q):           # mean of ln over the straight segment from p to q  (p>0,q>=0)
    if p==q: return ln_pos(p)
    a=add(xlnx(q),sc(-1,xlnx(p))); a=sc(1/(q-p),a); return (a[0]-1,a[1]-1)
def certify(beta,f,lam,m,h,Y,a0,verbose=True):
    k=len(f);J=len(h); assert sum(f)==1 and sum(x*y for x,y in zip(f,lam))==1
    for i in range(k):
        for v in range(m): assert Y[0][i][v]==f[i]*(1-1/beta)/m and Y[J][i][v]==0
    tot=(Fr(0),Fr(0))
    for j in range(J):
        A,B=Y[j],Y[j+1]; H=h[j]; assert H>0
        F0=beta*sum(l*sum(y) for l,y in zip(lam,A)); F1=beta*sum(l*sum(y) for l,y in zip(lam,B))
        seg=(Fr(0),Fr(0))
        for i in range(k):
            s0,s1=f[i]-sum(A[i]),f[i]-sum(B[i]); assert s0>0 and s1>0 and all(y>0 for y in A[i])
            a=a0[j][i]; assert a>0
            IW=(2*F0*s0+F0*s1+F1*s0+2*F1*s1)/6
            t=add(ln_pos(a),sc(-1,add(meanln(F0,F1),meanln(s0,s1)))); t=sc(a,t); seg=add(seg,(t[0]-a+IW,t[1]-a+IW))
            for v in range(m):
                a=a-(B[i][v]-A[i][v])/H; assert a>0,(j,i,v,float(a))
                y0,y1=A[i][v],B[i][v]
                t=add(ln_pos(a/m),sc(-1,meanln(y0,y1))); t=sc(a,t); W=m*(y0+y1)/2; seg=add(seg,(t[0]-a+W,t[1]-a+W))
        tot=add(tot,sc(H,seg))
        if j<J: tot=(down(tot[0]),up(tot[1]))
    return tot
def lowerA(beta,f,lam,D):  # A = max_D psi(D) >= psi(D)
    t=(Fr(0),Fr(0))
    for fi,l in zip(f,lam): t=add(t,sc(fi,ln_pos(1+l*D)))
    return t[0]-D/beta
if __name__=='__main__':
    fn=sys.argv[1]; sig=int(sys.argv[2]); d=json.load(open(fn))
    beta=Fr(str(d['b'])).limit_denominator(1000); f=[Fr(1,2)]*2; lam=[Fr(1,5),Fr(9,5)]; m=d['m']; J=len(d['h'])
    h=[rnd(x,sig) for x in d['h']]
    Y=[[[rnd(v,sig) for v in g] for g in y] for y in d['Y']]; Y[0]=[[f[i]*(1-1/beta)/m]*m for i in range(2)]; Y[J]=[[Fr(0)]*m]*2
    a0=[[rnd(x,sig) for x in r] for r in d['a0']]
    S=certify(beta,f,lam,m,h,Y,a0)
    lo,hi=Fr(0),10*beta
    for _ in range(60):
        D=(lo+hi)/2
        if beta*sum(fi*l/(1+l*D) for fi,l in zip(f,lam))>1: lo=D
        else: hi=D
    D=Fr(round(D*10**8),10**8); AL=lowerA(beta,f,lam,D)
    print(fn,'beta',beta,'J',J,'digits',sig); print(' cost in [%.15f, %.15f] width %.1e'%(float(S[0]),float(S[1]),float(S[1]-S[0])))
    print(' A >= psi(%s) >= %.15f'%(D,float(AL))); print(' CERTIFIED cost < A :',S[1]<AL,' margin %.6f'%float(AL-S[1]))
    out=dict(beta=str(beta),f=[str(x) for x in f],lam=[str(x) for x in lam],m=m,D=str(D),h=[str(x) for x in h],Y=[[[str(v) for v in g] for g in y] for y in Y],a0=[[str(x) for x in r] for r in a0])
    json.dump(out,open(fn.replace('path','cert').replace('.json','_s%d.json'%sig),'w'))
