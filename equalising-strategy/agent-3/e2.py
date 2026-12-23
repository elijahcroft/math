from ser import *
import sys
K=int(sys.argv[1]); B=K*K//2+ 6*K+80
Y,e,g,c,T=setup(K,B)
u=[e[k]-1 for k in range(K+1)]
V=[u[k]*T[k] for k in range(K+1)]; X=[u[k]**2*T[k] for k in range(K+1)]
I=one(K); P=add(I,V); VP2=mul(V,mul(P,P)); T1X2=mul(add(T,V),mul(X,X))
for k in range(4,K+1,4):
    a=unpack(VP2[k],B); b=unpack(T1X2[k],B); b+= [0]*(len(a)-len(b)); a+=[0]*(len(b)-len(a))
    r=[(y/(2*x) if x else 0, j) for j,(x,y) in enumerate(zip(a,b))]
    m=max(r); print(k, 'max ratio %.4f at power %d (surplus %d)'%(m[0],m[1],m[1]-k+1), 'last',['%.3f'%q[0] for q in r[-3:]],flush=True)
