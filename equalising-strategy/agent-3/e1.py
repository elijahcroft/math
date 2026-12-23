from ser import *
import sys
K=int(sys.argv[1]); B=K*K//2+ 6*K+80
Y,e,g,c,T=setup(K,B)
u=[e[k]-1 for k in range(K+1)]
V=[u[k]*T[k] for k in range(K+1)]
X=[u[k]**2*T[k] for k in range(K+1)]
I=one(K)
P=add(I,V)              # 1+V
P2=mul(P,P); T1=add(T,V)
VP2=mul(V,P2); X2=mul(X,X); T1X2=mul(T1,X2)
# check theta T = T(1+V)
assert th(T)==mul(T,P)
H1=add(sc(2,VP2),sc(-1,T1X2))      # 2*W/T0
minratio(H1,B,'2W/T0')
W2=mul(T,H1); minratio(W2,B,'2W')
minratio(add(sc(4,VP2),sc(-3,T1X2)),B,'2/3 const, /T0')
minratio(mul(T,add(sc(4,VP2),sc(-3,T1X2))),B,'2/3 const')
minratio(mul(add(I,T),H1),B,'..')
# theta V theta T - X Tdot
Td=th(mul(T,T1))  # = 2 dT/dtau
W2b=add(sc(2,mul(th(V),th(T))),sc(-1,mul(X,Td)))
print('identity W = thV thT - X Tdot:',W2b==W2)
