import random, math
def co(M,a,b):
    w=M*a+2*M*b+2*M+a*a+2*a*b+2*a+b*b+b
    z=M*M*a*b+M*M*a+M*M*b+M*M+M*a*a*b+M*a*a+M*a*b*b+2*M*a*b+M*a+M*b*b+M*b+a*a*b+a*b*b+a*b
    N0=M*b*b*(M+a)*(1+a)*(1+a+b); D0=M*b*b*(M+a)*(1+a+b)*(2*a*a+2*a+1)
    N2=M*a*a*(b+1)*(M+a+b); D2=a*a*(b+1)*(M+a+b)*(M*M+2*M*b+2*b*b)/(M+b)
    # D0: divide -M b^2(M+a)(M+b)(a+b+1)(2a^2+2a+1) by (M+b)(a+1)
    N0=M*b*b*(M+a)*(1+a+b); D0=M*b*b*(M+a)*(1+a+b)*(2*a*a+2*a+1)/(1+a)
    return (N0,M*a*b*w,N2),(D0,2*a*b*z,D2)
random.seed(3); bad=0; bad2=0; mx=-9; arg=None
for it in range(300000):
    M=1+10**random.uniform(-4,4); a=10**random.uniform(-4,4); b=a*M*10**random.uniform(-1,1)*(1 if random.random()<.5 else 1) if random.random()<.7 else 10**random.uniform(-4,4)
    N,D=co(M,a,b); u=max(N[0]/D[0],N[2]/D[2]); g=N[1]/D[1]-u
    if g/u>mx: mx=g/u; arg=(M,a,b)
    if g>1e-12*u:
        bad+=1
        # interior max?
        A,B,C=N[0]-u*D[0],N[1]-u*D[1],N[2]-u*D[2]
        if B>0 and B*B>4*A*C*(1+1e-9): bad2+=1; print("INTERIOR",M,a,b,B*B/(4*A*C) if A*C else None)
        if bad2>5: break
print(bad,bad2,mx,arg)
