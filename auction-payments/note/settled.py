from fractions import Fraction as Q
# number of winners w=n+1 for which the ball argument leaves only one set size
ok=[]
for n in range(4,80):
    Rk={k:Q(n*k,n+k*k) for k in range(1,n+1)}; k=max(Rk,key=Rk.get); R=Rk[k]; c=1/(2*R); r2=n*c*c-1
    if all((1-s*c)**2>s*r2 for s in range(1,n+1) if s!=k) and 4*R*R>n-1: ok.append(n+1)
print("settled w:",ok)
# best minimum-revenue family value against the bound
for w in range(9,31):
    b=max((Q(a*k*e,e*(a+k*k)+(a-k)**2),a,k,e) for a in range(4,w-1) for e in [w-1-a] if e>=1 for k in range(2,a-1))
    print(w,str(b[0]),round(float(b[0]),4),"a,k,e",b[1:],"bound",round((w**.5+1)/4,4))
