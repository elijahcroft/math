from ev import E_fft
from math import comb, ceil
for (k,d,r,e,q,pred) in [(10,1000,0,0,.3,comb(10,3)*.3**3*.7**7),(10,1110,3,300,.37,comb(10,4)*.37**4*.63**6*.63**3)]:
    for m in (100,400,1600,3200):
        dd,ee=d*m//100,e*m//100       # keep the light share fixed, let m grow
        cl=[(k,dd)]+([(r,ee)] if r else [])+[(m,1)]; W=k*dd+r*ee+m; Q=ceil(q*W-1e-9)
        E,s,dev=E_fft(cl,Q); print(k,r,q,"m=",m,"P(light pivot)=",round(m*s[-1],5),"limit claimed >=",round(pred,5),flush=True)
