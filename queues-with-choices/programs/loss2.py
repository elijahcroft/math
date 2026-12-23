from loss1 import *
for k in (3,4):
  for rho in (F(1,1000),F(1,100),F(1,50),F(1,25)):
    e=f(k+1,rho); Zb=(e-k)*(1-erl(k,rho))
    for x in (F(1,100),F(2,100),F(4,100),F(8,100)):
        t=(1-x/k)/k; d=[1-(k-1)*t]+[t]*(k-1); b=beta(d,rho); Z=(e-1/t)*(1-b)
        print(k,rho,"x",x,"t",t,"Z-Zbar",float(Z-Zb))
