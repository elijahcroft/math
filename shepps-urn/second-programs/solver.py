# Independent solver for the continuous problem (not using the proofs' functions except the terminal condition).
# Coordinates: r=-ln(1-t), z=X_t/sqrt(1-t).  Value = e^{-r/2} v(r,z).  v>=z, v_r + v''/2 - z v'/2 - v/2 = 0 where v>z.
# Forced stop at z<=-b e^{r/2}.  Explicit finite differences with projection.  Output: critical eps*(b)=alpha-(free boundary at r=0).
import sys, math, numpy as np, time
from math import erfc, sqrt, pi, exp
b=float(sys.argv[1]); dz=float(sys.argv[2]); rmax=float(sys.argv[3]) if len(sys.argv)>3 else 1.8
al=0.8399236756923727; kap=1-al*al
def hv(z): return np.sqrt(2*pi)*np.exp(z*z/2)*0.5*np.array([erfc(-x/sqrt(2)) for x in z])
zmin=-b*math.exp(rmax/2)-5*dz; zmax=al+0.3
n=int(round((zmax-zmin)/dz))+1; z=zmin+dz*np.arange(n)
v=np.where(z<al, kap*hv(z), z)      # unrestricted value as terminal condition at r=rmax
v=np.maximum(v,z)
dr=0.45*dz*dz; steps=int(math.ceil(rmax/dr)); dr=rmax/steps
t0=time.time()
c1=dr/(2*dz*dz); 
for k in range(steps):
    r=rmax-(k+1)*dr
    zf=-b*math.exp(r/2)
    i0=int(math.ceil((zf-zmin)/dz))   # first node above the floor
    lo=max(i0,1)
    w=v[lo-1:]                         # includes one node at/below the floor (value z there)
    w[0]=z[lo-1]
    zz=z[lo:-1]
    new=w[1:-1]+c1*(w[2:]-2*w[1:-1]+w[:-2]) - dr*zz*(w[2:]-w[:-2])/(4*dz) - dr*0.5*w[1:-1]
    np.maximum(new,zz,out=new)
    v[lo:-1]=new
    v[:lo]=z[:lo]
g=v-z
# free boundary at r=0: fit sqrt(g) linearly on nodes with g between (3dz)^2*al and (15 dz)^2*al
m=(z<al+0.1)&(z>0)&(g>al*(3*dz)**2)&(g<al*(25*dz)**2)
zz=z[m]; s=np.sqrt(g[m])
A=np.polyfit(zz,s,1); zfb=-A[1]/A[0]
last=z[(g>1e-13)&(z>0)].max()
print('b',b,'dz',dz,'rmax',rmax,'steps',steps,'time',round(time.time()-t0,1))
print('free boundary (fit)',zfb,'eps*',al-zfb,' last node with gain>1e-13:',last,'eps',al-last,' slope^2',A[0]**2,'(alpha=%.4f)'%al)
em=(2*b*b/al)*exp(-2*b*b-2*al*b)
print('Theorem L bound eps_- =',em,'  leading-order upper (b+w0)(4b+al)e^{..}/(2al)=',(b+kap*sqrt(pi/2))*(4*b+al)/(2*al)*exp(-2*b*b-2*al*b))
np.save('sol_b%s_dz%s.npy'%(b,dz),np.vstack([z,g]))
