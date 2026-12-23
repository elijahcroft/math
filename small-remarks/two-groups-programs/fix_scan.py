# float scan: sign(x_s-x_n) vs sign(s(1-p)-n(1-q)), Moran comparison, local order f(i+1,j)>=f(i,j+1)
import numpy as np, random, sys
def fix(s,n,p,q,r):
    id=lambda i,j:i*(n+1)+j
    K=(s+1)*(n+1); A=np.zeros((K,K)); b=np.zeros(K)
    ps=p/(s-1) if s>1 else 0.; qn=q/(n-1) if n>1 else 0.
    for i in range(s+1):
        for j in range(n+1):
            k=id(i,j)
            if (i,j)==(0,0): A[k,k]=1; continue
            if (i,j)==(s,n): A[k,k]=1; b[k]=1; continue
            ui=r*(s-i)*(ps*i+(1-q)*j/s); di=i*(ps*(s-i)+(1-q)*(n-j)/s)
            uj=r*(n-j)*(qn*j+(1-p)*i/n); dj=j*(qn*(n-j)+(1-p)*(s-i)/n)
            T=ui+di+uj+dj; A[k,k]=1
            for v,(a,c) in ((ui,(i+1,j)),(di,(i-1,j)),(uj,(i,j+1)),(dj,(i,j-1))):
                if v>0: A[k,id(a,c)]-=v/T
    return np.linalg.solve(A,b).reshape(s+1,n+1)
def main():
    random.seed(1); bad=[0,0,0]; tot=0
    ex=[None]*3
    for _ in range(6000):
        s=random.randint(1,9); n=random.randint(1,9)
        p=0. if s==1 else random.choice([0,random.random(),1-random.random()**4,random.random()**4]); q=0. if n==1 else random.choice([0,random.random(),1-random.random()**4,random.random()**4])
        if p>.9999 or q>.9999: continue
        r=random.choice([random.uniform(.3,1),random.uniform(1,3),10**random.uniform(-1.0,1.5)])
        c=s*(1-p)-n*(1-q)
        if abs(c)<1e-3: continue
        if c<0: s,n,p,q=n,s,q,p
        f=fix(s,n,p,q,r); tot+=1
        N=s+n; M=(1-1/r)/(1-r**-N) if abs(r-1)>1e-9 else 1/N
        sc=max(f[1,0],f[0,1])
        if f[1,0]-f[0,1]<-1e-9*sc: bad[0]+=1; ex[0]=ex[0] or (s,n,p,q,r,f[1,0],f[0,1])
        if not(f[1,0]>=M*(1-1e-9) and f[0,1]<=M*(1+1e-9)): bad[1]+=1; ex[1]=ex[1] or (s,n,p,q,r,f[1,0],M,f[0,1])
        d=f[1:,:-1]-f[:-1,1:]
        if d.min()<-1e-9*f.max() or (d< -1e-7*np.maximum(f[1:,:-1],f[:-1,1:])).any(): bad[2]+=1; ex[2]=ex[2] or (s,n,p,q,r,d.min())
    print(tot,bad); print(*ex,sep='\n')
if __name__=="__main__": main()
