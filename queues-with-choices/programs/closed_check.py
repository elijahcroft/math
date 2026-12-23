# independent numerical check of Conjectures 8 and 16 (Benelli, Hassin): one chain, customer i draws the low rate with prob p_i at each service entry
import numpy as np, random
def U(p1,p2,ml,al,mh,ah):
    # states: per customer (phase,type), phase a/s/w ; w has no type
    mu={'l':ml,'h':mh}; la={'l':al,'h':ah}; pr=[{'l':p1,'h':1-p1},{'l':p2,'h':1-p2}]
    st=[]
    for x in 'lh':
        for y in 'lh': st+=[(('a',x),('a',y)),(('s',x),('a',y)),(('a',x),('s',y))]
        st+=[(('s',x),('w','-')),(('w','-'),('s',x))]
    ix={s:i for i,s in enumerate(st)}; n=len(st); A=np.zeros((n,n))
    def t(s,z,r): A[ix[z],ix[s]]+=r; A[ix[s],ix[s]]-=r
    for s in st:
        for i in (0,1):
            me,ot=s[i],s[1-i]; mk=lambda a,b:(a,b) if i==0 else (b,a)
            if me[0]=='a':
                if ot[0]=='a':
                    for z in 'lh': t(s,mk(('s',z),ot),la[me[1]]*pr[i][z])
                else: t(s,mk(('w','-'),ot),la[me[1]])
            if me[0]=='s':
                if ot[0]=='a': t(s,mk(('a',me[1]),ot),mu[me[1]])
                else:
                    for z in 'lh': t(s,mk(('a',me[1]),('s',z)),mu[me[1]]*pr[1-i][z])
    A[-1]=1; b=np.zeros(n); b[-1]=1; x,*_=np.linalg.lstsq(A,b,rcond=None)
    return sum(x[ix[s]] for s in st if s[0][0]=='a')
for r in ((1,1,1.2,1.1),(1,1,5,4),(1,1,4,3)): print(r,[round(U(a,b,*r),4) for a,b in ((1,1),(0,0),(1,0),(0,1))])
random.seed(8); bad=[0,0]; ties=0
for _ in range(6000):
    ml=1; mh=1+10**random.uniform(-2,2); al=10**random.uniform(-2,2); ah=al*mh*10**random.uniform(-.7,.7)
    P=(ml,al,mh,ah); u11,u00,u10,u01=U(1,1,*P),U(0,0,*P),U(1,0,*P),U(0,1,*P)
    if u01>u11+1e-12 and u10>u00+1e-12: bad[0]+=1
    p=random.random()
    if U(p,p,*P)>max(u11,u00)+1e-12: bad[1]+=1
print("violations (Conj 16, Conj 8):",bad)
