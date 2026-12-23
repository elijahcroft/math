from core import *
import sys
n=int(sys.argv[1]); g=F(sys.argv[2])
x=cand(n,g); L0=solve(x,g)
print('x',[round(float(v),5) for v in x]); print('L',[round(float(v),5) for v in L0])
def regs(ys,L):
    b=F(0); s=''
    for i in range(len(ys)-1):
        b+=L[i]
        if ys[i]==ys[i+1]: s+='='
        elif b<ys[i]: s+='-'
        elif b==ys[i]: s+='<'
        elif b>ys[i+1]: s+='+'
        elif b==ys[i+1]: s+='>'
        else: s+='0'
    return s
for k in range(n//2):
    rest=x[:k]+x[k+1:]
    v,y,bps=best_reply(rest,g)
    print('firm',k+1,'best',float(v-L0[k]),'at',float(y))
    for a,c in zip(bps,bps[1:]):
        mid=(a+c)/2; ys=sorted(rest+[mid]); L=solve(ys,g); j=ys.index(mid)
        va=share_at(rest,a,g)-L0[k]; vc=share_at(rest,c,g)-L0[k]
        s=regs(ys,L); s=s[:j]+'['+s[j:]
        print('   [%.5f,%.5f] rank %d gain*g %.5f -> %.5f  %s'%(a,c,j+1,va*g,vc*g,s))
