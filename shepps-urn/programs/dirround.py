# second program, directed rounding in fixed point (2^-200): rigorous sign of V(p+d,p), V(p+d+1,p), G(p+d,p,k-1), G(p+d,p,k)
import sys,math
SC=1<<200
def tab(p,d,b,floorval,up):
    top=d+2; w=b+top+2; prev=[0]*w
    for q in range(p+1):
        cur=[0]*w; s0=max(-b,-q)
        pr=(q*SC if s0==-q and s0!=-b else floorval) if q else 0
        cur[s0+b]=pr
        for S in range(s0+1,top+1):
            M=q+S;N=M+q; num=-S*SC+q*prev[S+1+b]+M*pr
            if num<=0: break
            pr=-((-num)//N) if up else num//N
            cur[S+b]=pr
            if pr==0: break
        prev=cur
    return prev
p,d,k=map(int,sys.argv[1:4]); B=int(5*math.sqrt(2*p))
lo=tab(p,d,B,0,False); up=tab(p,d,B,(B+1+math.isqrt(p)+1)*SC,True)
print('p',p,'V(p+d,p) in [%.10e, %.10e]'%(lo[d+B]/SC,up[d+B]/SC),' V(p+d+1,p) upper bound',up[d+1+B]/SC,flush=True)
g0=tab(p,d,k-1-d,0,True)[d+k-1-d]; g1=tab(p,d,k-d,0,False)[d+k-d]
print('  G(k-1) upper bound',g0/SC,' G(k) lower bound %.6e'%(g1/SC),' k/sqrt(2p)=%.4f'%(k/math.sqrt(2*p)))
