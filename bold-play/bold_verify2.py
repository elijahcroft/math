# SECOND PROGRAM, written from the definition in the paper only (recursive tree, no shared code).
# fortune f<1; stake s in [0,f]; win -> (f+r s)/(1+al), lose -> (f-s)/(1+al); goal >=1. Bold stake min{f,(1+al-f)/r}.
from fractions import Fraction as Q
def V_bold(f,r,al,w,N):
    """(L,U): prob. bold play reaches 1 within N bets, and the same plus prob. of still being alive after N bets"""
    alive=[(Q(f),Q(1))]; L=Q(0)
    for _ in range(N):
        nxt=[]
        for g,p in alive:
            if g>=1: L+=p; continue
            if g==0: continue
            s=min(g,(1+al-g)/r)
            assert 0<s<=g
            nxt.append(((g+r*s)/(1+al),p*w)); nxt.append(((g-s)/(1+al),p*(1-w)))
        d={}
        for g,p in nxt: d[g]=d.get(g,0)+p
        alive=list(d.items())
    for g,p in alive:
        if g>=1: L+=p
    U=L+sum(p for g,p in alive if 0<g<1)
    return L,U
def check(r,al,w,f,s,N=60):
    r,al,w,f,s=map(Q,(r,al,w,f,s))
    assert 0<al<r<1 and Q(1,2)<w<=1/(1+r) and 0<f<1 and 0<s<min(f,(1+al-f)/r)
    x,y=(f+r*s)/(1+al),(f-s)/(1+al)
    Lx,Ux=V_bold(x,r,al,w,N); Ly,Uy=V_bold(y,r,al,w,N); Lf,Uf=V_bold(f,r,al,w,N)
    low=w*Lx+(1-w)*Ly
    return dict(after_win=str(x),after_loss=str(y),bold_upper=float(Uf),deviation_lower=float(low),gain_lower=float(low-Uf),proved=low>Uf)
if __name__=="__main__":
    print(check('3/4','3/100','4/7','160648936127/328261718750','240148687053/656523437500'))
    print(check('9/10','9/50','199/380','2099576853122/3675459453125','679544713413/1470183781250'))
    print(check('9/10','18/125','199/380','66743063879492/120903271484375','9712948552164/24180654296875'))
