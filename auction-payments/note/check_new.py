"""Exact checks for the second round. Program 2's solver (verify2.auction) is never told an answer.
 Program 1 (verify1.check) works from bundles and tests a claimed price vector through KKT."""
import itertools, random, time
from fractions import Fraction as Q
import verify1 as V1
from verify2 import auction, mask, project, solve_lin
fs=frozenset
def slope(f,hi,lo):
    a,b=f(Q(hi)),f(Q(lo)); return (a-b)/(Q(hi)-Q(lo)),b,a
# ---- (a) 6 winners, 4 losers
La=[((0,1,2,3),30),((0,4,5),13),((0,4),10),((0,5),10)]
fa=lambda b0,mode='core':auction([b0]+[Q(10)]*5,[(mask(*S),Q(b)) for S,b in La],mode)[0][0]
print("a) 6 winners 4 losers  b0 9,9.5,10:",*map(str,(fa(Q(9)),fa(Q(19,2)),fa(Q(10)))),"slope",slope(fa,10,9)[0])
# ---- (b) 11 winners, 3 losers
Lb=[((0,1,2,3),21),((0,4,5,6),21),(tuple(range(11)),52)]
fb=lambda b0:auction([b0]+[Q(7)]*6+[Q(5)]*4,[(mask(*S),Q(b)) for S,b in Lb])[0][0]
print("b) 11 winners 3 losers b0 6,6.5,7:",*map(str,(fb(Q(6)),fb(Q(13,2)),fb(Q(7)))),"slope",slope(fb,7,6)[0])
# ---- (c) minimum revenue, 11 winners, 4 losers
Lc=[((0,1,2,3),12),((0,4,5,6),12),((4,5,6,7,8,9,10),21),((1,2,3,7,8,9,10),21)]
fc=lambda b0:auction([b0]+[Q(4)]*10,[(mask(*S),Q(b)) for S,b in Lc],'mrc')[0][0]
print("c) MRC 11 winners 4 losers b0 3,3.5,4:",*map(str,(fc(Q(3)),fc(Q(7,2)),fc(Q(4)))),"slope",slope(fc,4,3)[0])
# same three through program 1 (bundle level, claimed prices, KKT)
def p1(w,wb,L,b0,p,lam,mrc=None):
    bundles=[fs([j]) for j in range(w)]+[fs(S) for S,_ in L]; bids=[Q(b0)]+[Q(x) for x in wb]+[Q(b) for _,b in L]
    v,nT,nc=V1.check(bundles,bids,fs(range(w)),{j:Q(t) for j,t in enumerate(p)},{fs(S):Q(l) for S,l in lam.items()},{},mrc); return {j:str(a) for j,a in v.items()}
print("   program 1 (a):",p1(6,[10]*5,La,10,[9]+[7]*3+[2]*2,{(0,1,2,3):7,(0,4,5):2}))
print("   program 1 (b):",p1(11,[7]*6+[5]*4,Lb,7,[6]+[5]*6+[4]*4,{(0,1,2,3):1,(0,4,5,6):1,tuple(range(11)):4}))
print("   program 1 (c):",p1(11,[4]*10,Lc,4,[3]*11,{S:Q(3,2)+50 for S,_ in Lc},dict(y={fs(S):Q(1,2) for S,_ in Lc},rho=Q(100))))
# ---- (d) Theorem on the minimum-revenue family: bids exactly as in the note
def mrcfam(a,sets,e):
    k=len(sets[0]); N=len(sets); tau=Q(k,a); eps=Q(1,2*a); X=1-tau+eps*(2*tau-1); w=1+a+e
    KA=1+k-eps-k*X; KC=(a-k)*(1-X)+e*eps; star=1<<w; allw=set(range(w))
    L=[(mask(0,j)|star,Q(1)) for j in range(1,a+1)]
    for S in sets:
        A={0}|set(S); L+= [(mask(*A)|star,KA),(mask(*(allw-A))|star,KC)]
    f=lambda b0:auction([b0]+[Q(1)]*(a+e),L,'mrc')
    t=Q(1,10**5); hi=f(Q(1)); lo=f(1-t); s=(hi[0][0]-lo[0][0])/t
    assert hi[0]==[1-eps]+[1-X]*a+[eps]*e and hi[1]==[0]*w and lo[1]==[0]+[t]*a+[0]*e
    assert s==Q(a*k*e,e*(a+k*k)+(a-k)**2); return w,s
win=lambda a,k:[[(i+t)%a+1 for t in range(k)] for i in range(a)]
blk=lambda m,s:[[i*s+t+1 for t in range(s)] for i in range(m)]
for nm,a,S,e in (("blocks 2x3,r=4",6,blk(2,3),4),("blocks 3x3,r=5",9,blk(3,3),5),("blocks 4x4,r=9",16,blk(4,4),9),("windows a=4,k=2,e=1",4,win(4,2),1),
                 ("windows a=6,k=4,e=3",6,win(6,4),3),("p=3: a=6,k=4,e=2",6,win(6,4),2),("p=4: a=10,k=5,e=5",10,win(10,5),5),("p=5: a=15,k=6,e=9",15,win(15,6),9)):
    w,s=mrcfam(a,S,e); print("d)",nm,"winners",w,"rate",s,round(float(s),5),"bound",round((w**.5+1)/4,5),flush=True)
