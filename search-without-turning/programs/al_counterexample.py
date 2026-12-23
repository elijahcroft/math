# Counterexample to Theorem 7 of Alpern & Lidbetter (arXiv:1910.13178, EJOR 2020): "a hiding distribution on a two-arc star is
# simply searchable iff it is forward biased".  Everything from the definitions, exact fractions; walks simulated point by point.
from fractions import Fraction as F
import itertools
def Hbound(x,h,l,mu):                      # their condition (10)
    return (x+max(h*mu-l,F(0)))/(x+mu-l)
def expected_time(walk,atoms):              # walk = list of turning points starting from 0; atoms = {position:mass}
    t=F(0);pos=F(0);T={}
    for a in atoms:
        if a==0: T[a]=F(0)
    for w in walk:
        for a in atoms:
            if a not in T and min(pos,w)<=a<=max(pos,w): T[a]=t+abs(a-pos)
        t+=abs(w-pos);pos=w
    assert len(T)==len(atoms)
    return sum(T[a]*m for a,m in atoms.items())
def report(l1,l2,atoms):
    mu=l1+l2; h1=sum(m for a,m in atoms.items() if a>0); h2=1-h1; assert sum(atoms.values())==1 and h1/l1>=h2/l2
    ok=True
    R=sorted(a for a in atoms if a>0); L=sorted(-a for a in atoms if a<0)
    for x in R:
        c=sum(atoms[a] for a in R if a<=x); H=Hbound(x,h1,l1,mu); ok&=c<=H; print("  right arc x =",x," F1 =",c," bound",H," strict" if c<H else " equal")
    for y in L:
        c=sum(atoms[-a] for a in L if a<=y); H=Hbound(y,h2,l2,mu); ok&=c<=H; print("  left arc  y =",y," F2 =",c," bound",H," strict" if c<H else " equal")
    print("  forward biased:",ok)
    S1=expected_time([l1,-l2],atoms); S2=expected_time([-l2,l1],atoms)
    best=min((expected_time([x,-y,l1,-l2],atoms),x,-y) for x in R for y in L)
    # all alternating walks through atoms (complete list: turning points among atoms, increasing on both sides)
    allb=None
    for i in range(len(R)):
        for j in range(len(L)):
            for A in itertools.combinations(R[:-1],i):
                for B in itertools.combinations(L[:-1],j):
                    for start in (0,1):
                        a=list(A)+[l1]; b=[-q for q in B]+[-l2]; w=[]
                        while a or b:
                            src=a if (len(w)+start)%2==0 else b
                            if src: w.append(src.pop(0))
                            else: w+= (a or b); break
                        v=expected_time(w,atoms); allb=v if allb is None or v<allb else allb
    print("  depth-first: right first",S1," left first",S2,"\n  best with turning points x,-y,end,end:",best,"\n  optimum over all walks",allb)
    print("  -> depth-first optimal?",min(S1,S2)==allb)
print("A. unit arcs, masses 2/3 and 1/3"); report(F(1),F(1),{F(1,2):F(5,9),F(1):F(1,9),F(-9,20):F(9,29),F(-1):F(2,87)})
print("B. all inequalities strict before the ends, small numbers"); report(F(1),F(1),{F(1,2):F(11,20),F(1):F(7,60),F(-2,5):F(1,4),F(-1):F(1,12)})
print("C. every inequality strict before the ends"); C={F(1,2):F(11,20),F(1):F(7,60),F(-9,20):F(3,10),F(-1):F(1,30)}; report(F(1),F(1),C)
# D. density version of C: each atom spread evenly over an interval of length e; no walk below turns inside such an interval,
# so the mean arrival time of the piece is the arrival time at its midpoint.
e=F(1,1000); mid={F(1,2)+e/2:F(11,20),1-e/2:F(7,60),-(F(9,20)+e/2):F(3,10),-(1-e/2):F(1,30)}
def Fpl(pieces,x): return sum(m*min(F(1),max(F(0),(x-a)/(b-a))) for a,b,m in pieces)
R=[(F(1,2),F(1,2)+e,F(11,20)),(1-e,F(1),F(7,60))]; L=[(F(9,20),F(9,20)+e,F(3,10)),(1-e,F(1),F(1,30))]
print("D. density version, pieces of length",e)
for name,P,h in (("right",R,F(2,3)),("left",L,F(1,3))):
    # the bound is concave in x and F is linear between break points, so break points are enough
    print("  ",name,[(str(x),Fpl(P,x)<=Hbound(x,h,F(1),F(2)),Fpl(P,x)<Hbound(x,h,F(1),F(2))) for x in sorted({t for a,b,m in P for t in (a,b)})])
d1=expected_time([F(1),F(-1)],mid); d2=expected_time([F(-1),F(1)],mid); w=expected_time([F(1,2)+e,-(F(9,20)+e),F(1),F(-1)],mid)
print("   right first",d1,float(d1)," left first",float(d2)," walk 1/2+e,-(9/20+e),1,-1:",w,float(w)," better:",w<min(d1,d2))
# cross-check with the separately written dynamic program and the two-ray criterion
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from cow_check import value,exhaustive,Kcond,two
for nm,q in (("A",[[(F(1,2),F(5,9)),(F(1),F(1,9))],[(F(9,20),F(9,29)),(F(1),F(2,87))]]),("C",[[(F(1,2),F(11,20)),(F(1),F(7,60))],[(F(9,20),F(3,10)),(F(1),F(1,30))]])):
    print("DP",nm,"optimum",value(q),"depth-first",exhaustive(q),"two-ray criterion",two(q),"K-condition",Kcond(q))
# 'only if' of van Ee's Conjecture 6.10 fails: walk simulation for the small example, and its density version by the criterion
ex={F(1):F(9,10),F(-1,5):F(1,20),F(-1):F(1,20)}
print("E. masses 9/10 at 1 | 1/20 at 1/5, 1/20 at 1:"); 
for wk in ([1,-1],[-1,1],[F(-1,5),1,-1]): print("  ",[str(z) for z in wk],expected_time([F(z) for z in wk],ex))
