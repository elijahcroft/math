# own check: three paths; is it enough to test searches that leave each path at most once before finishing it? (exact)
import sys
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
def solve(rays,early,total=None):
    """least expected time; early = most early legs allowed per ray (None: no limit), total = most early legs in all"""
    M=sum(m for r in rays for _,m in r); ED=sum(d*m for r in rays for d,m in r); L=[len(r) for r in rays]
    @lru_cache(None)
    def V(u,e):
        if all(a==b for a,b in zip(u,L)): return (0,())
        left=sum(m for r,a in zip(rays,u) for _,m in r[a:]); best=None
        for i,r in enumerate(rays):
            g=0
            for j in range(u[i],L[i]):
                g+=r[j][1]; last=j+1==L[i]
                if not last and early is not None and e[i]>=early: continue
                if not last and total is not None and sum(e)>=total: continue
                f=e if last or (early is None and total is None) else e[:i]+(e[i]+1,)+e[i+1:]
                c,p=V(u[:i]+(j+1,)+u[i+1:],f); c+=r[j][0]*(left-g)
                if best is None or c<best[0]: best=(c,(("ABCD"[i],r[j][0]),)+p)
        return best
    c,p=V((0,)*len(rays),(0,)*len(rays)); return F(ED+2*c,M),p
def walk(rays,p):                # the same from the definition: walk and note when each point is reached
    t=0; seen={}
    for x,d in p:
        i="ABCD".index(x)
        for y,m in rays[i]:
            if y<=d and (i,y) not in seen: seen[i,y]=t+y
        t+=2*d
    M=sum(m for r in rays for _,m in r); return F(sum(m*seen[i,y] for i,r in enumerate(rays) for y,m in r),M)
R=[((1,2),(5,2),(12,1)),((3,60),(8,2)),((4,95),(5,4))]
for name,a in (("no early leg",(0,None)),("at most one early leg per ray",(1,None)),("at most two per ray",(2,None)),("at most three in all",(None,3)),("no limit",(None,None))):
    c,p=solve(R,*a); print(name,c,float(c),p,"walked:",walk(R,p)==c)
