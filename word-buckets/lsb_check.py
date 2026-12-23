# separate check of the counterexample. Distances by breadth-first search over single edits (insert, delete, substitute), no DP table.
import sys
from itertools import product
def nb(x,al):
    S=set()
    for i in range(len(x)+1):
        for c in al: S.add(x[:i]+c+x[i:])
    for i in range(len(x)):
        S.add(x[:i]+x[i+1:])
        for c in al: S.add(x[:i]+c+x[i+1:])
    S.discard(x); return S
def balls(n,al,R):
    memo={}
    def N(x):
        if x not in memo: memo[x]=nb(x,al)
        return memo[x]
    allS=[''.join(p) for p in product(al,repeat=n)]; d={}
    for x in allS:
        dist={x:0}; fr=[x]
        for k in range(1,R+1):
            nx=[]
            for y in fr:
                for z in N(y):
                    if z not in dist and abs(len(z)-n)<=R-k: dist[z]=k; nx.append(z)
            fr=nx
        d[x]={z:v for z,v in dist.items() if len(z)==n}
    return allS,d
def check(n,al,B,r,d,allS):
    """list of pairs (s,t), d<=r, with no common bucket in B within r"""
    B=set(B); near={x:{v for v in B if d[x].get(v,99)<=r} for x in allS}; bad=[]; c=0
    for x in allS:
        for y,k in d[x].items():
            if k<=r and x<=y:
                c+=1
                if not(near[x]&near[y]): bad.append((x,y,k))
    return c,bad
if __name__=='__main__':
    B8="AAACAACC AACAAAAC AACACACC AACCACCC AACCCCAC ACAAAACC ACCCAAAC ACCCCACC CAAAACAA CAAACCCA CACCCCAA CCAAACAA CCAACAAA CCACACAA CCACCCCA CCCACCAA".split()
    allS,d=balls(8,'AC',5)
    for r in (1,2,3,4,5):
        c,bad=check(8,'AC',B8,r,d,allS); print('n=8 two letters |B|=%d r=%d: pairs %d, unserved %d'%(len(set(B8)),r,c,len(bad)),bad[:4])
    s,t='AACCAACC','CCAACCAA'
    for v in B8: print(v,d[s].get(v,'>5'),d[t].get(v,'>5'),end=' | ')
    print()
    B6="AACCAC AAGAGA AAGGGA ACACAA ACAGGC ACCCAA ACCGCA ACCGGA AGCGGA AGCGGC CCAAGC CGACCC CGACCG CGAGCG CGCACG CGGACG CGGCAC GAAACC GAGCCG GAGGAA GCAAGG GCAGCG GCCAGA GCCGCA GCGCGC GGAAAC GGAAGC".split()
    allS,d=balls(6,'ACG',4)
    for r in (3,4):
        c,bad=check(6,'ACG',B6,r,d,allS); print('n=6 three letters |B|=%d r=%d: pairs %d, unserved %d'%(len(set(B6)),r,c,len(bad)),bad[:4])
