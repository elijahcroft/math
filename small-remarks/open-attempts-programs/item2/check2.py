# separate count of perfect matchings by number of crossings (all matchings listed, exact integers)
def cross(p,q,r): return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
def count(P):
    n=len(P); out={}
    assert all(cross(P[i],P[j],P[k])!=0 for i in range(n) for j in range(i) for k in range(j))
    X=lambda s,t: (cross(P[s[0]],P[s[1]],P[t[0]])>0)!=(cross(P[s[0]],P[s[1]],P[t[1]])>0) and (cross(P[t[0]],P[t[1]],P[s[0]])>0)!=(cross(P[t[0]],P[t[1]],P[s[1]])>0)
    def rec(left,M,c):
        if not left: out[c]=out.get(c,0)+1; return
        a=left[0]
        for b in left[1:]:
            rec([x for x in left[1:] if x!=b],M+[(a,b)],c+sum(X((a,b),t) for t in M))
    rec(list(range(n)),[],0); return dict(sorted(out.items()))
S={'n6':[[2640,582],[646,1406],[-232,1518],[468,1493],[317,1136],[1294,364]],
'n8':[[3176,118],[1515,2305],[1032,3997],[-1164,2234],[-486,1530],[-562,-1640],[3466,-2464],[3153,28]],
'n10 nonconvex':[[1311,828],[653,2050],[809,1850],[736,1949],[-481,1063],[-274,1332],[-426,702],[1009,46],[1333,393],[1418,-80]],
'n12 nonconvex':[[1640,276],[479,1956],[1220,1477],[896,1918],[1477,1115],[-56,1890],[-280,918],[-124,381],[-279,563],[524,29],[1458,-419],[1663,192]]}
for k,P in S.items(): print(k,count(P)); 
for n in (6,8,10,12): print('convex',n,count([(i,i*i) for i in range(n)]))
