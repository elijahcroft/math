# Second, separately written check that dif(B) >= 5 for the 86-vertex graph B. Exact integers only.
# usage: verify.py prep | verify.py run <seconds>
import sys, json, time, os
from itertools import product, combinations, permutations
from math import gcd
def ball(R):
    tri=[(1,1,-1,0),(1,-1,1,0),(-1,1,1,0)]
    lev=[tri]; seen=set(tri)
    for _ in range(R):
        nx=[]
        for v in lev[-1]:
            for i in range(4):
                w=tuple((2 if j==i else 0)-v[j] for j in range(4))
                if w!=v and w not in seen: seen.add(w); nx.append(w)
        lev.append(nx)
    V=[v for l in lev for v in l]
    E=[(a,b) for a,b in combinations(range(len(V)),2) if sorted(x+y for x,y in zip(V[a],V[b]))==[0,0,0,2]]
    return V,E
V,E=ball(4); n=len(V); A=[[] for _ in V]
for a,b in E: A[a].append(b); A[b].append(a)
def prep():
    # sum certificate
    s=[1,20,400,8000]; f=[sum(x*y for x,y in zip(v,s)) for v in V]
    assert len(set(f))==n; sums={f[a]+f[b] for a,b in E}
    print('vertices',n,'edges',len(E),'max degree',max(map(len,A)),'distinct sums',sorted(sums))
    # cycles of length<=6 span the cycle space (rank mod a prime is a lower bound for the rational rank)
    eid={}
    for i,(a,b) in enumerate(E): eid[(a,b)]=(i,1); eid[(b,a)]=(i,-1)
    cyc=[]
    def dfs(path):
        if len(path)>=3 and path[0] in A[path[-1]] and path[1]<path[-1]: cyc.append(tuple(path))
        if len(path)<6:
            for u in A[path[-1]]:
                if u>path[0] and u not in path: dfs(path+[u])
    for v in range(n): dfs([v])
    p=1000003; piv={}
    for c in cyc:
        row={}
        for i in range(len(c)):
            e,sg=eid[(c[i],c[(i+1)%len(c)])]; row[e]=(row.get(e,0)+sg)%p
        while row:
            k=min(row)
            if k in piv:
                m=row[k]
                for kk,x in piv[k].items():
                    y=(row.get(kk,0)-m*x)%p
                    if y: row[kk]=y
                    else: row.pop(kk,None)
            else:
                iv=pow(row[k],-1,p); piv[k]={kk:x*iv%p for kk,x in row.items()}; break
    from collections import Counter
    print('cycles by length',Counter(map(len,cyc)),'rank',len(piv),'cycle rank',len(E)-n+1)
def minors3(M):
    out=[]
    for d in range(4):
        c=[j for j in range(4) if j!=d]; a,b,e=[[r[j] for j in c] for r in M]
        det=a[0]*(b[1]*e[2]-b[2]*e[1])-a[1]*(b[0]*e[2]-b[2]*e[0])+a[2]*(b[0]*e[1]-b[1]*e[0]); out.append((-1)**d*det)
    return out
def systems():
    Z=[z for z in product(range(-6,7),repeat=4) if 0<sum(map(abs,z))<=6]
    one=set(); two={}
    for rho in [(2,-1,0,0),(1,1,-1,0)]:
        # classes of z modulo Q rho : 2x2 minors with rho, primitive, up to sign
        cl={}
        for z in Z:
            P=[rho[i]*z[j]-rho[j]*z[i] for i,j in combinations(range(4),2)]; g=gcd(*P)
            if g==0: continue
            P=[x//g for x in P]; s=next(x for x in P if x); P=tuple(x if s>0 else -x for x in P); cl.setdefault(P,z)
        reps=list(cl.values())
        for z in reps: two[(rho,z)]=1
        for z1,z2 in combinations(reps,2):
            D=minors3([rho,z1,z2]); g=gcd(*D)
            if g==0: continue
            D=sorted(abs(x)//g for x in D)
            if D[0]>0 and len(set(D))==4: one.add(tuple(D))
    return sorted(one,key=lambda D:-D[3]),list(two)
def quotient(rho,z):
    # two independent integer functionals killing rho and z  -> images in Z^2, coded as one integer
    B=[]
    for e in combinations(range(4),3):   # generalized cross products
        for t in range(4):
            u=[0]*4; u[t]=1; w=minors3([rho,z,u])
            if any(w): B.append(w)
    f=B[0]; g=next(h for h in B if any(f[i]*h[j]-f[j]*h[i] for i,j in combinations(range(4),2)))
    return [f[i]*(1<<20)+g[i] for i in range(4)]
def search(gens,deadline):
    """all placements: triangle first (0,a,a+b), then always the unplaced vertex with fewest options, options recomputed from scratch lists"""
    S=set(gens)|{-g for g in gens}; nodes=0
    def place(opt,used,v,p,placed):
        new=dict(opt); new.pop(v,None)
        for u in A[v]:
            if u in placed: continue
            c=new.get(u); c=frozenset(p+s for s in S)-used if c is None else frozenset(q for q in c if q-p in S)
            if not c: return None
            new[u]=c
        for u,c in new.items():
            if p in c:
                c=c-{p}
                if not c: return None
                new[u]=c
        return new
    starts=[(a,b) for a in S for b in S if a+b in S and a+b!=0]
    # symmetry: S3 permutes the triangle, x->-x reverses; keep one start per orbit of the ordered triple
    keep=set(); st=[]
    for a,b in starts:
        pts=(0,a,a+b); orb=[]
        for q in permutations(pts):
            for sg in (1,-1): orb.append((sg*(q[1]-q[0]),sg*(q[2]-q[0])))
        m=min(orb)
        if m not in keep: keep.add(m); st.append((a,b))
    for a,b in st:
        opt={}; used=set(); placed=set(); ok=True
        for v,p in ((0,0),(1,a),(2,a+b)):
            if v in opt and p not in opt[v]: ok=False; break
            used.add(p); placed.add(v); opt=place(opt,used,v,p,placed)
            if opt is None: ok=False; break
        if not ok: continue
        stack=[(opt,frozenset(used),frozenset(placed))]
        while stack:
            opt,us,pl=stack.pop(); nodes+=1
            if nodes%2000==0 and time.time()>deadline: return None,nodes
            if len(pl)==n: return True,nodes
            v=min(opt,key=lambda u:(len(opt[u]),-len(A[u]),u))
            for p in opt[v]:
                u2=us|{p}; p2=pl|{v}; o=place(opt,u2,v,p,p2)
                if o is not None: stack.append((o,u2,p2))
    return False,nodes
if __name__=='__main__':
    if sys.argv[1]=='prep':
        prep(); one,two=systems(); print('rank-3 lattices: D sets',len(one),'max',one[0]); print('rank-2 lattices',len(two))
    else:
        sf='verify_state.json'; st=json.load(open(sf)) if os.path.exists(sf) else {}
        one,two=systems(); T=time.time()+float(sys.argv[2]); jobs=[]
        # rank 1 lattices
        for rho in [(2,-1,0,0),(1,1,-1,0)]:
            f=[(1,2,0,0),(0,0,1,0),(0,0,0,1)] if rho[0]==2 else [(1,0,1,0),(0,1,1,0),(0,0,0,1)]
            jobs.append(('r1'+str(rho),[f[0][i]*(1<<40)+f[1][i]*(1<<20)+f[2][i] for i in range(4)]))
        for rho,z in two:
            g=quotient(rho,z)
            if 0 in g or len(set(map(abs,g)))<4: continue
            jobs.append(('r2'+str(rho)+str(z),g))
        jobs+= [('r3'+str(D),list(D)) for D in one if D[3]>=10]
        for k,g in jobs:
            if k in st: continue
            if time.time()>T: break
            r,nd=search(g,T)
            if r is None: break
            st[k]=[r,nd]
            if r: print('EMBEDDING FOUND',k)
        json.dump(st,open(sf,'w')); print('jobs',len(jobs),'done',sum(k in st for k,_ in jobs),'embeddings',sum(1 for v in st.values() if v[0]),'nodes',sum(v[1] for v in st.values()))
