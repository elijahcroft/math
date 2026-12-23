# minimum maximal ("clumsy") free packing of a x b rectangles (both orientations) on an n x n board; n defaults to a*b
# exact branch and bound: minimum independent dominating set in the overlap graph of placements.
import sys, time
def solve(a,b,n,K,tlimit=50,fixed=False):
    P=[]
    shapes=[(a,b)] if fixed or a==b else [(a,b),(b,a)]
    for (w,h) in shapes:
        for x in range(n-w+1):
            for y in range(n-h+1):
                m=0
                for i in range(w):
                    for j in range(h): m|=1<<((x+i)*n+(y+j))
                P.append(m)
    N=len(P)
    nb=[0]*N   # closed neighbourhood bitmask over placements
    for i in range(N):
        for j in range(N):
            if P[i]&P[j]: nb[i]|=1<<j
    full=(1<<N)-1
    t0=time.time(); nodes=[0]; sol=[None]; timeout=[False]
    def pc(x): return bin(x).count('1')
    def rec(dom,avail,chosen,k):
        # dom: dominated placements (bitmask); avail: placements still selectable (disjoint from chosen)
        nodes[0]+=1
        if nodes[0]%2000==0 and time.time()-t0>tlimit: timeout[0]=True
        if timeout[0] or sol[0]: return
        und=full&~dom
        if und==0: sol[0]=list(chosen); return
        if k==0: return
        # undominated placements are exactly the free ones (avail & ~dom == und since free placement = disjoint from all chosen)
        # bound
        best=0; 
        # choose undominated vertex with fewest available dominators
        bv=-1; bc=10**9; u=und; cnt=0
        while u:
            lb=u&-u; v=lb.bit_length()-1; u^=lb
            c=pc(nb[v]&avail)
            if c<bc: bc=c; bv=v
            cnt+=1
            if cnt>40: break
        U=pc(und)
        cand=nb[bv]&avail
        lst=[]
        c=cand
        while c:
            lb=c&-c; q=lb.bit_length()-1; c^=lb
            lst.append((pc(nb[q]&und),q))
        lst.sort(reverse=True)
        if not lst: return
        mx=max(pc(nb[q]&und) for q in range(N) if (avail>>q)&1) if k<=3 else 10**9
        if U>k*mx: return
        for g,q in lst:
            if U-g>(k-1)*mx and k<=3: continue
            rec(dom|nb[q],avail&~nb[q],chosen+[q],k-1)
            if sol[0] or timeout[0]: return
    rec(0,full,[],K)
    return sol[0],P,nodes[0],timeout[0]
def show(sol,P,n):
    for y in range(n):
        print(''.join(next((chr(65+t) for t,q in enumerate(sol) if P[q]>>(x*n+y)&1),'.') for x in range(n)))
if __name__=="__main__":
    a,b,K=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); n=int(sys.argv[4]) if len(sys.argv)>4 else a*b
    fixed=len(sys.argv)>5
    sol,P,nodes,to=solve(a,b,n,K,fixed=fixed)
    print('a,b,n',a,b,n,'K',K,'placements',len(P),'nodes',nodes,'timeout',to,'solution' if sol else 'NO solution of size <=K' if not to else 'undecided')
    if sol: print(len(sol)); show(sol,P,n)
