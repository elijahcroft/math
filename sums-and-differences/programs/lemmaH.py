# Lemma 1 check: the 7-vertex graph H has no embedding in Cay(Z^K/<rho>) for rho = 2e1-e2 or e1+e2-e3, K up to 9 (H has 9 edges, so no more labels can occur).
import sys
adj={0:[1,2,3],1:[0,2,4],2:[0,1,5],3:[0,6],4:[1,6],5:[2,6],6:[3,4,5]}   # triangle 0,1,2 ; 3,4,5 = w1,w2,w3 ; 6 = z
order=[0,1,2,3,4,5,6]
def norm(v,rho,piv):              # canonical representative mod rho: rho has entry -1 at index piv, clear that coordinate
    t=v[piv]; return tuple(x+t*r for x,r in zip(v,rho))
tot=0
for K in range(2,10):
    for name,r,piv in (('2e1-e2',(2,-1),1),('e1+e2-e3',(1,1,-1),2)):
        if len(r)>K: continue
        rho=tuple(r)+(0,)*(K-len(r)); gens=set()
        for i in range(K):
            for s in (1,-1):
                g=[0]*K; g[i]=s; gens.add(norm(tuple(g),rho,piv))
        assert len(gens)==2*K
        add=lambda a,b:tuple(x+y for x,y in zip(a,b)); sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
        nodes=0; found=False
        # break the symmetry of unused generators: generators with index>=len(r) enter in order
        def rec(i,pos,hi):
            global found_; 
            nonlocal_nodes[0]+=1
            if i==7: found_=True; return
            v=order[i]; nb=[u for u in adj[v] if u in pos]
            for j in range(min(K,max(hi,len(r))+1)):
                for s in (1,-1):
                    g=[0]*K; g[j]=s; p=norm(add(pos[nb[0]],tuple(g)),rho,piv)
                    if p in pos.values(): continue
                    if all(norm(sub(p,pos[u]),rho,piv) in gens for u in nb[1:]):
                        pos[v]=p; rec(i+1,pos,max(hi,j+1)); del pos[v]
        nonlocal_nodes=[0]; found_=False
        rec(1,{0:(0,)*K},len(r)); print('K',K,name,'nodes',nonlocal_nodes[0],'embedding found' if found_ else 'no embedding')
u=185; print('count check k=4:',(2*u+1)**3,'>',10*(12*u+15)**2,(2*u+1)**3>10*(12*u+15)**2)
