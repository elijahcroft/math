# Program 2 (separate): from Definition 3. up to two cheaters break one match each; two cheaters match each other, a sole cheater may match someone;
# then non-cheaters freed by the break may add ONE match each. cheaters must strictly gain overall, each newly matching non-cheater must strictly want its match.
from fractions import Fraction as F
from itertools import product
app=[0,1]; emp=[0,1]                      # a=0,b=1 ; e=0,f=1 ; both applicants affiliated with employer 0
likeA=[[1,0],[0,0]]                       # a likes e only; b likes nobody
likeE=[[1,0],[0,0]]                       # e likes a only; f likes nobody
affE={0:{0:[0,1],1:[1,0]},1:{}}           # e wants a at f, wants b at e
cap=1
def v(side,i,M,l):
    if side=='A': return sum(likeA[i][e] for e in emp if M[i][e])
    return sum(likeE[i][a] for a in app if M[a][i])+l*sum(affE[i][a][e] for a in affE[i] for e in emp if M[a][e])
def feasible(M): return all(sum(r)<=cap for r in M) and all(sum(M[a][e] for a in app)<=cap for e in emp)
def unstable(M,l):
    pairs=[(a,e) for a in app for e in emp]; wit=[]
    for bits in product((0,1),repeat=4):   # every other matching N reachable by some deviation
        N=[[bits[2*a+e] for e in emp] for a in app]
        if N==M or not feasible(N): continue
        lost=[(a,e) for a,e in pairs if M[a][e] and not N[a][e]]; new=[(a,e) for a,e in pairs if N[a][e] and not M[a][e]]
        if len(lost)>2: continue
        for ch in product(*[(('A',a),('E',e)) for a,e in lost]):     # who cheats on each broken match
            S=set(ch)
            if len(S)!=len(lost): continue
            if len(S)==2:
                sides=sorted(S)
                if sides[0][0]!='A' or sides[1][0]!='E' or (sides[0][1],sides[1][1]) not in new: continue
            ok=all(v(s,i,N,l)>v(s,i,M,l) for s,i in S)
            for a,e in new:
                O=[r[:] for r in N]; O[a][e]=0
                for s,i in (('A',a),('E',e)):
                    if (s,i) not in S: ok&= v(s,i,N,l)>v(s,i,O,l)
            if ok: wit.append((N,ch))
    return wit
M=[[0,1],[1,0]]
for l in (F(0),F(1,4),F(49,100),F(1,2),F(3,4),F(1)): w=unstable(M,l); print('lambda',l,'UNSTABLE' if w else 'stable',w[:1])
