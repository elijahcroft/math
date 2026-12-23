# Exact check of the formula used for nu_l (number of a/b-words with right-scan {b} and left-scan != {b}, by cost),
# by a transfer computation over all 2^l words implicitly, for l <= 60.
from spr_formula import nu
def F(t,c):  # Fitch step: state t (1=a,2=b,3=ab) meets letter c
    return (t&c, 0) if t&c else (3,1)
K=40
states={ (3,(1,2,3)): [1]+[0]*K }   # (left-scan state, map: start state t -> right-scan result of the word read so far)
for l in range(1,61):
    new={}
    for (sL,mp),pol in states.items():
        for c in (1,2):
            s2,cost=F(sL,c)
            # appending c on the right: right scan starts at the right end, so new map(t) = old map(F(t,c))
            mp2=tuple(mp[F(t,c)[0]-1] for t in (1,2,3))
            key=(s2,mp2)
            tgt=new.setdefault(key,[0]*(K+1))
            for i,a in enumerate(pol):
                if a and i+cost<=K: tgt[i+cost]+=a
    states=new
    got=[0]*(K+1)
    for (sL,mp),pol in states.items():
        if mp[2]==2 and sL!=2:      # right scan started from {a,b} ends in {b}; left scan not {b}
            for i,a in enumerate(pol): got[i]+=a
    want=[0]+list(nu(l,K))[:K]
    assert got==want,(l,got[:6],want[:6])
print("nu_l formula verified exactly for l = 1..60 (all costs up to",K,")", "number of joint states:",len(states))
