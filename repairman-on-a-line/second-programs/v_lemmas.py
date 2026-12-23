# Exact tests of Lemmas 1-4 and of the one-skip theorem (taken from rep_src), all written independently on top of core.py.
import random,sys,time
from fractions import Fraction as Fr
from itertools import permutations
from core import *
seed=int(sys.argv[1]); T=float(sys.argv[2]); nmax=int(sys.argv[3]); rng=random.Random(seed); t0=time.time()
def rp():
    u=rng.random()
    return Fr(1) if u<.25 else Fr(rng.randint(1,9),10) if u<.6 else Fr(1,rng.randint(2,60)) if u<.8 else Fr(rng.randint(40,59),60)
cnt=dict(inst=0,reduction=0,swap=0,oneskip=0,oneskip_need3=0,sureb=0,runsort=0,e2e=0,keylemma=0)
while time.time()-t0<T:
    n=rng.randint(3,nmax)
    y=[Fr(rng.choice([-1,1,1])*rng.choice([rng.randint(1,9),rng.randint(1,150)])) for _ in range(n)]
    p=[rp() for _ in range(n)]; cnt['inst']+=1
    tab={o:cost_pair(o,y,p) for o in permutations(range(n))}
    bs=min((c for o,c in tab.items() if has_skip(o,y)),default=None); bn=min(c for o,c in tab.items() if not has_skip(o,y))
    if bs is not None: assert bs>bn,('E2E',y,p); cnt['e2e']+=1
    sample=list(tab) if n<=5 else rng.sample(list(tab),150)
    for o in sample:
        c=tab[o]
        # Lemma 2 (adjacent swap): sign of c(o)-c(swap at k) equals sign of H(u)-H(v)
        k=rng.randrange(n-1); u,v=o[k],o[k+1]; o2=o[:k]+(v,u)+o[k+2:]
        # law of X0 = last active of prefix
        law={}; z=Fr(1)
        for w in reversed(o[:k]): law[y[w]]=law.get(y[w],0)+z*p[w]; z*=1-p[w]
        law[Fr(0)]=law.get(Fr(0),0)+z
        phi=lambda t: sum(pr*abs(t-x) for x,pr in law.items())
        S=o[k+2:]; nS=sum(p[w] for w in S)
        def psi(t):
            s=Fr(0); z=Fr(1); rem=nS
            for w in S: rem-=p[w]; s+=z*p[w]*(1+rem)*abs(t-y[w]); z*=1-p[w]
            return s
        H=lambda t:(2+nS)*phi(t)-psi(t)
        assert tab[o]-tab[o2]==p[u]*p[v]*(H(y[u])-H(y[v])),('swap',y,p,o,k); cnt['swap']+=1
        i,J=first_skip(o,y)
        if i is None: continue
        b=o[i]; P=o[:i]; rest=o[i:]
        # Lemma 1 (reduction): cost(P+rest') - cost(P+rest'') = cost_m(rest') - cost_m(rest'') with root m = E X0
        law={}; z=Fr(1)
        for w in reversed(P): law[y[w]]=law.get(y[w],0)+z*p[w]; z*=1-p[w]
        mroot=sum(x*pr for x,pr in law.items())
        r2=list(rest); rng.shuffle(r2); r2=tuple(r2)
        assert tab[P+rest]-tab[P+r2]==cost_pair(rest,y,p,mroot)-cost_pair(r2,y,p,mroot),('reduction',y,p,o); cnt['reduction']+=1
        # M0: all skipped clients sorted in front of b
        Us=sorted(J,key=lambda w:abs(y[w])); m0=P+tuple(Us)+tuple(w for w in rest if w not in J)
        if p[b]==1: assert tab[m0]<c,('sureb',y,p,o); cnt['sureb']+=1
        # Lemma 4 (run sorting): maximal run of same-side clients starting at b
        j=i
        while j<n and y[o[j]]*y[b]>0: j+=1
        run=o[i:j]; srt=tuple(sorted(run,key=lambda w:abs(y[w])))
        if any(abs(y[run[a]])>abs(y[run[c2]]) for a in range(len(run)) for c2 in range(a+1,len(run))):
            assert tab[P+srt+o[j:]]<c,('runsort',y,p,o); cnt['runsort']+=1
        # key lemma (numerical claim, exact test): M0 or a move of b to another slot of the rest is strictly better
        wo=[w for w in o if w!=b]; ok=tab[m0]<c
        if not ok:
            for s in range(i+1,n):
                if tab[tuple(wo[:s]+[b]+wo[s:])]<c: ok=True;break
        assert ok,('KEY',y,p,o); cnt['keylemma']+=1
        # one-skip theorem
        if len(J)==1:
            x=J[0]; a1=P+(x,)+tuple(w for w in rest if w!=x); q=wo.index(x)
            a2=tuple(wo[:q+1]+[b]+wo[q+1:]); a3=tuple(wo[:q]+[b]+wo[q:])
            m2=min(tab[a1],tab[a2]); assert min(m2,tab[a3])<c,('oneskip',y,p,o); cnt['oneskip']+=1; cnt['oneskip_need3']+=m2>=c
print('seed',seed,cnt,'all assertions passed')
