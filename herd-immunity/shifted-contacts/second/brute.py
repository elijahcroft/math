# Independent brute-force check (no use of lib.py formulas except for comparison at the end).
# Household of n, T has atoms, graph G0 subset G1 built from the same T's. Exact fractions for n=3.
from fractions import Fraction as Fr
from itertools import product
import sys
def anc(n, edges, target_set):
    A = set(target_set); ch=True
    while ch:
        ch=False
        for (i,j) in edges:
            if j in A and i not in A: A.add(i); ch=True
    return A
def brute(n, atoms, e0, e1, pi):
    """atoms: list of (prob, (q0,q1)) where q0=P(no G0 edge | T), q1=P(no G1 edge | T) (q1<=q0), plus T value.
       returns dict of expectations."""
    pairs = [(i,j) for i in range(n) for j in range(n) if i!=j]
    out = dict(s=0, Phi=0, PhiK=0, sK=0, dPhi=0, ds=0)
    joint = {}   # (k, d) -> prob of anc1(0)=first k... (sizes only)   [unconditional on I]
    condtau = {} # k -> [sum prob, sum prob*tau] given 0 in S'
    for Ts in product(range(len(atoms)), repeat=n):
        pT = Fr(1)
        for a in Ts: pT *= atoms[a][0]
        if pT == 0: continue
        for states in product(range(3), repeat=len(pairs)):   # 0 none, 1 G1 only, 2 both
            p = pT
            for (i,j),st in zip(pairs,states):
                t, q0, q1 = atoms[Ts[i]][1]
                p *= (q1, q0-q1, 1-q0)[st]
                if p == 0: break
            if p == 0: continue
            E1 = [pr for pr,st in zip(pairs,states) if st>=1]
            E0 = [pr for pr,st in zip(pairs,states) if st==2]
            A1 = anc(n,E1,{0}); A0 = anc(n,E0,{0}); K=len(A1); C0=len(A0)
            joint[(K,C0)] = joint.get((K,C0),0)+p
            for Iset in product((0,1), repeat=n):
                if any(Iset[a] for a in A1): continue     # need 0 in S'
                pI = p
                for x in Iset: pI *= (1-pi) if x else pi
                # infected = descendants of I in G1
                inf = set(i for i in range(n) if Iset[i]); ch=True
                while ch:
                    ch=False
                    for (i,j) in E1:
                        if i in inf and j not in inf: inf.add(j); ch=True
                tau = sum(atoms[Ts[i]][1][0] for i in inf)
                out['s']+=pI; out['Phi']+=pI*C0; out['PhiK']+=pI*C0*K; out['sK']+=pI*K
                out['dPhi']+=pI*C0*K*tau; out['ds']+=pI*K*tau
                c = condtau.setdefault(K,[0,0,0,0]); c[0]+=pI; c[1]+=pI*tau; c[2]+=pI*C0; c[3]+=pI*C0*tau
    return out, joint, condtau
if __name__=='__main__':
    sys.path.insert(0,'.')
    from lib import mu, zF
    n=3
    cases = [ ([(Fr(1),1)], Fr(1,2), 1, 2, Fr(1,3)),
              ([(Fr(1),1)], Fr(4,5), 1, 3, Fr(9,10)),
              ([(Fr(9,10),0),(Fr(1,10),3)], Fr(1,2), 1, 2, Fr(1,2)),
              ([(Fr(1,2),1),(Fr(1,2),2)], Fr(2,3), 2, 3, Fr(1,5)),
              ([(Fr(1,3),0),(Fr(1,3),1),(Fr(1,3),4)], Fr(3,4), 1, 1, Fr(2,5)),
              ([(Fr(99,100),1),(Fr(1,100),20)], Fr(9,10), 1, 4, Fr(3,4)) ]
    for law,u,a,b,pi in cases:
        # e^{-lam0 t} = u^(a t), e^{-lam1 t} = u^(b t)
        atoms = [(p,(t,u**(a*t),u**(b*t))) for p,t in law]
        out, joint, ct = brute(n, atoms, None, None, pi)
        phi0 = lambda k: sum(p*u**(a*k*t) for p,t in law)
        phi1 = lambda k: sum(p*u**(b*k*t) for p,t in law)
        mus = [mu(m,phi0) for m in range(n+1)]
        z,F,P = zF(n, phi1, pi, mus)
        ok1 = (out['s']==1-z, out['Phi']==F)
        # conditional independence given K under {0 in S'}: E[C0 tau|K] = E[C0|K]E[tau|K]
        ok2 = all(c[3]*c[0]==c[1]*c[2] for c in ct.values())
        avals = {k: ct[k][2]/ct[k][0] for k in sorted(ct)}; bvals={k: ct[k][1]/ct[k][0] for k in sorted(ct)}
        cov = out['dPhi']*out['sK'] - out['ds']*out['PhiK']     # sign of Cov_{Q*}(C0,tau) (times positive)
        print('identity s,Phi:',ok1,' cond.indep:',ok2,' a(k):',[str(v) for v in avals.values()],' b(k):',[float(v) for v in bvals.values()],' cov sign:', float(cov))
        # derivative check (float): d/dlog(lam1) of Phi and s versus -lam1*E[C0 K tau;.]: need lam1 = -b*ln u
        import math
        lam1 = -b*math.log(u); h=1e-6
        def val(scale):
            ph = lambda k: sum(float(p)*math.exp(-lam1*scale*k*t) for p,t in law)
            zz,FF,_ = zF(n, ph, float(pi), [float(m) for m in mus]); return 1-zz, FF
        sp,Fp = val(1+h); sm,Fm = val(1-h)
        print('   dPhi/dloglam num %.8f formula %.8f | ds num %.8f formula %.8f' % ((Fp-Fm)/(2*h), -lam1*out['dPhi'], (sp-sm)/(2*h), -lam1*out['ds']))
