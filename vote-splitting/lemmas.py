# exact checks of the proved statements
from fractions import Fraction as F
from ex1 import joint, partitions, refinements
# Theorem B: one big player a split into two pieces b1+b2: S_B >= S_A/2 + 1/(2(m+2)); also closed formula for S_A
n=0; tight=[]
for m in range(1,41):
    for a in range(2,41):
        for T in range(1,m+a+1):
            SA=joint((a,),m,T)
            assert SA==F(min(T,a,m+1,m+a+1-T),m+1)
            for b1 in range(1,a//2+1):
                SB=joint((b1,a-b1),m,T); n+=1
                assert SB>=SA/2+F(1,2*(m+2)),(m,a,T,b1)
                # closed formula used in the proof
                u=max(0,m+1-T); v=max(0,T-a)
                G=lambda j: j*(m+1-j) if 0<=j<=m+1 else 0
                ps=F(G(T-b1)+G(T-a+b1)+u*(u+1)+v*(v+1),(m+2)*(m+1))
                assert 1-SB==ps
                if SB==SA/2+F(1,2*(m+2)): tight.append((m,a,T,b1))
print("Theorem B checked on",n,"games; equality cases:",len(tight),tight[:8])
# Lemma A: S_B >= c_B/(m+c_B); monotone case T<=min piece
n=0
for s in range(2,12):
    for A in partitions(s):
        for B in refinements(A):
            for m in range(1,9):
                for T in range(1,s+m+1):
                    SB=joint(B,m,T); n+=1
                    assert SB>=F(len(B),m+len(B))
                    if T<=min(B): assert SB>=joint(A,m,T)
                    assert joint(A,m,T)<=F(2*s,s+m)      # Theorem 1 of the paper
                    assert joint(B,m,T)==joint(B,m,s+m+1-T)  # reversal symmetry
print("Lemma A, monotone case, Theorem 1, reversal symmetry checked on",n,"(A,B,m,T)")
