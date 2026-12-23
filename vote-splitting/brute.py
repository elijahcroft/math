# second, independent program: joint Shapley-Shubik power of the big players' pieces by listing all orderings
import itertools, random, sys
from fractions import Fraction as F
from math import factorial
def joint_brute(parts, m, T):
    players=[(w,1) for w in parts]+[(1,0)]*m   # (weight, owned by a big player?)
    n=len(players); big=0; tot=0
    for perm in itertools.permutations(range(n)):
        s=0
        for i in perm:
            s+=players[i][0]
            if s>=T:
                big+=players[i][1]; break
        tot+=1
    return F(big,tot)
if __name__=="__main__":
    from ex1 import joint, refinements, partitions
    random.seed(5); n=0
    # all games with at most 8 players in B
    for s in range(2,8):
        for A in partitions(s):
            for B in refinements(A):
                for m in range(0,9-len(B)):
                    if len(B)+m>8: continue
                    for T in range(1,s+m+1):
                        assert joint_brute(B,m,T)==joint(B,m,T),(B,m,T); n+=1
    print("games agreeing between the two programs:",n)
    # named cases
    print("A={4} m=1 T=3:",joint_brute((4,),1,3),"B={2,2}:",joint_brute((2,2),1,3),"B={1,1,1,1}:",joint_brute((1,1,1,1),1,3))
    for m in range(1,5):
        print("m",m,"A={m+1},T=m+1:",joint_brute((m+1,),m,m+1),"full split:",joint_brute((1,)*(m+1),m,m+1))
