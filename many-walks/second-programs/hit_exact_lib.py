# Exact test of  h^k_max >= 1/(1-(1-1/h_max)^k) >= h_max/k  (sharp form of Efremenko-Reingold Open Problem 3.4)
from fractions import Fraction as Fr
import itertools, random
def solve(A,b):
    n=len(A);M=[r[:]+[x] for r,x in zip(A,b)]
    for c in range(n):
        p=next(r for r in range(c,n) if M[r][c]!=0);M[c],M[p]=M[p],M[c]
        iv=1/M[c][c];M[c]=[x*iv for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                f=M[r][c];M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    return [r[-1] for r in M]
