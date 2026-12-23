# Independent check of the "exactly two contacts" example, forward Markov chain, exact fractions.
# Household of N0=n+1 places; m people present (unvaccinated); each case picks 2 of the other n places uniformly.
from fractions import Fraction as Fr
from math import comb
def mu(m,n,d=2):
    # state: susceptibles s, infectives still to act i ; start s=m-1, i=1
    from functools import lru_cache
    @lru_cache(None)
    def ext(s,i):          # expected number of further cases
        if i==0 or s==0: return Fr(0)
        return sum(Fr(comb(s,j)*comb(n-s,d-j),comb(n,d))*(j+ext(s-j,i-1+j)) for j in range(0,min(s,d)+1) if n-s>=d-j)
    return 1+ext(m-1,1)
if __name__=='__main__':
    for n in list(range(17,24))+[30,46,47,48]:
        a,b,c=mu(n+1,n),mu(n,n),mu(n-1,n)
        D=(n+1)*a-2*n*b+(n-1)*c
        print('household places',n+1,'Delta_%d ='%n,float(D),'NEGATIVE' if D<0 else 'positive')
    n=19; a,b,c=mu(20,19),mu(19,19),mu(18,19)
    print('mu_20,mu_19,mu_18 =',float(a),float(b),float(c)); D=20*a-38*b+18*c
    print('20 mu_20 + 18 mu_18 =',float(20*a+18*c),' 2*19 mu_19 =',float(38*b)); print('exact numerator sign',D.numerator<0,'digits',len(str(D.denominator)))
