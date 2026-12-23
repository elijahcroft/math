# Conjecture II (n_o non-increasing in the arrival intensity) : exact example, embedded chain
from fractions import Fraction as F
from simo2 import ms,stat,death
def no(R,m): return max(n for n in range(1,len(m)) if m[n]<=R)
for w2,ratio in((F(1,10),100),(F(1,20),400),(F(1,100),10000)):
    print('weight of long gaps',w2,'rate ratio',ratio)
    for e in range(-16,9,2):
        lam=F(2)**e if e>=0 else F(1,2**-e)
        m,_=ms(6,1,[(1-w2,1,ratio*lam),(w2,1,lam)]);print('  long-gap rate',lam,[round(float(x),3) for x in m[1:]])
