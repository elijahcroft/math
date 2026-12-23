import sys,math;sys.path.insert(0,'code')
from certE import cert
from fractions import Fraction as Fr
for num,den in ((2,0),(65,5),(33,4)):
    V,err,id=cert(150,[3,4,4,1000],46,18,num,den)
# --- from the cut model (M=18) to unlimited servers, exact inequalities
# (i) for time to go s>=1/100 and |x|>=6 rejecting is optimal: D1V >= 1000*int_0^{1/100} P(tagged customer present)*P(at least 3 of 6 others present) dt
#     >= 1000*(1/100)*q*P(Bin(6,q)>=3), q=exp(-1/100) > 1-1/100
q=Fr(99,100);lb=10*q*sum(math.comb(6,k)*q**k*(1-q)**(6-k) for k in range(3,7));print('lower bound for D1V at level>=6, time>=0.01:',float(lb),'> 9.2:',lb>Fr(46,5))
# (ii) last 1/100: at most Poisson(1.5) arrivals; level at time-to-go 1/100 is <=6, so an acceptance at level >=18 needs a 13th arrival. E(N-12)^+ <= sum_{k>=13} (k-12) 1.5^k/k!
E=sum((k-12)*Fr(3,2)**k/math.factorial(k) for k in range(13,40))+Fr(1,10**20);print('E(excess acceptances) <=',float(E),' so 0<=V_cut-V<=',float(E*Fr(46,5)),' effect on D12V <=',float(2*E*Fr(46,5)))
