import math
d=0.75**10; print('delta',d,'<=1/16',d<=1/16)
dp=d+(2/math.e)**60; print('delta_prime',dp,'2dp',2*dp,'<1/4',2*dp<.25)
# median of Bin(6k,1/e) >= floor(6k/e) >= k
print('floor(6k/e)>=k for k<=1e6:',all(math.floor(6*k/math.e)>=k for k in range(1,10**6)))
# Lemma 1: q >= 1-16^{-1/kappa} >= 1/(2 kappa) for kappa>=60
print('L1',all(1-16**(-1/K)>=1/(2*K) for K in range(60,200000)))
# Lemma 4, eps=1/100, a>=100, theta=1/a
eps=.01; f=lambda a: math.exp(8*eps)-1+2*a*math.exp(4*eps*a-a/2)
print('P(Z=0) bound at a=100:',f(100),' decreasing check',f(200)<=f(100)); print('(50/a)e^{a/2}>=1 at a=100',.5*math.exp(50)>=1)
print('q bound eps*log(2K)/K<=1/2:',max(eps*math.log(2*K)/K for K in range(60,10**5)))
# Lemma 3b: E max eta <= sqrt(2s)(1+0.5*sqrt(pi/2)), s=4 kappa t
A=math.sqrt(8)*(1+.5*math.sqrt(math.pi/2)); print('eta const',A)
B=math.sqrt(800)+math.sqrt(2)/math.sqrt(2*math.pi)*2*math.exp(-100); print('zeta const',B)
C=B+math.sqrt(2)*A; print('phi const',C,'<=35',C<=35)
# T: P(max|phi0|>=sqrt(T/2)) <= 70/sqrt(T/2) <=1/8 in units kappa t
T=2*560**2; print('T/(kt)',T,'C_max <= 8T =',8*T,'kt; times 60*3 =',8*T*180)
