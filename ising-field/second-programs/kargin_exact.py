# K_n, equal coupling J, uniform field H.  a=exp(2J), D=exp(2H) rational. exact inertia of the full 2^n chain
from fractions import Fraction as Fr
import itertools, math
exec(open('field_exact.py').read().split('A=Fr(100)')[0])
for n,D,As in ((3,Fr(50),(1,Fr(3,2),2,Fr(5,2),3,4)),(4,Fr(55),(1,Fr(3,2),2,Fr(5,2),3,Fr(7,2),4,6)),(5,Fr(20),(1,Fr(3,2),Fr(9,5),2,Fr(5,2),3,4)) if False else (4,Fr(20),(1,Fr(3,2),2,Fr(5,2),3,4))):
    print("K",n,"H=%.4f"%(math.log(D)/2))
    for a in As:
        a=Fr(a);lo,hi=bracket(n,{e:a for e in itertools.combinations(range(n),2)},[D]*n);print("   J=%.4f exp(2J)=%s gap in (%.9f, %.9f)"%(math.log(a)/2,a,lo,hi))
