# negative controls for cert2.compare: must refuse false claims, must prove the reversed ones
from cert2 import compare
from fractions import Fraction as Q
from cover2 import MU
F=[(3,Q(3,8)),(5,Q(9,16)),(9,Q(1,16))]; D=[(0,Q(1,64)),(4,Q(27,32)),(8,Q(9,64))]
for nm,A,B,a,b in (('D>F at 1/2 (false)',D,F,Q(1,2),Q(1,2)),('F>D at 0.3 (false)',F,D,Q(3,10),Q(3,10)),('D>F on [0.3,0.32] (true)',D,F,Q(3,10),Q(32,100)),('F>D on [0.3,0.5] (false)',F,D,Q(3,10),Q(1,2)),('F>D at 1/2 (true)',F,D,Q(1,2),Q(1,2))):
    ok,d,e,r=compare(A,B,a,b,80,MU); k=[1/(2*l/Q(9,2)) for l in (a,b)]
    print(nm,'->',ok,'E W midpoints %.7f %.7f'%tuple(float(x['cs'][len(x['cs'])//2]) for x in r),flush=True)
