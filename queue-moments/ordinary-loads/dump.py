# writes a point certificate (integers) for verify2.js :  h(v<=M nodes), beta, c   all / 2^40
import json,sys
from fractions import Fraction as Q
import pois
def dump(name,at,w,lam,M,bits=40):
    r=pois.solve(at,w,lam,M); s=2.0**bits
    json.dump(dict(name=name,at=at,w=[[x.numerator,x.denominator] for x in w],lam=[lam.numerator,lam.denominator],M=M,bits=bits,P=4,nodes=[[0,1],[1,6],[1,2],[5,6],[1,1]],
      H=[[str(int(round(x*s))) for x in row] for row in r['H']],beta=[str(int(round(x*s))) for x in r['beta']],c=str(int(round(r['c']*s)))),open('cert_%s.json'%name,'w'))
if __name__=='__main__':
    dump('F_half',[3,5,9],[Q(3,8),Q(9,16),Q(1,16)],Q(2,9),80); dump('D_half',[0,4,8],[Q(1,64),Q(27,32),Q(9,64)],Q(2,9),80)
