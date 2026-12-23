# adaptive cover of a load interval [a,b] by exact certificates; usage: cover.py pts a b M step0 out
import sys,time,json
from fractions import Fraction as Q
from cert2 import compare
from clean import pair
MU=(Q(-19,20),Q(-3,5),Q(0),Q(3,5),Q(19,20))
def main(pts,a,b,M,step,out):
    F,D=pair(pts); n=len(pts)-2; x=a; log=[]
    if n%2: F,D=D,F                      # odd n: the principal representation is claimed to be the minimum; prove it is LARGER than F
    F=[(z,p) for z,p in F]; t0=time.time()
    while x<b:
        y=min(b,(x*(1+step)).limit_denominator(10000)); t=time.time()
        ok,dm,er,r=compare(F,D,x,y,M,MU)
        print(pts,'load [%s,%s]=[%.4f,%.4f]'%(x,y,x,y),'PROVED' if ok else 'fail','diff %.3e err %.3e'%(dm,er),r[0]['rep'],r[1]['rep'],round(time.time()-t,1),'s',flush=True)
        if ok: log.append([str(x),str(y)]); json.dump(dict(pts=pts,M=M,done=log),open(out,'w')); x=y; step=step*Q(5,4) if er<dm/3 else step
        else:
            step/=2
            if step<Q(1,2000): print('STOP at',float(x)); return
        step=step.limit_denominator(100000)
    print('COVERED',pts,float(a),float(b),'pieces',len(log),round(time.time()-t0),'s',flush=True)
if __name__=='__main__':
    main(tuple(int(z) for z in sys.argv[1].split(',')),Q(sys.argv[2]),Q(sys.argv[3]),int(sys.argv[4]),Q(sys.argv[5]),sys.argv[6])
