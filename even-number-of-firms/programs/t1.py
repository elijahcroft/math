from core import *
import random, time
random.seed(1)
# test solver on random instances
for _ in range(300):
    n=random.randint(2,9); g=F(random.randint(1,60),random.randint(1,12))
    x=sorted(F(random.randint(0,30),30) for _ in range(n))
    L=solve(x,g); check(x,g,L)
# test best_reply against a fine grid
for _ in range(25):
    n=random.randint(2,6); g=F(random.randint(1,40),random.randint(1,8))
    rest=sorted(F(random.randint(0,20),20) for _ in range(n-1))
    v,y,bps=best_reply(rest,g)
    gv=max(share_at(rest,F(t,240),g) for t in range(241))
    assert gv<=v, (rest,g,v,gv)
    assert share_at(rest,y,g)==v
print('ok')
for n in (2,4,6,8):
    for g in (F(1),F(3),F(10),F(100)):
        t=time.time(); x=cand(n,g); L=solve(x,g); d=deviations(x,g)
        print(n,g,'max gain',float(max(d)[0]),[ (float(a),k,float(y)) for a,k,y in d[:n//2]], round(time.time()-t,2))
