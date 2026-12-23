# exact (Fraction) check of every step of the proof, n up to 7, only q2>=...>=qn required (q1 arbitrary)
import sys; sys.path.insert(0,'code')
from sec4lib import allU
from sec1 import shift
from fractions import Fraction as F
import random, time
rnd=random.Random(int(sys.argv[1])); t0=time.time(); c=0; strict=0; states=0
while time.time()-t0<50:
    n=rnd.randint(2,7); d=rnd.choice([3,10,100,10**6])
    if rnd.random()<.5: tail=[F(rnd.randint(1,d-1),d) for _ in range(n-1)]
    else:
        lv=[F(rnd.randint(1,d-1),d) for _ in range(rnd.randint(1,3))]; tail=[rnd.choice(lv) for _ in range(n-1)]
    q=[F(rnd.randint(1,d-1),d)]+sorted(tail,reverse=True)
    U,G,B,D=allU(q,F); c+=1
    # step 2: D_r(0) increasing, D_{r+1}-D_r >= (1-b_r({1}))/n
    for r in range(1,n): 
        assert D[r+1][0]-D[r][0] >= (1-B[r][1])/n
    assert D[n][0]==1
    rs=min(r for r in range(1,n+1) if D[r][0]>=0)
    for r in range(1,n+1):
        for H in range(1<<(r-1)):
            assert G[r][H] <= B[r-1][H]*G[r][0]     # step 3 inequality
            if r>=rs: assert D[r][H] >= B[r-1][H]*D[r][0] >= 0 ; states+=1
print("instances",c,"states",states,"all steps hold")
