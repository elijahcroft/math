# formulas quoted in note.md: explicit x and multipliers in the 6-winner/4-loser and 11-winner/3-loser examples
from fractions import Fraction as Q
import verify1 as V1
from check_new import La,Lb,fs
def run(w,wb,L,b0,x,lam):
    b=[b0]+[Q(t) for t in wb]; bundles=[fs([j]) for j in range(w)]+[fs(S) for S,_ in L]
    V1.check(bundles,b+[Q(r) for _,r in L],fs(range(w)),{j:b[j]-x[j] for j in range(w)},{fs(S):l for S,l in lam.items()},{})
for i in range(0,9):
    t=Q(i,8)
    run(6,[10]*5,La,10-t,[1+t/11]+[3-4*t/11]*3+[8-6*t/11]*2,{(0,1,2,3):7-7*t/11,(0,4,5):2-5*t/11})
    run(11,[7]*6+[5]*4,Lb,7-t,[1+t/23]+[2-8*t/23]*6+[1+6*t/23]*4,{(0,1,2,3):1-9*t/23,(0,4,5,6):1-9*t/23,tuple(range(11)):4-6*t/23})
print("explicit formulas in the note hold for t=0,1/8,...,1")
