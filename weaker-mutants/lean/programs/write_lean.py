# writes the polynomials of four_solution.py as Lean definitions
from four_solution import *
def lean(p):
    t=[]
    for (e,),c in p.terms():
        t.append(f"{c}" if e==0 else (f"{c} * r" if e==1 else f"{c} * r ^ {e}"))
    out='';line='  '
    for i,x in enumerate(t):
        x=('+ ' if i else '')+x
        if len(line)+len(x)>112: out+=line.rstrip()+'\n';line='    '
        line+=x+' '
    return out+line.rstrip()
for s in states:
    if s==(0,0,0): continue
    n='den' if s==(2,1,1) else 'p%d%d%d'%s
    print(f"def {n} (r : ℝ) : ℝ :=\n{lean(P[s])}\n")
