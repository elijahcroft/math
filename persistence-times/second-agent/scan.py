import numpy as np, sys, warnings
warnings.filterwarnings('ignore')
from wkb import Model, solve
beta=float(sys.argv[1]); T=float(sys.argv[2]); M=int(sys.argv[3]); m=int(sys.argv[4])
for l1 in [float(a) for a in sys.argv[5:]]:
    mod = Model(beta,1.0,[0.5,0.5],[l1,2-l1],m)
    A,D = mod.A_clancy()
    r = solve(mod,T=T,M=M,verbose=False)
    print(f"beta={beta} m={m} lam=({l1},{2-l1}): A={A:.8f} S={r['S1']:.8f} S-A={r['S1']-A:+.3e} res={r['res']:.1e}", flush=True)
