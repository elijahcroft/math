import numpy as np, sys, warnings
warnings.filterwarnings('ignore')
from wkb import Model, solve
cases = [(10,1.0,2,12,300),(10,0.2,2,12,300),(10,0.2,2,12,600),(10,0.2,3,12,300),(3,0.2,1,25,500),(3,0.2,2,25,250),(3,0.2,2,25,500),(3,1.0,2,25,500),(10,0.6,2,12,300),(3,0.6,2,25,500)]
if len(sys.argv)>1: cases=[cases[int(a)] for a in sys.argv[1:]]
for beta,l1,m,T,M in cases:
    mod = Model(beta,1.0,[0.5,0.5],[l1,2-l1],m)
    A,D = mod.A_clancy()
    r = solve(mod,T=T,M=M,verbose=False)
    print(f"beta={beta} lam=({l1},{2-l1}) m={m} T={T} M={M}: A={A:.10f} S1={r['S1']:.10f} S2={r['S2']:.10f} S-A={r['S1']-A:+.3e} res={r['res']:.1e} mu={r['mu']:.1e} ends={r['endL']:.1e},{r['endR']:.1e}", flush=True)
    np.save(f'path_b{beta}_l{l1}_m{m}_M{M}.npy', np.column_stack([r['t'], r['z']]))
