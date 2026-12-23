import re, math, sys
vals = {}
for fn in ('log_b10.txt', 'log_b3.txt'):
    for line in open(fn):
        m_ = re.match(r"beta=([\d.]+) l1=0.2 m=(\d) N=(\d+) t=([\d.]+) rho=\S+ ln tau=([\d.]+)", line)
        if m_: vals[(float(m_[1]), int(m_[2]), int(m_[3]))] = (float(m_[5]), float(m_[4]))
WK = {(10.0, 1): 1.0454187603, (10.0, 2): 1.019488, (3.0, 1): 0.2859946521, (3.0, 2): 0.281268}
for beta in (10.0, 3.0):
    for m in (1, 2):
        Ns = sorted(N for (b, mm, N) in vals if b == beta and mm == m)
        print(f"beta={beta} m={m}  (WKB action {WK[(beta,m)]}, Clancy A {WK[(beta,1)]})")
        prev = None
        for N in Ns:
            lt, ts = vals[(beta, m, N)]
            s = ''
            if prev:
                sl = (lt-prev[1])/(N-prev[0]); slc = sl+0.5*math.log(N/prev[0])/(N-prev[0])
                s = f"  slope {sl:.6f}  slope with +0.5 ln N term {slc:.6f}"
            print(f"   N={N:3d} ln tau={lt:.9f} (sim time {ts:.1f}){s}")
            prev = (N, lt)
    Ns = sorted(N for (b, mm, N) in vals if b == beta and mm == 2 and (beta, 1, N) in vals)
    print("   ln tau(m=1) - ln tau(m=2):", [(N, round(vals[(beta,1,N)][0]-vals[(beta,2,N)][0], 6)) for N in Ns])
    d = [(vals[(beta,1,N)][0]-vals[(beta,2,N)][0]) for N in Ns]
    print("   increments per person:", [round((d[i+1]-d[i])/(Ns[i+1]-Ns[i]), 6) for i in range(len(Ns)-1)], " WKB A-S:", round(WK[(beta,1)]-WK[(beta,2)], 6))
