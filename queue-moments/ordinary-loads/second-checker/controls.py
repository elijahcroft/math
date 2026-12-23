"""Controls for check.py / cover.py: false claims must be refused; tampered certificates must not help."""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import json, sys, copy
from fractions import Fraction as Fr
import cover, check, gen
from pairs import PAIRS
which = sys.argv[1]
if which == 'swap':      # true: F > D on [50%,52%].  Claim D > F must be refused.
    print('claim E[W_D*] > E[W_F] on [0.50,0.52] (false):'); cover.run('4s', 6, 60, Fr(1, 2), Fr(13, 25), swap=True, save=False)
if which == 'below':     # below the crossing (about 39.8%) the truth is D > F
    print('claim F > D* on [0.37,0.39] (false):'); cover.run('4s', 6, 60, Fr(37, 100), Fr(39, 100), weights=True, save=False)
if which == 'below2':
    print('claim D* > F on [0.37,0.39] (true):'); cover.run('4s', 6, 60, Fr(37, 100), Fr(39, 100), weights=True, swap=True, save=False)
if which == 'straddle':  # the sign changes inside: neither claim may be proved
    print('claim F > D* on [0.39,0.405] (false on part):'); cover.run('4s', 6, 60, Fr(39, 100), Fr(81, 200), weights=True, save=False)
if which == 'straddle2':
    print('claim D* > F on [0.39,0.405] (false on part):'); cover.run('4s', 6, 60, Fr(39, 100), Fr(81, 200), weights=True, swap=True, save=False)
if which == 'ctl':       # {4,5} has the same mean and far smaller variance: its wait is smaller
    print('claim {4,5} > D* on [0.6,0.62] (false):'); cover.run('ctl', 6, 60, Fr(3, 5), Fr(31, 50), save=False)
if which == 'ctl2':
    print('claim D* > {4,5} on [0.6,0.62] (true):'); cover.run('ctl', 6, 60, Fr(3, 5), Fr(31, 50), swap=True, save=False)
if which == 'tamper':
    (a, b) = PAIRS['4s']; m1 = Fr(9, 2)
    cF = gen.make(*a, 6, 60, m1 / (2 * Fr(13, 25)), m1 / (2 * Fr(1, 2)))
    cD = gen.make(*b, 6, 60, m1 / (2 * Fr(13, 25)), m1 / (2 * Fr(1, 2)))
    print('honest:'); ok, i0 = check.compare(cF, cD)
    # (1) claim a larger E[W_D] by raising C_D: the residual must absorb it exactly
    t = copy.deepcopy(cD); t['C'][0] += int(0.01 * 2 ** t['K'])
    print('C_D raised by 0.01 (enclosure of E[W_D] must not move, verdict must not change):'); ok1, i1 = check.compare(cF, t)
    print('   E[W_D] enclosures', i0['EW_D_mid'], i1['EW_D_mid'])
    # (2) lower C_F so that F "looks" smaller, try to prove D > F
    t = copy.deepcopy(cF); t['C'][0] -= int(0.01 * 2 ** t['K'])
    print('C_F lowered by 0.01, claim D > F (must be refused):'); check.compare(cD, t)
    # (3) spoil one nodal value of F
    t = copy.deepcopy(cF); t['U'][37][11][0] += int(0.01 * 2 ** t['K'])
    print('one nodal value of F moved by 0.01 (bounds must widen; F > D may fail, D > F must fail):'); check.compare(t, cD); check.compare(cD, t)
    # (4) spoil beta of the tail
    t = copy.deepcopy(cF); t['beta'][1][0] += int(0.01 * 2 ** t['K'])
    print('beta of F moved by 0.01:'); check.compare(t, cD); check.compare(cD, t)
