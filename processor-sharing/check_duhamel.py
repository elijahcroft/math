# Finite-difference (Duhamel) identity of proof.md, Lemma 4 + Lemma 5, with DIFFERENT speeds for past and future:
#   F(s') - F(s) = (s'_b - s_b) * int_0^x  lam_b * E_pi[ M g~^{s'}_u g^{s}_{x-u} ] * ( -(w~^{s'}_u - 1)(w^{s}_{x-u} - 1) ) du
# for f(t) = exp(theta t), two classes with exponential(mu) sizes; class a at speed 1, class b at speed s resp. s'.
import numpy as np
from check_identity import expm
from check_classspeed import build
def run(lam_a, lam_b, mu, s0, s1, x, theta, Nmax, nq=60):
    st, idx, Q0, Qb, M, pi = build(lam_a, lam_b, mu, s0, Nmax)
    _, _, Q1, _, _, _ = build(lam_a, lam_b, mu, s1, Nmax)
    A0, A1 = Q0 + theta*np.diag(M), Q1 + theta*np.diag(M)
    one = np.ones(len(st)); h = x/nq
    F0 = pi @ expm(x*A0) @ one; F1 = pi @ expm(x*A1) @ one
    S0, S1 = expm(h*A0), expm(h*A1)
    G = [one]; L = [pi.copy()]; G1 = [one]
    for i in range(nq):
        G.append(S0 @ G[-1]); L.append(L[-1] @ S1); G1.append(S1 @ G1[-1])
    z, eb = idx[(0, 0)], idx[(0, 1)]
    vals = []
    for i in range(nq+1):
        wpast = G1[i][eb]/G1[i][z]; wfut = G[nq-i][eb]/G[nq-i][z]
        vals.append(-lam_b*(L[i] @ (M*G[nq-i]))*(wpast-1)*(wfut-1))
    integ = (vals[0] + vals[-1] + 4*sum(vals[1:-1:2]) + 2*sum(vals[2:-1:2]))*h/3
    print("s=%g -> s'=%g theta=%g:  F(s')-F(s) = %.10e   (s'-s)*integral = %.10e" % (s0, s1, theta, F1-F0, (s1-s0)*integ))
if __name__ == "__main__":
    run(0.3, 0.4, 1.0, 0.0, 1.0, 1.7, -0.6, 44)
    run(0.3, 0.4, 1.0, 0.5, 3.0, 1.7, -0.6, 44)
    run(0.3, 0.3, 1.0, 0.0, 1.0, 1.2, 0.1, 50)
