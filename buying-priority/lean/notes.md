# Working notes: buying priority in Lean (23 December 2026)

Route (differs from the written proof: no inverse function T, no differential inequality):
- L(t) = 1 - sum_{b_k>t} r_k(1-t/b_k); f = 1/L^2; closed form W(a) = W0 * int_0^1 f(a v) dv = (W0/a) int_0^a f.
- Closed form from the recursion: two identities with zero right derivative,
  1/L(a) + sum (r_k/b_k) y(min a b_k) = 1/alpha   and   a/L(a) = y(a) - sum r_k y(min a b_k),  y(a) = int_0^a f. (a * first - second.)
- M(t) = (int_0^1 f(tv)dv - f(t))/t = -W'(t)/W0 is strictly decreasing for every concave increasing L (secants of the convex f).
- First-order condition: M(b_i) = 1/(C_i W0). So b is ordered as C (ties in C give ties in b; no need for distinct C).
- Uniqueness, b and d two equilibria with first slopes s_b >= s_d. By strong induction in the order of C: level L_d(d_k) <= L_b(b_k).
  Take w with L_d(w) = L_b(b_i), lam = w/b_i. COMPARISON LEMMA: L_d(lam u) >= L_b(u) for u <= b_i (finite sums, induction on classes below b_i).
  Near 0 this gives lam >= s_b/s_d >= 1; integrating, w M_d(w) <= b_i M_b(b_i), so M_d(w) <= M_b(b_i) = M_d(d_i), so w >= d_i, level claim.
  At the top class w <= d_top, so w = d_top, lam = 1, L_b <= L_d, s_b = s_d; by symmetry L_b = L_d, then M equal, then b = d.
- Existence: shooting on the first slope s with clamped slopes: G_{n+1}(t) = G_n(t) - min(r_n/b_n, sigma_n) (t-b_n)^+, b_n root of M_{G_n} = m_n.
  psi(s) = s - sum r_k/b_k(s) is continuous, <= 0 at s0 = alpha m_0 (alpha+r_0)^2, >= 0 at s1 = alpha m_0 (alpha+1)^2. A zero of psi has no active clamp.
- One class (second theorem): with k = 1-rho, reduces to (t^a - 1)/a >= (1+k)(t-1)/(k+t); Bernoulli reduces to a = k/(1+k), which is weighted AM-GM.

Status log:
- 09:00 The compiled Mathlib here has NO measure theory (no integrals). So the closed form is stated by derivative + stretch formula
  t W(t) - u W(u) = W0 (t-u)/(L(u)L(t)) (no b_k strictly between u and t). All integral arguments are done with right derivatives instead.
  From the recursion: on a stretch L = c + sg*a, a W(a) L(a)/W0 = p + q a, and q c - p sg = 1 on every stretch (induction).
- Statement, Shape (M strictly decreasing, area comparison), Wait (wait_exists_unique, closed_form): compile, no sorry.
- FirstOrder (queue_prof, first_order, of_first_order), Unique (compare, step, half, solves_unique, equilibrium_unique): written, see check.
- Unique compiles, no sorry: at most one equilibrium for general N, any costs. Next: Shooting (existence).
- Shooting: stage/next/corner recursion, continuity in s, exists_slope, shoot. Next: Main (existence for sorted costs, then any costs by sorting), OneClass, Examples, Audit.
- Main compiles: exactly_one_equilibrium (and any costs). Next: OneClass, Examples, Audit, README, clean check.
- All files compile, axioms fine. README written. Last: full check from the copy in clean/ -> check_output.txt.
- Full check from the clean copy (identical sources): all good, see check_output.txt. clean/ removed. Finished.
