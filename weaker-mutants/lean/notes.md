# Working notes (mutant_lean)
- Set-up copied from hiring_lean (check.ps1, Lean 4.37.1). Check one file: `check.ps1 -Only Name` (one name per call).
- Statement, Solution (existence through the limit, uniqueness through the maximum principle), Four (exact solution
  for every r on all 16 sets, Theorems A and B, exact number at r = 1/10000): all pass.
- programs/four_solution.py computes the polynomials (sympy), programs/write_lean.py prints them for Lean.
- Clusters (Theorem C) passes. How it goes (Clusters): places V x Fin k, weights (e w_ij + (1-e) [i=j]) / k, then 1 - T = e (1 - T_j).
  Take e_n -> 0, a convergent subsequence of the solutions (compactness), limit g. g solves the equations at e = 0, so inside one mixed
  cluster g is linear in phi(m) = (1 - s^m)/(1 - s^k), s = 1/r. The equation at a union of full clusters, divided by e, passes to the
  limit and says: S -> g(S x all) solves the equations of w with fitness r^k. Uniqueness, then gap/e -> k phi(1) gap(w, r^k) < 0.
- Theorem D (Neutral): pi with sum_y w_vy pi_y = T_v pi_v from a zero determinant; f(A) = sum of pi over A; log inequality.
- Neutral (Theorem D), well_mixed (Moran's formula as a check of the definitions), Audit pass. First part finished except README and the clean-copy check. Next: ../search_lean.
- README written. Full check from a clean copy passed for both folders (check_output.txt). Nothing left to do; sources not changed since.
