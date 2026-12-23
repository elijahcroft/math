# Bold play when prices rise: the Lean proof (23 December 2026)

Mathematics about a gambling model, not gambling advice. Written proof followed: ../exact-rule.md, with the changes listed below.

## In plain words
A player wants to own the price of one thing. A won bet of stake s brings r*s, a lost one costs s; the chance to win is w. After every bet
the price grows by the factor 1 + a. *Bold play* stakes everything, or just as much as is needed to reach the goal with one win.
Question: when does no other plan reach the goal with a larger chance, whatever the starting fortune? Answer: one number decides.
V is the success chance of bold play, p = (1+a)/(1+r). Bold play is best exactly when (1-w) V(p^k/r) >= w^(k+1), for any k with p^k < r.

## What is proved (definitions and statements: BoldPlay/Statement.lean; proofs collected in BoldPlay/Main.lean)
All for 0 < a < r, 0 < w <= 1/(1+r) (casino fair or unfavourable). No theorem of others is assumed.

| Name | Statement |
|---|---|
| `main_theorem` | for every k with p^k < r: optimal iff w*w^k <= (1-w)*V(p^k/r). `exists_exponent`: such k exist |
| `fair_small` | w = 1/(1+r), r < 1: optimal iff r(1+r) <= 1+a |
| `fair_one` | r = 1, w = 1/2, 0 < a < 1: always optimal |
| `fair_large_never` | w = 1/(1+r), r > 1: never optimal |
| `small_chance` | r <= 1, w <= 1/2: always optimal (known 2005) |
| `high_inflation` | r <= 1, r(1+r) <= 1+a: optimal |
| `low_inflation` | r < 1, 1+a < r(1+r): optimal iff V((1-r)/r^2) >= w(2w-1)/(1-w)^2 |
| `large_gain` | r > 1: optimal iff V(1/r) >= w/(1-w) |
| `no_inflation` | a = 0, any r > 0, w <= 1/(1+r): optimal (Dubins-Savage 1965, cited in the written proof, proved here) |
| `test_of_optimal` | the "only if" half holds for every 0 < w < 1 |
| `same_question` | "optimal" by strategies = "optimal" by dynamic programming (`best`, supremum over stakes at each step) |
| `chance_is_probability` | the step-by-step `chance` is the sum over all 2^n result sequences of their product weights (Model.lean) |

Definitions: a strategy is any function (results so far, present fortune) -> stake; stakes are cut to the range 0..fortune. `chance n` = chance to
own at least 1 within n bets; `success` = supremum over n. "Optimal" = for all f in [0,1) and all strategies, success <= success of bold play.

## Not covered
- Strategies that toss extra coins; superfair casinos (except `test_of_optimal`); optimal plans where bold play fails; Section 5 (critical rates).
- That the limit over n is the probability of the event "ever" for infinitely many bets is the usual continuity of probability, not in Lean
  (the probability part of Mathlib is not compiled here). Whether the result is new is no question for Lean.

## Where the Lean proof is shorter than the written one
p0 = 1/(1+r), A = 1+a, L = (1-w)/w, C as in Section 1 (C(wu) = pC(u), C(1+Lx) = min(1/p, 1+rC(x))), D = C for a = 0.
1. **Contraction.** If a bounded defect that is <= K must be <= rho*K (rho < 1), it is <= 0. This replaces "after finitely many steps, then continuity".
2. **Base.** Everything about u^kappa follows from m^k + M^k <= x^k + y^k for m <= x,y <= M, m+M = x+y. T_0: m = v, M = u+Lv, x = u, y = v/w.
3. **D for w >= 1/2 (no citation).** Induction with S_n, A_n, T_n of Section 4, F = D_n, G = D_(n+1), p = p0, p(1+r) = 1:
   - R: S at (u, Lu) gives F(u)/p = F(u/w) <= F(u)+F(Lu), so rF(u) <= F(Lu).
   - E: G(1-Ll) <= 1-r+rF(1-l), 0 <= l <= 1. For l > w use F(w-wt) <= F(1-w-wt)+F(2w-1) and F(2w-1) <= 2p-1, which is A_n at (w,w).
   - G(1-L) = pG(1-L^2) <= p(1-r+rF(1-L)) <= p(1-r)(1+r) = 1-r.
   - A_(n+1) when both u,v < w: use it for (u/w, v/w), then for (s, 1-L), s = u/w+v/w-1. The number u+v-1 grows by the factor 1/w each time.
     The case u+v = 1 is S_(n+1).
4. **Section 3 without a sequence**, with the fixed points C and D themselves:
   - (U) C <= A D + a/r reproduces itself: C <= 1 and C <= AD+a/r+K give A(C-D) <= a+a/r+K, and p0(a+a/r) = a/r.
   - The claim of 3.3, C <= A D on [1,1/w], is (U) again: 1+rC(x) <= 1+a+rAD(x) = A D(1+Lx).
   - (S) from the test: if (1-K)C(u+v) <= C(u)+C(v) always, then the same with 2r/(1+r)*K. K = 1 is trivial and r < 1.
No gap was found in the written proof.

## Files
Statement; Value (one-step equations, optimal iff no single stake helps); OnlyIf (Section 2, fair case); Cost (contraction, sequence, limit, base);
Common (one step for S, A, T); Small (Section 4, w <= 1/2); Classic (point 3); Large (Section 3, w > 1/2); Inverse (V and C inverse); Main; Model; Examples; Audit.

## Check again
    powershell -ExecutionPolicy Bypass -File check.ps1
One file at a time, Lean 4.37.1 and the compiled Mathlib in a folder with a built copy (only read), cap 3000 MB, waits for 2.2 GB and for other
Lean programs; then forbidden words, axioms, leanchecker on every file. Output of the last full run: check_output.txt.
A numerical test (floating point) suggests that A_n is false for some w > 1/2 with a > 0, so Section 4 cannot simply be used there.
