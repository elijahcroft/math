# Buying priority in a queue: the Lean proof (23 December 2026)

## In plain words
People wait in line for one server. On arrival each person buys a number b, the "rate", and pays b for it. While you wait, your priority grows
like b x (time waited so far), and the server always takes the person with the highest priority next. So a bigger b means a shorter wait. There are
N kinds of people (classes). Class i brings a fixed share r_i of the server's work, and one unit of waiting time costs a person of class i the
amount C_i. Everybody wants (C_i x mean wait + price paid) as small as possible.

A **stable outcome** (equilibrium) is a list b_1, ..., b_N of rates, one per class, such that nobody gains by buying a different rate while all
others keep theirs. Haviv and Ravner showed that one exists and conjectured that there is only one (arXiv:1510.03575, Conjecture 5.6).
**Lean has checked: there is exactly one, for every number of classes.** The existence part is proved here again from scratch.

## What is proved (definitions and statements: Priority/Statement.lean)
| Name | Statement |
|---|---|
| `exactly_one_equilibrium` | all N, all loads r_i > 0 with sum < 1, all costs 0 < C_1 < ... < C_N, all W0 > 0: exactly one equilibrium b |
| `exactly_one_equilibrium_any_costs` | the same without any order of the costs; some may be equal |
| `equilibrium_ordered` | in the equilibrium, b_i < b_j exactly when C_i < C_j |
| `wait_exists_unique` | the recursive formula for the mean wait W has exactly one solution for given rates |
| `closed_form` | from the recursion: a W(a) tends to 0 at 0 and has derivative W0/L(a)^2, that is W(a) = (W0/a) x integral from 0 to a of dt/L(t)^2; and the explicit rational form: t W(t) - u W(u) = W0 (t-u)/(L(u) L(t)) if no b_k lies strictly between u and t |
| `nothing_is_not_better` | buying nothing (rate 0, mean wait W0/(1-sum r)^2, the limit of W) is not better either |
| `one_class` | second theorem: jobs of one class buy weight x at price P x^alpha in a shared processor with load rho; an outcome in which all buy the same weight and nobody wants to change exists if and only if alpha >= (1-rho)/(2-rho). Every real alpha is allowed |
| `Examples.single` | N = 1: the equilibrium is b = r C W0/(1-r) |
| `Examples.pair_equilibrium` | loads 1/4, 1/4, costs 49/48, 14/5, W0 = 1: the equilibrium is b = (1, 2) |
| `Examples.no_equilibrium` | rho = 1/2, alpha = 1/4, P = c = 1: none |

L(t) = 1 - (sum over b_k > t of r_k (1 - t/b_k)), the denominator in the formula for the wait.

## Taken from the literature, not proved in Lean
- The formula for the mean wait (`IsWait`; Kleinrock) and, for the second theorem, the formula V for the mean time in a shared processor.
  `Examples.V_balance` checks that V solves the usual linear equation (that equation is quoted from memory).
- That all customers of a class buy the same rate is part of the definition of equilibrium here. Equal costs are allowed, so a class split into
  finitely many groups with different positive rates is covered as well: read the groups as classes; `equilibrium_ordered` then says that they buy
  the same rate. General random choices of the rate are excluded in the paper (Lemma 2.2), not here.

## Not covered
- Rates b_i = 0 for a whole class. - A formula for the equilibrium. - Two classes in the shared processor. - Whether the result is new.
- The integral sign: the compiled Mathlib on this machine has no integration theory, so `closed_form` states the derivative and the value at 0,
  which determine W, and the explicit rational form.

## Where the Lean proof differs from the written one
Write M(t) = -W'(t)/W0. In both proofs M is decreasing and the equilibrium is given by M(b_i) = 1/(C_i W0).
- *Uniqueness* (Unique.lean). No inverse function of L and no differential inequality. Take two equilibria b, d, the first slope of L_b at least that of
  L_d. By induction over the classes from the lowest cost, class i sits in d at a level L_d(d_i) <= L_b(b_i): pick w with L_d(w) = L_b(b_i), put
  lam = w/b_i. **Comparison lemma** (`compare`): L_b(u) <= L_d(lam u) for all u <= b_i. It is a statement about finite sums. Near u = 0 it gives lam >= 1;
  adding up 1/L^2 gives w M_d(w) <= b_i M_b(b_i), hence w >= d_i. For the top class also w <= d_top, so lam = 1, and then L_b = L_d and b = d.
- *Existence* (Shooting.lean). Choose the first slope s, let the line run until M has fallen to the value for class 1, lower the slope by r_1/b_1, and so on;
  never below 0. The corners depend continuously on s, and by the intermediate value theorem some s is used up exactly.
- *Second theorem* (OneClass.lean). At the threshold the needed inequality is the weighted arithmetic-geometric mean inequality; Bernoulli's inequality
  covers larger alpha.
No error was found in the written proof.

## Files
Statement; Shape (concave profiles, M decreasing); Wait (formula for the wait); FirstOrder; Unique; Shooting; Main; OneClass; Examples; Audit.
notes.md: working notes.

## Check again
    powershell -ExecutionPolicy Bypass -File check.ps1
Lean 4.37.1 and the compiled Mathlib in %USERPROFILE%\lean\laplacian-energy (only read); one file at a time, cap 3000 MB, waits for 2.2 GB of free
memory and for other Lean programs; then forbidden words, axioms (only propext, Classical.choice, Quot.sound), and leanchecker on every file.
Output of the last run from a clean copy: check_output.txt.
