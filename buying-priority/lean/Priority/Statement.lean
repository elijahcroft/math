import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Buying priority in a queue: the statements

One server, waiting room without limit. There are `N` classes of customers. Every customer buys, once and
for all, a rate `b > 0` and pays `b` for it. While a customer waits, his or her priority grows at the rate
bought: priority = rate × time waited so far. The server always takes the waiting customer with the highest
priority next.

The mean waiting time of a customer who buys rate `a`, when everybody in class `k` buys `b k`, is given by a
well-known recursive formula (Kleinrock). The formula is taken from queueing theory, not proved here; see `IsWait`.
-/

namespace Priority

open Finset

/-- The data of the queue. -/
structure Queue (N : ℕ) where
  /-- `load i`: the fraction of time the server spends on class `i` (written `r_i` in the text). -/
  load : Fin N → ℝ
  /-- `cost i`: what one unit of waiting time costs a customer of class `i` (written `C_i`). -/
  cost : Fin N → ℝ
  /-- The mean remaining service time that a new customer finds (written `W₀`). -/
  W0 : ℝ
  load_pos : ∀ i, 0 < load i
  /-- The server can keep up with the work. -/
  load_lt_one : ∑ i, load i < 1
  cost_pos : ∀ i, 0 < cost i
  W0_pos : 0 < W0

variable {N : ℕ}

/-- `L(t) = 1 - ∑_{k : b_k > t} r_k (1 - t / b_k)`, the denominator in the formula for the mean wait. -/
noncomputable def L (Q : Queue N) (b : Fin N → ℝ) (t : ℝ) : ℝ :=
  1 - ∑ k with t < b k, Q.load k * (1 - t / b k)

/-- **The mean wait.** Everybody in class `k` buys the rate `b k`. `IsWait Q b W` says: `W a` is the mean wait of
a customer who buys rate `a`, for every `a > 0`, that is

`W(a) = ( W₀ / (1 - ∑ r_k) - ∑_{b_k < a} r_k W(b_k) (1 - b_k / a) ) / ( 1 - ∑_{b_k > a} r_k (1 - a / b_k) )`.

The unknown `W` occurs on both sides. `wait_exists_unique` below says that there is exactly one solution. -/
def IsWait (Q : Queue N) (b : Fin N → ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ a, 0 < a →
    W a = (Q.W0 / (1 - ∑ k, Q.load k) - ∑ k with b k < a, Q.load k * W (b k) * (1 - b k / a)) /
      (1 - ∑ k with a < b k, Q.load k * (1 - a / b k))

/-- **Equilibrium (stable outcome).** Everybody in class `i` buys the rate `b i > 0`, and nobody can lower
`cost × mean wait + price` by buying another rate `a > 0` instead. -/
def IsEquilibrium (Q : Queue N) (b : Fin N → ℝ) : Prop :=
  (∀ i, 0 < b i) ∧
    ∃ W, IsWait Q b W ∧ ∀ i a, 0 < a → Q.cost i * W (b i) + b i ≤ Q.cost i * W a + a

/-- For given rates the formula for the mean wait has exactly one solution (on rates `a > 0`). -/
def WaitExistsUnique : Prop :=
  ∀ (N : ℕ) (Q : Queue N) (b : Fin N → ℝ), (∀ i, 0 < b i) →
    (∃ W, IsWait Q b W) ∧ ∀ W W', IsWait Q b W → IsWait Q b W' → ∀ a, 0 < a → W a = W' a

/-- **The closed form** `W(a) = (W₀ / a) ∫₀ᵃ dt / L(t)²`, written without an integral sign:
* `a W(a)` tends to `0` for `a → 0`, and its derivative at every `a > 0` is `W₀ / L(a)²`;
* explicitly, on every stretch from `u` to `t` without a rate `b k` strictly inside,
  `t W(t) - u W(u) = W₀ (t - u) / (L(u) L(t))`, and `t W(t) = W₀ t / ((1 - ∑ r_k) L(t))` on the first stretch.
Adding up the stretches gives `W` as a piecewise rational function. -/
def ClosedForm : Prop :=
  ∀ (N : ℕ) (Q : Queue N) (b : Fin N → ℝ), (∀ i, 0 < b i) → ∀ W, IsWait Q b W →
    Filter.Tendsto (fun a => a * W a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    (∀ a, 0 < a → HasDerivAt (fun t => t * W t) (Q.W0 / L Q b a ^ 2) a) ∧
    (∀ u t, 0 < u → u < t → (∀ k, ¬ (u < b k ∧ b k < t)) →
      t * W t - u * W u = Q.W0 * (t - u) / (L Q b u * L Q b t)) ∧
    (∀ t, 0 < t → (∀ k, ¬ b k < t) → t * W t = Q.W0 * t / ((1 - ∑ k, Q.load k) * L Q b t))

/-- **Main theorem** (Conjecture 5.6 of Haviv and Ravner, with their existence result): if the waiting costs are
`C_1 < C_2 < ... < C_N`, there is exactly one equilibrium. -/
def ExactlyOneEquilibrium : Prop :=
  ∀ (N : ℕ) (Q : Queue N), StrictMono Q.cost → ∃! b, IsEquilibrium Q b

/-- The same without any condition on the order of the waiting costs; some of them may be equal. -/
def ExactlyOneEquilibriumAnyCosts : Prop :=
  ∀ (N : ℕ) (Q : Queue N), ∃! b, IsEquilibrium Q b

/-- In an equilibrium a class with a higher waiting cost buys a higher rate, and equal costs give equal rates. -/
def EquilibriumOrdered : Prop :=
  ∀ (N : ℕ) (Q : Queue N) (b : Fin N → ℝ), IsEquilibrium Q b → ∀ i j, b i < b j ↔ Q.cost i < Q.cost j

/-- Buying nothing does not pay either: `W₀ / (1 - ∑ r_k)²` is the mean wait of a customer with rate `0`
(everybody else goes first), the limit of `W(a)` for `a → 0`. -/
def NothingIsNotBetter : Prop :=
  ∀ (N : ℕ) (Q : Queue N) (b : Fin N → ℝ), IsEquilibrium Q b → ∀ W, IsWait Q b W →
    Filter.Tendsto W (nhdsWithin 0 (Set.Ioi 0)) (nhds (Q.W0 / (1 - ∑ k, Q.load k) ^ 2)) ∧
    ∀ i, Q.cost i * W (b i) + b i ≤ Q.cost i * (Q.W0 / (1 - ∑ k, Q.load k) ^ 2)

/-! ## The second theorem: buying weight in a shared processor, one class of jobs

All jobs in the system are served at the same time, each at a speed proportional to its weight. Jobs have
exponential sizes with mean 1, the load is `ρ`. A job may buy any weight `x > 0` at the price `P x ^ α`. -/

/-- The mean time in the system of one job with weight `t` when all other jobs have weight `1`. (Taken from the
literature, not proved here; `Examples.V_balance` checks it against the usual linear equation.) -/
noncomputable def V (ρ t : ℝ) : ℝ := (t * (1 - ρ) + 1) / ((1 - ρ) * (1 - ρ + t))

/-- **Symmetric equilibrium.** All jobs buy the weight `w > 0`, and no job can lower `cost × mean time + price` by
buying another weight `x > 0` instead. Only ratios of weights matter, so its mean time is then `V ρ (x / w)`. -/
def IsSymmetricEquilibrium (ρ c P α w : ℝ) : Prop :=
  0 < w ∧ ∀ x, 0 < x → c * V ρ (w / w) + P * w ^ α ≤ c * V ρ (x / w) + P * x ^ α

/-- A symmetric equilibrium exists if and only if `α ≥ (1 - ρ) / (2 - ρ)`. -/
def OneClassTheorem : Prop :=
  ∀ ρ c P α : ℝ, 0 < ρ → ρ < 1 → 0 < c → 0 < P →
    ((∃ w, IsSymmetricEquilibrium ρ c P α w) ↔ (1 - ρ) / (2 - ρ) ≤ α)

end Priority
