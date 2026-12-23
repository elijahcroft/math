import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Hiring the best when offers may be refused: the statement

`n` applicants come one after the other, in random order; all `n!` orders are equally likely.
Person `i : Fin n` is the `(i + 1)`-th best, so person `0` is the best of all.
If person `i` gets an offer, he or she refuses with probability `q i`, independently of
everything else. Nobody can be called back. We win if the best of all accepts an offer.

After each interview we only know how the present applicant compares with those seen before.
-/

namespace Hiring

open Finset

/-- An order of arrival: `σ t` is the person who comes at time `t` (times are `0, 1, ..., n - 1`). -/
abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

/-- How many of the applicants seen before time `t` are better than the one who comes at time `t`.
So `0` means: the best so far. This is what we learn in the interview. -/
def relRank {n : ℕ} (σ : Order n) (t : Fin n) : ℕ := #{s : Fin n | s < t ∧ σ s < σ t}

/-- Our notebook, first applicant first: for each earlier applicant the relative rank on arrival, and
whether he or she got an offer. (If the search still goes on, every offer made was refused.) -/
abbrev Notes := List (ℕ × Bool)

/-- A policy looks at the notebook and at the relative rank of the present applicant and says
whether to make an offer (`true`) or not. Any function is allowed; in particular offers to applicants
who are not the best so far, and use of who has refused before. The time is the length of the notebook. -/
abbrev Policy := Notes → ℕ → Bool

/-- `chance q π σ later notes` is the chance that we still hire the best (person `0`) if the applicants
at the times in the list `later` are still to come, in the order `σ`, and the notebook is `notes`.
* Nobody left: chance `0`.
* No offer to the present applicant `σ t`: go on.
* Offer: with probability `1 - q (σ t)` it is accepted, and then we have won if `σ t` is the best
  of all, and lost if not; with probability `q (σ t)` it is refused, and we go on. -/
noncomputable def chance {n : ℕ} (q : Fin n → ℝ) (π : Policy) (σ : Order n) :
    List (Fin n) → Notes → ℝ
  | [], _ => 0
  | t :: later, notes =>
      if π notes (relRank σ t) = true then
        (1 - q (σ t)) * (if (σ t : ℕ) = 0 then 1 else 0)
          + q (σ t) * chance q π σ later (notes ++ [(relRank σ t, true)])
      else chance q π σ later (notes ++ [(relRank σ t, false)])

/-- The success chance of a policy: the average over all `n!` orders of arrival, starting at time `0`
with an empty notebook. (`List.finRange n` is the list of all times `0, 1, ..., n - 1`.) -/
noncomputable def success {n : ℕ} (q : Fin n → ℝ) (π : Policy) : ℝ :=
  (∑ σ : Order n, chance q π σ (List.finRange n) []) / (n.factorial : ℝ)

/-- The threshold rule `r`: let the first `r - 1` applicants pass, then make an offer to everybody who
is the best so far, until one accepts. (The present applicant is number `notes.length + 1`.) -/
def threshold (r : ℕ) : Policy := fun notes j => decide (r ≤ notes.length + 1 ∧ j = 0)

/-- **Main theorem.** Let `q` be probabilities with `q_2 ≥ q_3 ≥ ... ≥ q_n` (`q_1`, the one of the best
person, is arbitrary). Then there is a threshold `r` between `1` and `n` such that no policy whatever
has a larger success chance than the threshold rule `r`. -/
def MainTheorem : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ q : Fin n → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
    (∀ i j : Fin n, 1 ≤ (i : ℕ) → i ≤ j → q j ≤ q i) →
    ∃ r, 1 ≤ r ∧ r ≤ n ∧ ∀ π : Policy, success q π ≤ success q (threshold r)

/-! ## Policies that may toss coins -/

/-- A policy that may toss a (biased) coin at every step: it names the probability of an offer. -/
abbrev CoinPolicy := Notes → ℕ → ℝ

/-- The same recursion as `chance`, with an offer made with probability `p notes (relative rank)`. -/
noncomputable def coinChance {n : ℕ} (q : Fin n → ℝ) (p : CoinPolicy) (σ : Order n) :
    List (Fin n) → Notes → ℝ
  | [], _ => 0
  | t :: later, notes =>
      p notes (relRank σ t) *
          ((1 - q (σ t)) * (if (σ t : ℕ) = 0 then 1 else 0)
            + q (σ t) * coinChance q p σ later (notes ++ [(relRank σ t, true)]))
        + (1 - p notes (relRank σ t)) * coinChance q p σ later (notes ++ [(relRank σ t, false)])

noncomputable def coinSuccess {n : ℕ} (q : Fin n → ℝ) (p : CoinPolicy) : ℝ :=
  (∑ σ : Order n, coinChance q p σ (List.finRange n) []) / (n.factorial : ℝ)

/-- Coins do not help either: the same threshold rule is at least as good as every policy that tosses
coins. -/
def CoinTheorem : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ q : Fin n → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
    (∀ i j : Fin n, 1 ≤ (i : ℕ) → i ≤ j → q j ≤ q i) →
    ∃ r, 1 ≤ r ∧ r ≤ n ∧ (∀ π : Policy, success q π ≤ success q (threshold r)) ∧
      ∀ p : CoinPolicy, (∀ notes j, 0 ≤ p notes j ∧ p notes j ≤ 1) →
        coinSuccess q p ≤ success q (threshold r)

/-! ## The recursion `chance` is a probability, and the notebook loses nothing -/

/-- One complete run. `d i = true` means that person `i` would refuse an offer. The run follows the
policy; it ends with `true` if the best of all is hired. -/
def wins {n : ℕ} (π : Policy) (σ : Order n) (d : Fin n → Bool) : List (Fin n) → Notes → Bool
  | [], _ => false
  | t :: later, notes =>
      if π notes (relRank σ t) = true then
        if d (σ t) = true then wins π σ d later (notes ++ [(relRank σ t, true)])
        else decide ((σ t : ℕ) = 0)
      else wins π σ d later (notes ++ [(relRank σ t, false)])

/-- The probability that exactly the persons with `d i = true` would refuse (independent persons). -/
noncomputable def weight {n : ℕ} (q : Fin n → ℝ) (d : Fin n → Bool) : ℝ :=
  ∏ i, if d i = true then q i else 1 - q i

/-- `success` is the probability of a win if the order is uniform and the persons decide independently:
a sum over all orders `σ` and all refusal patterns `d`. The weights `weight q d` sum to 1. -/
def SuccessIsProbability : Prop :=
  ∀ (n : ℕ) (q : Fin n → ℝ) (π : Policy),
    success q π = ∑ σ : Order n, ∑ d : Fin n → Bool,
      1 / (n.factorial : ℝ) * weight q d * (if wins π σ d (List.finRange n) [] = true then 1 else 0)
    ∧ ∑ d : Fin n → Bool, weight q d = 1

/-- The notebook loses nothing: if two orders give the same relative ranks up to time `m`, then they
agree in every comparison between two applicants seen up to then. -/
def NotesAreEnough : Prop :=
  ∀ (n m : ℕ) (σ τ : Order n), (∀ t : Fin n, (t : ℕ) < m → relRank σ t = relRank τ t) →
    ∀ s t : Fin n, (s : ℕ) < m → (t : ℕ) < m → (σ s < σ t ↔ τ s < τ t)

end Hiring
