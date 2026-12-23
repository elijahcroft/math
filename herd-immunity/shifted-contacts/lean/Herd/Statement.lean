import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Relation

/-!
# Contact shift during restrictions: definitions and statements

Source: L. Critcher, PhD thesis, University of Nottingham 2025, Section 6.2.1 and Conjecture 6.2
(with Sections 2.2 and 2.3.2 for the model). All households have the same size `n`.

This file contains definitions and statements only. The proofs are in the other files; the final
theorems, `core_theorem` and `conjecture_6_2`, are in `Herd/Main.lean`.

How to read the formulas: `#A` is the number of elements of `A`; `∑ v ∈ range (n + 1)` is the sum over
`v = 0, 1, ..., n`; `Fin n` is a set of `n` people; `V → Finset V` is the type of maps that give every
person a set of people; `∃!` means "there is exactly one".
-/

namespace Herd
open Finset

/-! ## The infectious period -/

/-- The law of the infectious period `T`: finitely many possible values `t ≥ 0`, each with a
probability, and `T` is not always 0. (`Herd/General.lean` treats all laws with a finite mean > 0.) -/
structure PeriodLaw where
  values : Finset ℝ
  prob : ℝ → ℝ
  value_nonneg : ∀ t ∈ values, 0 ≤ t
  prob_nonneg : ∀ t ∈ values, 0 ≤ prob t
  prob_sum : ∑ t ∈ values, prob t = 1
  not_always_zero : ∃ t ∈ values, 0 < t ∧ 0 < prob t

/-- The mean value of `f(T)`. -/
noncomputable def PeriodLaw.avg (T : PeriodLaw) (f : ℝ → ℝ) : ℝ := ∑ t ∈ T.values, T.prob t * f t

/-- The mean infectious period, `E[T]`. (The thesis takes the mean infectious period as the unit of
time, so that `E[T] = 1`. Here it can be any positive number.) -/
noncomputable def PeriodLaw.mean (T : PeriodLaw) : ℝ := T.avg fun t => t

/-! ## The epidemic inside one household -/

section Household
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The chance that `i`, who is infectious for a time `t`, makes contact with `j` in that time.
`loc` is the local infection rate. Nobody contacts himself. -/
noncomputable def contactProb (loc t : ℝ) (i j : V) : ℝ :=
  if i = j then 0 else 1 - Real.exp (-(loc * t))

/-- A contact pattern `G` says for every member `i` which set `G i` of members he contacts.
This is the chance of the pattern `G`: the members are independent of each other; for each `i` we
average over his infectious period `t`; given `t`, his contacts are independent. -/
noncomputable def graphProb (avg : (ℝ → ℝ) → ℝ) (loc : ℝ) (G : V → Finset V) : ℝ :=
  ∏ i, avg fun t => ∏ j, if j ∈ G i then contactProb loc t i j else 1 - contactProb loc t i j

open Classical in
/-- If the members in `A` are infected from outside, then in the end exactly those members have been
infected who can be reached from `A` along a chain of contacts (of length 0 or more). -/
noncomputable def infected (G : V → Finset V) (A : Finset V) : Finset V :=
  {j | ∃ i ∈ A, Relation.ReflTransGen (fun a b => b ∈ G a) i j}

end Household

section Quantities
variable (avg : (ℝ → ℝ) → ℝ)

/-- `μ_k`: the mean number of members infected in a household of `k` (all of them susceptible) after
one member, chosen uniformly at random, has been infected; `loc` is the local rate. (`μ_0 = 0`.) -/
noncomputable def mu (loc : ℝ) (k : ℕ) : ℝ :=
  ∑ G : Fin k → Finset (Fin k), graphProb avg loc G * ((∑ i, (#(infected G {i}) : ℝ)) / k)

/-- `P_v`: the chance that exactly `v` members of a household of `n` are infected in an epidemic with
local rate `loc` in which each member escapes infection from outside with probability `esc`,
independently. -/
noncomputable def PD (loc : ℝ) (n : ℕ) (esc : ℝ) (v : ℕ) : ℝ :=
  ∑ G : Fin n → Finset (Fin n), ∑ A : Finset (Fin n),
    if #(infected G A) = v then graphProb avg loc G * ((1 - esc) ^ #A * esc ^ (n - #A)) else 0

/-- The mean fraction of a household (so: the fraction of the population) infected in that epidemic. -/
noncomputable def fractionInfected (loc : ℝ) (n : ℕ) (esc : ℝ) : ℝ :=
  ∑ v ∈ range (n + 1), (v / n : ℝ) * PD avg loc n esc v

/-! ## The first epidemic

`Lam` stands for `λ_G E[T]`: the mean number of contacts that one infected person makes, without
restrictions, with people chosen at random from the whole population. The first epidemic has the global rate
`κ λ_G` and some local rate `loc`. -/

/-- The chance to escape infection from outside in an epidemic with global rate `κ λ_G` that infects a
fraction `z` of the population. -/
noncomputable def escape (Lam κ z : ℝ) : ℝ := Real.exp (-(κ * Lam * z))

/-- `z` is the fraction infected in a large epidemic with global rate `κ λ_G` and local rate `loc`: the
nonzero solution of the final size equation. -/
def IsEpidemicSize (loc Lam : ℝ) (n : ℕ) (κ z : ℝ) : Prop :=
  0 < z ∧ z < 1 ∧ z = fractionInfected avg loc n (escape Lam κ z)

/-! ## The second epidemic

It has the full rates `λ_G` and `lamL = λ_L` again; those infected in the first epidemic are immune. -/

/-- `R_*`, the threshold parameter of a population without immunity. -/
noncomputable def Rstar (lamL Lam : ℝ) (n : ℕ) : ℝ := Lam * mu avg lamL n

/-- The threshold parameter of the second epidemic, after a first epidemic with local rate `loc` that each
person escapes from outside with probability `esc`. The second epidemic is critical if this equals 1. -/
noncomputable def Rsecond (loc lamL Lam : ℝ) (n : ℕ) (esc : ℝ) : ℝ :=
  Lam * ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PD avg loc n esc v * mu avg lamL (n - v)

/-! ## The two herd immunity levels -/

/-- `h` is the disease-induced herd immunity level `h̃_D`: the fraction infected in a first epidemic with the rates
`(κ λ_G, λ_L)`, where `0 < κ < 1` is such that the second epidemic is exactly critical. -/
def IsDiseaseLevel (lamL Lam : ℝ) (n : ℕ) (h : ℝ) : Prop :=
  ∃ κ, 0 < κ ∧ κ < 1 ∧ IsEpidemicSize avg lamL Lam n κ h ∧
    Rsecond avg lamL lamL Lam n (escape Lam κ h) = 1

/-- `L(κ) = 1 + λ_G (1 - κ) / (λ_L (n - 1))`: the factor by which contacts at home increase when contacts
outside are reduced by the factor `κ`. Then the mean total number of contacts of a person,
`(κ λ_G + (n - 1) L(κ) λ_L) E[T]`, does not depend on `κ` (`contacts_fixed` in `Herd/Checks.lean`). -/
noncomputable def boost (lamG lamL : ℝ) (n : ℕ) (κ : ℝ) : ℝ := 1 + lamG * (1 - κ) / (lamL * (n - 1))

/-- `h` is the level `ĥ_D` of Section 6.2: the fraction infected in a first epidemic with the rates
`(κ λ_G, L(κ) λ_L)`, where `0 < κ < 1` is such that the second epidemic, with the rates `(λ_G, λ_L)`, is
exactly critical. Here `ET = E[T]`. -/
def IsShiftedLevel (lamG lamL ET : ℝ) (n : ℕ) (h : ℝ) : Prop :=
  ∃ κ, 0 < κ ∧ κ < 1 ∧ IsEpidemicSize avg (boost lamG lamL n κ * lamL) (lamG * ET) n κ h ∧
    Rsecond avg (boost lamG lamL n κ * lamL) lamL (lamG * ET) n (escape (lamG * ET) κ h) = 1

end Quantities

/-! ## The statements proved in `Herd/Main.lean` -/

/-- The core inequality. Two first epidemics have local rates `gam1 < gam2`, both at least `lam`, and their
escape probabilities `e1`, `e2` are such that both infect the same fraction of the population. Then the second epidemic,
with local rate `lam`, is stronger after the one with the larger local rate. -/
def CoreStatement : Prop :=
  ∀ (T : PeriodLaw) (lam gam1 gam2 e1 e2 : ℝ) (n : ℕ), 0 < lam → lam ≤ gam1 → gam1 < gam2 →
    0 < e1 → e1 < 1 → 0 < e2 → e2 < 1 → 2 ≤ n →
    fractionInfected T.avg gam1 n e1 = fractionInfected T.avg gam2 n e2 →
    ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PD T.avg gam1 n e1 v * mu T.avg lam (n - v) <
      ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PD T.avg gam2 n e2 v * mu T.avg lam (n - v)

/-- Conjecture 6.2: if `R_* > 1` then `ĥ_D > h̃_D`. Included: `h̃_D` exists and is unique, and `ĥ_D` exists.
(The inequality holds for every `ĥ_D` that fits the definition, so its uniqueness is not needed.) -/
def Conjecture_6_2 : Prop :=
  ∀ (T : PeriodLaw) (lamL lamG : ℝ) (n : ℕ), 0 < lamL → 0 < lamG → 2 ≤ n →
    1 < Rstar T.avg lamL (lamG * T.mean) n →
    (∃! h, IsDiseaseLevel T.avg lamL (lamG * T.mean) n h) ∧
    (∃ h, IsShiftedLevel T.avg lamG lamL T.mean n h) ∧
    ∀ h h', IsDiseaseLevel T.avg lamL (lamG * T.mean) n h →
      IsShiftedLevel T.avg lamG lamL T.mean n h' → h' > h

end Herd
