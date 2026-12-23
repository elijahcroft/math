import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Relation

/-!
# Herd immunity in households: definitions and statements

Source: F. Ball, L. Critcher, P. Neal, D. Sirl, "The impact of household structure on
disease-induced herd immunity", J. Math. Biol. 87 (2023) 83, Sections 2.1-2.3, 3.1, 3.2.2 and
Conjecture 4.12. All households have the same size `n`.

This file contains definitions and statements only. The proofs are in the other files; the final
theorems, `core_theorem`, `conjecture_4_12` and `kappa_theorem`, are in `Herd/Main.lean`.

How to read the formulas: `#A` is the number of elements of `A`; `∑ v ∈ range (n + 1)` is the sum over
`v = 0, 1, ..., n`; `Fin n` is a set of `n` people; `V → Finset V` is the type of maps that give every
person a set of people.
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

/-- The mean infectious period, `E[T]`. -/
noncomputable def PeriodLaw.mean (T : PeriodLaw) : ℝ := T.avg fun t => t

/-! ## The epidemic inside one household -/

section Household
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The chance that `i`, who is infectious for a time `t`, makes contact with `j` in that time.
`lamL` is the local infection rate. Nobody contacts himself. -/
noncomputable def contactProb (lamL t : ℝ) (i j : V) : ℝ :=
  if i = j then 0 else 1 - Real.exp (-(lamL * t))

/-- A contact pattern `G` says for every member `i` which set `G i` of members he contacts.
This is the chance of the pattern `G`: the members are independent of each other; for each `i` we
average over his infectious period `t`; given `t`, his contacts are independent. -/
noncomputable def graphProb (avg : (ℝ → ℝ) → ℝ) (lamL : ℝ) (G : V → Finset V) : ℝ :=
  ∏ i, avg fun t => ∏ j, if j ∈ G i then contactProb lamL t i j else 1 - contactProb lamL t i j

open Classical in
/-- If the members in `A` are infected from outside, then in the end exactly those members have been
infected who can be reached from `A` along a chain of contacts (of length 0 or more). -/
noncomputable def infected (G : V → Finset V) (A : Finset V) : Finset V :=
  {j | ∃ i ∈ A, Relation.ReflTransGen (fun a b => b ∈ G a) i j}

end Household

section Quantities
variable (avg : (ℝ → ℝ) → ℝ) (lamL : ℝ)

/-- `μ_k`: the mean number of members infected in a household of `k` (all of them susceptible) after
one member, chosen uniformly at random, has been infected. (`μ_0 = 0`.) -/
noncomputable def mu (k : ℕ) : ℝ :=
  ∑ G : Fin k → Finset (Fin k), graphProb avg lamL G * ((∑ i, (#(infected G {i}) : ℝ)) / k)

/-- `P^D_v`: the chance that exactly `v` members of a household of `n` are infected in an epidemic in
which each member escapes infection from outside with probability `esc`, independently. -/
noncomputable def PD (n : ℕ) (esc : ℝ) (v : ℕ) : ℝ :=
  ∑ G : Fin n → Finset (Fin n), ∑ A : Finset (Fin n),
    if #(infected G A) = v then graphProb avg lamL G * ((1 - esc) ^ #A * esc ^ (n - #A)) else 0

/-- The mean fraction of a household (so: the fraction of the population) infected in that epidemic. -/
noncomputable def fractionInfected (n : ℕ) (esc : ℝ) : ℝ :=
  ∑ v ∈ range (n + 1), (v / n : ℝ) * PD avg lamL n esc v

/-- `P^U_v`: the chance that exactly `v` of the `n` members are immune if each is vaccinated with
probability `c`, independently. -/
noncomputable def PU (n : ℕ) (c : ℝ) (v : ℕ) : ℝ := n.choose v * c ^ v * (1 - c) ^ (n - v)

/-! ## Threshold parameters

`Lam` stands for `λ_G E[T]`: the mean number of contacts that one infected person makes with people
chosen at random from the whole population. -/

/-- `R_*`, the threshold parameter of the population without immunity. -/
noncomputable def Rstar (Lam : ℝ) (n : ℕ) : ℝ := Lam * mu avg lamL n

/-- `R_U(c)`, the threshold parameter after vaccination of a fraction `c`, chosen at random. -/
noncomputable def RU (Lam : ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  Lam * ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PU n c v * mu avg lamL (n - v)

/-- `R_DI`, the threshold parameter after a first epidemic that each person escapes from outside with
probability `esc`; those infected in it are immune. -/
noncomputable def RDI (Lam : ℝ) (n : ℕ) (esc : ℝ) : ℝ :=
  Lam * ∑ v ∈ range (n + 1), (1 - v / n : ℝ) * PD avg lamL n esc v * mu avg lamL (n - v)

/-! ## The two herd immunity levels -/

/-- `c` is the vaccine-induced herd immunity level `h_C`: `R_U(c) = 1`. -/
def IsVaccineLevel (Lam : ℝ) (n : ℕ) (c : ℝ) : Prop :=
  0 ≤ c ∧ c ≤ 1 ∧ RU avg lamL Lam n c = 1

/-- The chance to escape infection from outside in an epidemic with global rate `κ λ_G` that infects a
fraction `z` of the population. -/
noncomputable def escape (Lam κ z : ℝ) : ℝ := Real.exp (-(κ * Lam * z))

/-- `z` is the fraction infected in a large epidemic with global rate `κ λ_G`: the nonzero solution
of the final size equation. -/
def IsEpidemicSize (Lam : ℝ) (n : ℕ) (κ z : ℝ) : Prop :=
  0 < z ∧ z < 1 ∧ z = fractionInfected avg lamL n (escape Lam κ z)

/-- `h` is the disease-induced herd immunity level `h̃_D`: the fraction infected in a first epidemic
whose global rate has been lowered by a factor `κ` between `1 / R_*` and `1` such that a second epidemic, at the
full rate, is exactly critical. -/
def IsDiseaseLevel (Lam : ℝ) (n : ℕ) (h : ℝ) : Prop :=
  ∃ κ, 1 / Rstar avg lamL Lam n < κ ∧ κ < 1 ∧ IsEpidemicSize avg lamL Lam n κ h ∧
    RDI avg lamL Lam n (escape Lam κ h) = 1

end Quantities

/-! ## The statements proved in `Herd/Main.lean` -/

/-- The core inequality, for every household size `n ≥ 2` and every escape probability. -/
def CoreStatement : Prop :=
  ∀ (T : PeriodLaw) (lamL esc : ℝ) (n : ℕ), 0 < lamL → 0 < esc → esc < 1 → 2 ≤ n →
    0 < ∑ v ∈ range (n + 1), (1 - v / n : ℝ) *
      (PD T.avg lamL n esc v - PU n (fractionInfected T.avg lamL n esc) v) * mu T.avg lamL (n - v)

/-- Conjecture 4.12: if `R_* > 1` then both levels exist, each is unique, and `h̃_D > h_C`. -/
def Conjecture_4_12 : Prop :=
  ∀ (T : PeriodLaw) (lamL lamG : ℝ) (n : ℕ), 0 < lamL → 0 < lamG → 2 ≤ n →
    1 < Rstar T.avg lamL (lamG * T.mean) n →
    (∃! hC, IsVaccineLevel T.avg lamL (lamG * T.mean) n hC) ∧
    (∃! hD, IsDiseaseLevel T.avg lamL (lamG * T.mean) n hD) ∧
    ∀ hC hD, IsVaccineLevel T.avg lamL (lamG * T.mean) n hC →
      IsDiseaseLevel T.avg lamL (lamG * T.mean) n hD → hD > hC

/-- The definition of `h̃_D` works as described in the paper: for every `κ > 1 / R_*` the first epidemic has
exactly one size; and there is a `κ̂` between `1 / R_*` and `1` such that `R_DI ≤ 1` exactly for `κ ≥ κ̂`, and
`R_DI = 1` exactly for `κ = κ̂`. -/
def KappaStatement : Prop :=
  ∀ (T : PeriodLaw) (lamL lamG : ℝ) (n : ℕ), 0 < lamL → 0 < lamG → 2 ≤ n →
    1 < Rstar T.avg lamL (lamG * T.mean) n →
    (∀ κ, 1 / Rstar T.avg lamL (lamG * T.mean) n < κ →
      ∃! z, IsEpidemicSize T.avg lamL (lamG * T.mean) n κ z) ∧
    ∃ κ', 1 / Rstar T.avg lamL (lamG * T.mean) n < κ' ∧ κ' < 1 ∧
      ∀ κ z, 1 / Rstar T.avg lamL (lamG * T.mean) n < κ →
        IsEpidemicSize T.avg lamL (lamG * T.mean) n κ z →
        (RDI T.avg lamL (lamG * T.mean) n (escape (lamG * T.mean) κ z) ≤ 1 ↔ κ' ≤ κ) ∧
        (RDI T.avg lamL (lamG * T.mean) n (escape (lamG * T.mean) κ z) = 1 ↔ κ = κ')

end Herd
