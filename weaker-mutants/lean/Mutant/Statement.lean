import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Logic.Relation

/-!
# A mutant in a network: definitions and statements

`V` is a finite set of places; at every moment each place is held by one individual, a mutant (fitness `r`)
or a resident (fitness `1`). One step of the process:
1. a parent `x` is chosen, with probability fitness of `x` / total fitness;
2. the child of `x` goes to place `y` with probability `w x y` and replaces whoever sits there
   (`y = x` is allowed: then the child replaces its own parent).
The state of the process is the set `A` of places held by mutants.
-/

namespace Mutant

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `w x y` is the probability that the child of `x` goes to place `y`: numbers `≥ 0`, every row sums to `1`,
and from every place one can come to every other place along steps of positive weight (strongly connected). -/
structure IsNetwork (w : V → V → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ w x y
  row_sum : ∀ x, ∑ y, w x y = 1
  connected : ∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y

/-! ## One step of the process, and the chance of taking over -/

/-- The fitness of the individual at place `x` when the mutants hold the places in `A`. -/
def fitness (r : ℝ) (A : Finset V) (x : V) : ℝ := if x ∈ A then r else 1

/-- The probability that in the next step `x` is the parent and its child goes to `y`. -/
noncomputable def stepChance (w : V → V → ℝ) (r : ℝ) (A : Finset V) (x y : V) : ℝ :=
  fitness r A x / (∑ z, fitness r A z) * w x y

/-- The set of mutants after a child of `x` has taken place `y`: the child has the type of its parent. -/
def after (A : Finset V) (x y : V) : Finset V := if x ∈ A then insert y A else A.erase y

/-- The probability that all places are held by mutants after `n` steps, starting with the mutants in `A`. -/
noncomputable def allMutants (w : V → V → ℝ) (r : ℝ) : ℕ → Finset V → ℝ
  | 0, A => if A = univ then 1 else 0
  | n + 1, A => ∑ x, ∑ y, stepChance w r A x y * allMutants w r n (after A x y)

/-- The chance that the mutants take over, starting from the set `A`: the least upper bound of `allMutants` over all
numbers of steps. (Once all are mutants this stays so; `allMutants_tendsto` proves that it is also the limit.) -/
noncomputable def fixation (w : V → V → ℝ) (r : ℝ) (A : Finset V) : ℝ := ⨆ n, allMutants w r n A

/-- `x_v`: the chance that one mutant, placed at `v`, takes over. -/
noncomputable def fixationFrom (w : V → V → ℝ) (r : ℝ) (v : V) : ℝ := fixation w r {v}

/-! ## The first-step equations -/

/-- The first-step equations. After multiplication with the total fitness, and leaving out the steps that change nothing
(parent and replaced individual of the same type), `f A = ∑ (chance of the step) * f (set after the step)` becomes `step`:
a mutant parent `x` and a resident at `y` give `A + y` at rate `r * w x y`; a resident parent `x` and a mutant at `y` give
`A - y` at rate `w x y`. -/
structure IsSolution (w : V → V → ℝ) (r : ℝ) (f : Finset V → ℝ) : Prop where
  empty : f ∅ = 0
  full : f univ = 1
  step : ∀ A : Finset V, A.Nonempty → A ≠ univ →
    ∑ x ∈ A, ∑ y ∈ Aᶜ, r * w x y * (f (insert y A) - f A)
      + ∑ x ∈ Aᶜ, ∑ y ∈ A, w x y * (f (A.erase y) - f A) = 0

/-! ## Two ways to choose the place of the first mutant -/

/-- The temperature of `v`: how often `v` is replaced. The temperatures sum to the number of places. -/
def temperature (w : V → V → ℝ) (v : V) : ℝ := ∑ u, w u v

/-- The chance of taking over when every place is equally likely for the first mutant. -/
noncomputable def randomStart (w : V → V → ℝ) (r : ℝ) : ℝ :=
  ∑ v, 1 / (Fintype.card V : ℝ) * fixationFrom w r v

/-- The chance of taking over when place `v` is chosen with probability proportional to its temperature. -/
noncomputable def temperatureStart (w : V → V → ℝ) (r : ℝ) : ℝ :=
  ∑ v, temperature w v / (∑ u, temperature w u) * fixationFrom w r v

/-- `S = ∑ (1 - T_v) x_v`. It is `(number of places) * (randomStart - temperatureStart)`, see `gap_eq`. -/
noncomputable def gap (w : V → V → ℝ) (r : ℝ) : ℝ := ∑ v, (1 - temperature w v) * fixationFrom w r v

/-! ## The statements -/

/-- The first-step equations have exactly one solution, and it is `fixation`. -/
def SolutionTheorem : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (w : V → V → ℝ) (r : ℝ), IsNetwork w → 0 < r →
    ∀ f : Finset V → ℝ, IsSolution w r f ↔ f = fixation w r

/-- The example with four places `a, a', b, c` (numbered `0, 1, 2, 3`): children of `a` and of `a'` go to `b`; children of
`b` go to `c` with probability `1/100`, else they replace their parent; children of `c` go to `a` and to `a'` with
probability `1/300` each, else they replace their parent. -/
noncomputable def fourPlaces : Fin 4 → Fin 4 → ℝ :=
  ![![0, 0, 1, 0],
    ![0, 0, 1, 0],
    ![0, 0, 99 / 100, 1 / 100],
    ![1 / 300, 1 / 300, 0, 149 / 150]]

/-- Theorem A: in the network with four places, mutants of fitness `1/10000` do better from the temperature start. -/
def TheoremA : Prop :=
  IsNetwork fourPlaces ∧ randomStart fourPlaces (1 / 10000) < temperatureStart fourPlaces (1 / 10000)

/-- Theorem B: the same for every fitness up to `3/10000`; from `33/100000` on it is the other way round. -/
def TheoremB : Prop :=
  (∀ r : ℝ, 0 < r → r ≤ 3 / 10000 → randomStart fourPlaces r < temperatureStart fourPlaces r) ∧
  (∀ r : ℝ, 33 / 100000 ≤ r → temperatureStart fourPlaces r < randomStart fourPlaces r)

/-- Theorem C: for every fitness below `1` there is a network in which the temperature start is better. -/
def TheoremC : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∃ (n : ℕ) (w : Fin n → Fin n → ℝ),
    IsNetwork w ∧ randomStart w r < temperatureStart w r

/-- Theorem D: for equal fitness the random start is never worse, and it is equally good only if all temperatures
are `1`. -/
def TheoremD : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (w : V → V → ℝ), IsNetwork w →
    temperatureStart w 1 ≤ randomStart w 1 ∧
    (temperatureStart w 1 = randomStart w 1 ↔ ∀ v, temperature w v = 1)

end Mutant
