import Mutant.Solution
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# The network with four places: exact solution for every fitness, Theorems A and B

`p m b c` with digits `m b c` belongs to the sets with `m` of the two places `a, a'`, with `b` if the second digit is `1`,
and with `c` if the third digit is `1`. The chance of taking over is `p / den`. The polynomials were computed with
programs/four_solution.py; Lean checks the equations.
-/

namespace Mutant

open Finset

def p001 (r : ℝ) : ℝ :=
  97524000000 * r ^ 10 + 48958833780000 * r ^ 9 + 5950011526214400 * r ^ 8 + 11887260144096000 * r ^ 7
    + 9297263980284800 * r ^ 6 + 4632168813104800 * r ^ 5 + 1331878920600000 * r ^ 4 + 4356072000000 * r ^ 3

def p010 (r : ℝ) : ℝ :=
  97524000000 * r ^ 10 + 29600319780000 * r ^ 9 + 59500024124400 * r ^ 8 + 46603187664618 * r ^ 7
    + 23244115498199 * r ^ 6 + 6692916007966 * r ^ 5 + 21891989799 * r ^ 4 + 5418 * r ^ 3

def p011 (r : ℝ) : ℝ :=
  97524000000 * r ^ 10 + 49105119780000 * r ^ 9 + 5979563980124400 * r ^ 8 + 11946608012544618 * r ^ 7
    + 9343881648421799 * r ^ 6 + 4655516015647766 * r ^ 5 + 1338605093582999 * r ^ 4 + 4378397965218 * r ^ 3
    + 1083600 * r ^ 2

def p100 (r : ℝ) : ℝ :=
  97524000000 * r ^ 10 + 49104794700000 * r ^ 9 + 6016751989475400 * r ^ 8 + 18790114864679700 * r ^ 7
    + 18825501964639800 * r ^ 6 + 6026395973519700 * r ^ 5 + 20025638105400 * r ^ 4 + 972000000 * r ^ 3

def p101 (r : ℝ) : ℝ :=
  97524000000 * r ^ 10 + 49105119780000 * r ^ 9 + 6023449776884400 * r ^ 8 + 20812277433417600 * r ^ 7
    + 27128154196428800 * r ^ 6 + 18578064783532000 * r ^ 5 + 8280132140257200 * r ^ 4
    + 2002174452900000 * r ^ 3 + 6534108000000 * r ^ 2

def p110 (r : ℝ) : ℝ :=
  97524000000 * r ^ 10 + 49105119780000 * r ^ 9 + 6016915672124400 * r ^ 8 + 18810170704644618 * r ^ 7
    + 18888135680855399 * r ^ 6 + 6089147646735166 * r ^ 5 + 40113624683799 * r ^ 4 + 67724127018 * r ^ 3
    + 3240000 * r ^ 2

def p111 (r : ℝ) : ℝ :=
  97524000000 * r ^ 10 + 49105119780000 * r ^ 9 + 6023449780124400 * r ^ 8 + 20812344185544618 * r ^ 7
    + 27148242183007199 * r ^ 6 + 18640816456747466 * r ^ 5 + 8342765856472799 * r ^ 4
    + 2022230292864918 * r ^ 3 + 6697790649000 * r ^ 2 + 325080000 * r

def p200 (r : ℝ) : ℝ :=
  97524000000 * r ^ 10 + 49105119780000 * r ^ 9 + 6023449779040800 * r ^ 8 + 20807966759579400 * r ^ 7
    + 25829662727529600 * r ^ 6 + 20011696414619400 * r ^ 5 + 17824386172690800 * r ^ 4
    + 8865737145000000 * r ^ 3 + 43885800000000 * r ^ 2

def p201 (r : ℝ) : ℝ :=
  97524000000 * r ^ 10 + 49105119780000 * r ^ 9 + 6023449780124400 * r ^ 8 + 20812345157539200 * r ^ 7
    + 27168245929122800 * r ^ 6 + 24660519514259200 * r ^ 5 + 27145023705614400 * r ^ 4
    + 20765741969880000 * r ^ 3 + 5963949756000000 * r ^ 2 + 19504800000000 * r

def p210 (r : ℝ) : ℝ :=
  97524000000 * r ^ 10 + 49105119780000 * r ^ 9 + 6023449780124400 * r ^ 8 + 20807989085544618 * r ^ 7
    + 25836388900512599 * r ^ 6 + 20035043617162366 * r ^ 5 + 17871003840827799 * r ^ 4
    + 8925085013448618 * r ^ 3 + 73438253910000 * r ^ 2 + 146286000000 * r

def den (r : ℝ) : ℝ :=
  97524000000 * r ^ 10 + 49105119780000 * r ^ 9 + 6023449780124400 * r ^ 8 + 20812345157544618 * r ^ 7
    + 27168267821112599 * r ^ 6 + 24667212430267166 * r ^ 5 + 27168267821112599 * r ^ 4
    + 20812345157544618 * r ^ 3 + 6023449780124400 * r ^ 2 + 49105119780000 * r + 97524000000

/-- The numerator of the chance of taking over from the set `A` (places `a, a', b, c` = `0, 1, 2, 3`). -/
noncomputable def num (r : ℝ) (A : Finset (Fin 4)) : ℝ :=
  if 0 ∈ A then
    if 1 ∈ A then
      if 2 ∈ A then (if 3 ∈ A then den r else p210 r) else (if 3 ∈ A then p201 r else p200 r)
    else
      if 2 ∈ A then (if 3 ∈ A then p111 r else p110 r) else (if 3 ∈ A then p101 r else p100 r)
  else
    if 1 ∈ A then
      if 2 ∈ A then (if 3 ∈ A then p111 r else p110 r) else (if 3 ∈ A then p101 r else p100 r)
    else
      if 2 ∈ A then (if 3 ∈ A then p011 r else p010 r) else (if 3 ∈ A then p001 r else 0)

lemma four_isNetwork : IsNetwork fourPlaces where
  nonneg := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num [fourPlaces]
  row_sum := by
    intro x
    fin_cases x <;> norm_num [fourPlaces, Fin.sum_univ_four]
  connected := by
    have h02 : Relation.ReflTransGen (fun a b => 0 < fourPlaces a b) 0 2 := .single (by norm_num [fourPlaces])
    have h12 : Relation.ReflTransGen (fun a b => 0 < fourPlaces a b) 1 2 := .single (by norm_num [fourPlaces])
    have h23 : Relation.ReflTransGen (fun a b => 0 < fourPlaces a b) 2 3 := .single (by norm_num [fourPlaces])
    have h30 : Relation.ReflTransGen (fun a b => 0 < fourPlaces a b) 3 0 := .single (by norm_num [fourPlaces])
    have h31 : Relation.ReflTransGen (fun a b => 0 < fourPlaces a b) 3 1 := .single (by norm_num [fourPlaces])
    have to2 : ∀ x, Relation.ReflTransGen (fun a b => 0 < fourPlaces a b) x 2 := by
      intro x
      fin_cases x
      exacts [h02, h12, .refl, h30.trans h02]
    have from2 : ∀ y, Relation.ReflTransGen (fun a b => 0 < fourPlaces a b) 2 y := by
      intro y
      fin_cases y
      exacts [h23.trans h30, h23.trans h31, .refl, h23]
    exact fun x y => (to2 x).trans (from2 y)

/-- The left side of the first-step equation as a sum over all pairs of places. -/
lemma stepSum_eq {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (r : ℝ) (f : Finset V → ℝ) (A : Finset V) :
    stepSum w r f A = ∑ x, ∑ y,
      if x ∈ A then (if y ∈ A then 0 else r * w x y * (f (insert y A) - f A))
      else (if y ∈ A then w x y * (f (A.erase y) - f A) else 0) := by
  unfold stepSum
  rw [← sum_add_sum_compl A]
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    simp only [hx, ite_true]
    symm
    rw [← sum_add_sum_compl A, sum_eq_zero, zero_add]
    · exact sum_congr rfl fun y hy => by rw [ite_eq_right (mem_compl.1 hy)]
    · intro y hy; rw [ite_eq_left hy]
  · refine sum_congr rfl fun x hx => ?_
    simp only [mem_compl.1 hx, ite_false]
    symm
    rw [← sum_add_sum_compl A, add_comm, sum_eq_zero, zero_add]
    · exact sum_congr rfl fun y hy => by rw [ite_eq_left hy]
    · intro y hy; rw [ite_eq_right (mem_compl.1 hy)]

lemma num_step (r : ℝ) (A : Finset (Fin 4)) (h0 : A.Nonempty) (h1 : A ≠ univ) :
    stepSum fourPlaces r (num r) A = 0 := by
  have hn : ¬ (0 ∈ A ∧ 1 ∈ A ∧ 2 ∈ A ∧ 3 ∈ A) := by
    rintro ⟨a0, a1, a2, a3⟩
    exact h1 (eq_univ_iff_forall.2 fun x => by fin_cases x <;> assumption)
  have hp : 0 ∈ A ∨ 1 ∈ A ∨ 2 ∈ A ∨ 3 ∈ A := by
    obtain ⟨x, hx⟩ := h0
    fin_cases x
    exacts [.inl hx, .inr (.inl hx), .inr (.inr (.inl hx)), .inr (.inr (.inr hx))]
  rw [stepSum_eq]
  by_cases a0 : (0 : Fin 4) ∈ A <;> by_cases a1 : (1 : Fin 4) ∈ A <;> by_cases a2 : (2 : Fin 4) ∈ A <;>
    by_cases a3 : (3 : Fin 4) ∈ A <;> first
    | (exfalso; tauto)
    | (simp only [Fin.sum_univ_four]
       simp [num, a0, a1, a2, a3, fourPlaces]
       simp only [den, p001, p010, p011, p100, p101, p110, p111, p200, p201, p210]
       ring)

lemma den_pos {r : ℝ} (hr : 0 < r) : 0 < den r := by unfold den; positivity

/-- The exact solution on all 16 sets, for every fitness `r > 0`. -/
theorem four_solution {r : ℝ} (hr : 0 < r) (A : Finset (Fin 4)) : fixation fourPlaces r A = num r A / den r := by
  have hd := (den_pos hr).ne'
  have : IsSolution fourPlaces r fun A => (den r)⁻¹ * num r A := by
    refine ⟨by simp [num], by simp [num, hd], fun A h0 h1 => ?_⟩
    have h := stepSum_mul fourPlaces r (den r)⁻¹ (num r) A
    rw [num_step r A h0 h1, mul_zero] at h
    exact h
  rw [← (solution_theorem (Fin 4) fourPlaces r four_isNetwork hr _).1 this, div_eq_inv_mul]

lemma four_gap {r : ℝ} (hr : 0 < r) : gap fourPlaces r =
    r ^ 3 * (38814391627200 * r ^ 6 + 11855153879259360 * r ^ 5 + 1866129887649764609 / 50 * r ^ 4
      + 11234476173921890797 / 300 * r ^ 3 + 1797578476247460049 / 150 * r ^ 2 + 3543461049506399 / 100 * r - 629136539091 / 50) / den r := by
  have hd := (den_pos hr).ne'
  have t0 : temperature fourPlaces 0 = 1 / 300 := by norm_num [temperature, Fin.sum_univ_four, fourPlaces]
  have t1 : temperature fourPlaces 1 = 1 / 300 := by norm_num [temperature, Fin.sum_univ_four, fourPlaces]
  have t2 : temperature fourPlaces 2 = 299 / 100 := by norm_num [temperature, Fin.sum_univ_four, fourPlaces]
  have t3 : temperature fourPlaces 3 = 301 / 300 := by norm_num [temperature, Fin.sum_univ_four, fourPlaces]
  have n0 : num r {0} = p100 r := by simp [num]
  have n1 : num r {1} = p100 r := by simp [num]
  have n2 : num r {2} = p010 r := by simp [num]
  have n3 : num r {3} = p001 r := by simp [num]
  simp only [gap, fixationFrom, Fin.sum_univ_four, four_solution hr, t0, t1, t2, t3, n0, n1, n2, n3]
  rw [eq_div_iff hd]
  field_simp
  simp only [p100, p010, p001]
  ring

/-- Theorem A with the exact number. -/
theorem four_gap_exact : gap fourPlaces (1 / 10000) =
    -16753181283328598040734173172 / 192514589201471590957971284161387866957501 := by
  rw [four_gap (by norm_num)]
  norm_num [den]

/-- The four chances of taking over at fitness `1/10000`, from `a`, `a'`, `b`, `c`. -/
theorem four_values :
    fixationFrom fourPlaces (1 / 10000) 0 = 633368102023589885181770089 / 21390509911274621217552364906820874106389 ∧
    fixationFrom fourPlaces (1 / 10000) 1 = 633368102023589885181770089 / 21390509911274621217552364906820874106389 ∧
    fixationFrom fourPlaces (1 / 10000) 2 = 1415958795865309288319167 / 64171529733823863652657094720462622319167 ∧
    fixationFrom fourPlaces (1 / 10000) 3 = 2810735175962048468444386314167 / 64171529733823863652657094720462622319167 := by
  have h : (0 : ℝ) < 1 / 10000 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [fixationFrom, four_solution h] <;>
    norm_num [num, den, p100, p010, p001]

theorem theorem_B : TheoremB := by
  constructor
  · intro r hr h
    rw [← gap_neg_iff four_isNetwork, four_gap hr]
    refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) ?_) (den_pos hr)
    have h2 : r ^ 2 ≤ (3 / 10000) ^ 2 := pow_le_pow_left₀ hr.le h 2
    have h3 : r ^ 3 ≤ (3 / 10000) ^ 3 := pow_le_pow_left₀ hr.le h 3
    have h4 : r ^ 4 ≤ (3 / 10000) ^ 4 := pow_le_pow_left₀ hr.le h 4
    have h5 : r ^ 5 ≤ (3 / 10000) ^ 5 := pow_le_pow_left₀ hr.le h 5
    have h6 : r ^ 6 ≤ (3 / 10000) ^ 6 := pow_le_pow_left₀ hr.le h 6
    norm_num at h2 h3 h4 h5 h6
    linarith
  · intro r h
    have hr : 0 < r := lt_of_lt_of_le (by norm_num) h
    rw [← gap_pos_iff four_isNetwork, four_gap hr]
    refine div_pos (mul_pos (by positivity) ?_) (den_pos hr)
    have h2 : (33 / 100000) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
    norm_num at h2
    have h3 := pow_pos hr 3
    have h4 := pow_pos hr 4
    have h5 := pow_pos hr 5
    have h6 := pow_pos hr 6
    linarith

theorem theorem_A : TheoremA :=
  ⟨four_isNetwork, theorem_B.1 (1 / 10000) (by norm_num) (by norm_num)⟩

end Mutant
