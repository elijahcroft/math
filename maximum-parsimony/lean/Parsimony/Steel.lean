import Parsimony.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Steel's fact: the number of characters with a given score depends only on the number of leaves

For a hanging tree `t` let `A`, `B`, `Q` be the generating polynomials (by cost) of the characters
for which state `false` is strictly best at the top, `true` is strictly best, or both are equally
good. Joining two trees gives a recursion, and the solution depends only on the number of leaves.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Parsimony

open Finset Polynomial

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two functions of a character that look at disjoint sets of leaves are independent. -/
theorem indep {R : Type*} [CommRing R] (g h : (α → Bool) → R) (A : List α)
    (hg : ∀ f f', (∀ a ∈ A, f a = f' a) → g f = g f')
    (hh : ∀ f f', (∀ a, a ∉ A → f a = f' a) → h f = h f') :
    (Fintype.card (α → Bool) : R) * ∑ f, g f * h f = (∑ f, g f) * ∑ f, h f := by
  let mix : (α → Bool) × (α → Bool) → (α → Bool) × (α → Bool) := fun p =>
    (fun a => if a ∈ A then p.1 a else p.2 a, fun a => if a ∈ A then p.2 a else p.1 a)
  have hmix : Function.Involutive mix := by
    intro p
    ext a <;> by_cases ha : a ∈ A <;> simp [mix, ha]
  have e1 : ∑ p : (α → Bool) × (α → Bool), g p.1 * h p.2 =
      ∑ p : (α → Bool) × (α → Bool), g (mix p).1 * h (mix p).1 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    · exact hg _ _ fun a ha => by simp [mix, ha]
    · exact hh _ _ fun a ha => by simp [mix, ha]
  have e2 : ∑ p : (α → Bool) × (α → Bool), g (mix p).1 * h (mix p).1 =
      ∑ p : (α → Bool) × (α → Bool), g p.1 * h p.1 :=
    Equiv.sum_comp (Function.Involutive.toPerm mix hmix) fun p => g p.1 * h p.1
  rw [e2, Fintype.sum_prod_type, Fintype.sum_prod_type] at e1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e1
  rw [Finset.mul_sum, ← e1, Finset.sum_mul_sum]

/-- The universal pair of polynomials; it is the `n`-th power of `a` in the ring with
`a * a = a + 2 X`. -/
noncomputable def pq : ℕ → ℤ[X] × ℤ[X]
  | 0 => (0, 1)
  | n + 1 => ((pq n).1 + (pq n).2, 2 * X * (pq n).1)

theorem pq_add (a b : ℕ) :
    (pq (a + b)).1 = (pq a).1 * (pq b).1 + (pq a).1 * (pq b).2 + (pq a).2 * (pq b).1 ∧
    (pq (a + b)).2 = 2 * X * ((pq a).1 * (pq b).1) + (pq a).2 * (pq b).2 := by
  induction b with
  | zero => simp [pq]
  | succ b ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [← Nat.add_assoc]
    simp only [pq, h1, h2]
    constructor <;> ring

/-- weight if `false` is strictly best -/
noncomputable def wa (x y : ℕ) : ℤ[X] := if y = x + 1 then X ^ x else 0
/-- weight if `true` is strictly best -/
noncomputable def wb (x y : ℕ) : ℤ[X] := if x = y + 1 then X ^ y else 0
/-- weight if both are equally good -/
noncomputable def wq (x y : ℕ) : ℤ[X] := if x = y then X ^ x else 0

theorem w_node (a0 a1 b0 b1 : ℕ) (ha : a0 ≤ a1 + 1) (ha' : a1 ≤ a0 + 1) (hb : b0 ≤ b1 + 1)
    (hb' : b1 ≤ b0 + 1) :
    wa (min (a0 + b0) (a1 + b1 + 1)) (min (a1 + b1) (a0 + b0 + 1)) =
      wa a0 a1 * wa b0 b1 + wa a0 a1 * wq b0 b1 + wq a0 a1 * wa b0 b1 ∧
    wb (min (a0 + b0) (a1 + b1 + 1)) (min (a1 + b1) (a0 + b0 + 1)) =
      wb a0 a1 * wb b0 b1 + wb a0 a1 * wq b0 b1 + wq a0 a1 * wb b0 b1 ∧
    wq (min (a0 + b0) (a1 + b1 + 1)) (min (a1 + b1) (a0 + b0 + 1)) =
      X * (wa a0 a1 * wb b0 b1) + X * (wb a0 a1 * wa b0 b1) + wq a0 a1 * wq b0 b1 := by
  have h1 : a1 = a0 + 1 ∨ a0 = a1 + 1 ∨ a0 = a1 := by omega
  have h2 : b1 = b0 + 1 ∨ b0 = b1 + 1 ∨ b0 = b1 := by omega
  have n1 : ∀ x : ℕ, ¬ (x = x + 1 + 1) := fun x => by omega
  have n2 : ∀ x : ℕ, ¬ (x = x + 1) := fun x => by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
  · rw [min_eq_left (by omega), min_eq_right (by omega)]
    simp [wa, wb, wq, n1, n2, pow_add]
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
    rw [show a0 + 1 + b1 = a0 + (b1 + 1) by omega]
    simp [wa, wb, wq, n1, n2, pow_add]; ring
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
    rw [show a0 + 1 + b0 = a0 + b0 + 1 by omega]
    simp [wa, wb, wq, n1, n2, pow_add]
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
    rw [show a1 + 1 + b0 = a1 + (b0 + 1) by omega]
    simp [wa, wb, wq, n1, n2, pow_add]; ring
  · rw [min_eq_right (by omega), min_eq_left (by omega)]
    simp [wa, wb, wq, n1, n2, pow_add]
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
    rw [show a1 + 1 + b0 = a1 + b0 + 1 by omega]
    simp [wa, wb, wq, n1, n2, pow_add]
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
    rw [show a0 + (b0 + 1) = a0 + b0 + 1 by omega]
    simp [wa, wb, wq, n1, n2, pow_add]
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
    rw [show a0 + (b1 + 1) = a0 + b1 + 1 by omega]
    simp [wa, wb, wq, n1, n2, pow_add]
  · rw [min_eq_left (by omega)]
    simp [wa, wb, wq, n2, pow_add]

namespace RTree

/-- Sum of a weight over all characters. -/
noncomputable def gen (w : ℕ → ℕ → ℤ[X]) (t : RTree α) : ℤ[X] :=
  ∑ f : α → Bool, w (up t f false) (up t f true)

theorem gen_mul (w w' : ℕ → ℕ → ℤ[X]) {l r : RTree α} (h : (node l r).leaves.Nodup) :
    (Fintype.card (α → Bool) : ℤ[X]) *
      ∑ f : α → Bool, w (up l f false) (up l f true) * w' (up r f false) (up r f true) =
    gen w l * gen w' r := by
  apply indep _ _ l.leaves
  · intro f f' hf
    rw [up_congr l hf, up_congr l hf]
  · intro f f' hf
    have hd : ∀ a ∈ r.leaves, f a = f' a := fun a ha =>
      hf a fun ha' => (List.disjoint_of_nodup_append h) ha' ha
    rw [up_congr r hd, up_congr r hd]

theorem card_ne_zero' : (Fintype.card (α → Bool) : ℤ[X]) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem gen_leaf_aux (a : α) (s : Bool) :
    (2 : ℤ[X]) * ∑ f : α → Bool, (if f a = s then (1 : ℤ[X]) else 0) =
      Fintype.card (α → Bool) := by
  have e : ∑ f : α → Bool, (if f a = s then (1 : ℤ[X]) else 0) =
      ∑ f : α → Bool, (if f a = s then (0 : ℤ[X]) else 1) := by
    rw [← Equiv.sum_comp (Function.Involutive.toPerm (flip a) (flip_flip a))]
    refine Finset.sum_congr rfl fun f _ => ?_
    change (if flip a f a = s then (1 : ℤ[X]) else 0) = _
    rw [flip_same]
    cases f a <;> cases s <;> simp
  rw [two_mul]
  nth_rewrite 2 [e]
  rw [← Finset.sum_add_distrib]
  have : ∀ f : α → Bool, (if f a = s then (1 : ℤ[X]) else 0) + (if f a = s then 0 else 1) = 1 := by
    intro f; split_ifs <;> simp
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem gen_eq (t : RTree α) (ht : t.leaves.Nodup) :
    2 ^ t.leaves.length * gen wa t = Fintype.card (α → Bool) * (pq t.leaves.length).1 ∧
    2 ^ t.leaves.length * gen wb t = Fintype.card (α → Bool) * (pq t.leaves.length).1 ∧
    2 ^ t.leaves.length * gen wq t = Fintype.card (α → Bool) * (pq t.leaves.length).2 := by
  induction t with
  | leaf a =>
    have e1 : ∀ f : α → Bool, wa (up (leaf a) f false) (up (leaf a) f true) =
        if f a = false then 1 else 0 := by
      intro f; cases h : f a <;> simp [up, h, wa]
    have e2 : ∀ f : α → Bool, wb (up (leaf a) f false) (up (leaf a) f true) =
        if f a = true then 1 else 0 := by
      intro f; cases h : f a <;> simp [up, h, wb]
    have e3 : ∀ f : α → Bool, wq (up (leaf a) f false) (up (leaf a) f true) = 0 := by
      intro f; cases h : f a <;> simp [up, h, wq]
    simp only [gen, e1, e2, e3, leaves, List.length_singleton, pow_one, gen_leaf_aux]
    simp [pq]
  | node l r ihl ihr =>
    obtain ⟨la, lb, lq⟩ := ihl (List.Nodup.of_append_left ht)
    obtain ⟨ra, rb, rq⟩ := ihr (List.Nodup.of_append_right ht)
    have hn : (node l r).leaves.length = l.leaves.length + r.leaves.length := by simp [leaves]
    obtain ⟨p1, p2⟩ := pq_add l.leaves.length r.leaves.length
    have hw := fun f : α → Bool => w_node (up l f false) (up l f true) (up r f false) (up r f true)
      (up_false_le l f) (up_true_le l f) (up_false_le r f) (up_true_le r f)
    have ga : (Fintype.card (α → Bool) : ℤ[X]) * gen wa (node l r) =
        gen wa l * gen wa r + gen wa l * gen wq r + gen wq l * gen wa r := by
      rw [← gen_mul wa wa ht, ← gen_mul wa wq ht, ← gen_mul wq wa ht, ← mul_add, ← mul_add,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun f _ => (hw f).1
    have gb : (Fintype.card (α → Bool) : ℤ[X]) * gen wb (node l r) =
        gen wb l * gen wb r + gen wb l * gen wq r + gen wq l * gen wb r := by
      rw [← gen_mul wb wb ht, ← gen_mul wb wq ht, ← gen_mul wq wb ht, ← mul_add, ← mul_add,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun f _ => (hw f).2.1
    have gq : (Fintype.card (α → Bool) : ℤ[X]) * gen wq (node l r) =
        X * (gen wa l * gen wb r) + X * (gen wb l * gen wa r) + gen wq l * gen wq r := by
      rw [← gen_mul wa wb ht, ← gen_mul wb wa ht, ← gen_mul wq wq ht, mul_left_comm X,
        mul_left_comm X, ← mul_add, ← mul_add, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun f _ => (hw f).2.2
    rw [hn, p1, p2, pow_add]
    refine ⟨?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ (card_ne_zero' (α := α))
    · linear_combination (2 ^ l.leaves.length * 2 ^ r.leaves.length) * ga +
        (2 ^ r.leaves.length * gen wa r + 2 ^ r.leaves.length * gen wq r) * la +
        (Fintype.card (α → Bool) * (pq l.leaves.length).1 +
          Fintype.card (α → Bool) * (pq l.leaves.length).2) * ra +
        (Fintype.card (α → Bool) * (pq l.leaves.length).1) * rq +
        (2 ^ r.leaves.length * gen wa r) * lq
    · linear_combination (2 ^ l.leaves.length * 2 ^ r.leaves.length) * gb +
        (2 ^ r.leaves.length * gen wb r + 2 ^ r.leaves.length * gen wq r) * lb +
        (Fintype.card (α → Bool) * (pq l.leaves.length).1 +
          Fintype.card (α → Bool) * (pq l.leaves.length).2) * rb +
        (Fintype.card (α → Bool) * (pq l.leaves.length).1) * rq +
        (2 ^ r.leaves.length * gen wb r) * lq
    · linear_combination (2 ^ l.leaves.length * 2 ^ r.leaves.length) * gq +
        (X * (2 ^ r.leaves.length * gen wb r)) * la +
        (X * (Fintype.card (α → Bool) * (pq l.leaves.length).1)) * rb +
        (X * (2 ^ r.leaves.length * gen wa r)) * lb +
        (X * (Fintype.card (α → Bool) * (pq l.leaves.length).1)) * ra +
        (2 ^ r.leaves.length * gen wq r) * lq +
        (Fintype.card (α → Bool) * (pq l.leaves.length).2) * rq

/-- The generating polynomial of the scores. -/
theorem sum_cost (t : RTree α) :
    ∑ f : α → Bool, (X : ℤ[X]) ^ cost t f none = gen wa t + gen wb t + gen wq t := by
  unfold gen
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h1 := up_false_le t f
  have h2 := up_true_le t f
  simp only [cost]
  generalize up t f false = x at *
  generalize up t f true = y at *
  have n1 : ∀ x : ℕ, ¬ (x = x + 1 + 1) := fun x => by omega
  have n2 : ∀ x : ℕ, ¬ (x = x + 1) := fun x => by omega
  rcases (by omega : y = x + 1 ∨ x = y + 1 ∨ x = y) with rfl | rfl | rfl <;>
    simp [wa, wb, wq, n1, n2]

/-- **Steel's fact.** Two trees with equally many leaves have, for every `j`,
equally many characters of score `j`. -/
theorem card_cost_eq (t t' : RTree α) (ht : t.leaves.Nodup) (ht' : t'.leaves.Nodup)
    (hn : t.leaves.length = t'.leaves.length) (j : ℕ) :
    #{f : α → Bool | cost t f none = j} = #{f : α → Bool | cost t' f none = j} := by
  have key : ∑ f : α → Bool, (X : ℤ[X]) ^ cost t f none =
      ∑ f : α → Bool, (X : ℤ[X]) ^ cost t' f none := by
    obtain ⟨a1, a2, a3⟩ := gen_eq t ht
    obtain ⟨b1, b2, b3⟩ := gen_eq t' ht'
    rw [← hn] at b1 b2 b3
    rw [sum_cost, sum_cost]
    apply mul_left_cancel₀ (pow_ne_zero t.leaves.length (by exact_mod_cast (two_ne_zero : (2 : ℕ) ≠ 0) : (2 : ℤ[X]) ≠ 0))
    linear_combination a1 + a2 + a3 - b1 - b2 - b3
  have h := congrArg (fun p : ℤ[X] => p.coeff j) key
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at h
  have conv : ∀ u : RTree α, ∑ f : α → Bool, (if j = cost u f none then (1 : ℤ) else 0) =
      (#{f : α → Bool | cost u f none = j} : ℤ) := by
    intro u
    rw [Finset.sum_boole]
    simp only [eq_comm]
  rw [conv, conv] at h
  exact_mod_cast h

end RTree
end Parsimony
