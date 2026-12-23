import Parsimony.Defs

/-!
# Lemma 1: how many leaves are neutral or lowering

For a character `f` with score `X`, every leaf `v` contributes `1 - (X(f with v changed) - X(f))`,
which is 0, 1 or 2 for a raising, neutral or lowering leaf. The sum `S` satisfies `S ≤ 4 X`, and
if `X ≥ 1` and there are at least `4 X + 1` leaves, then `S ≤ 4 X - 1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Parsimony
namespace RTree

variable {α : Type*} [DecidableEq α]

/-- The situation in which a subtree finds itself, when its sibling has costs `b0`, `b1`
and the whole is in situation `c`. -/
def ctx (c : Option Bool) (b0 b1 : ℕ) : Option Bool :=
  let u0 := b0 + (if c = some true then 1 else 0)
  let u1 := b1 + (if c = some false then 1 else 0)
  if u0 < u1 then some false else if u1 < u0 then some true else none

/-- The part of the cost that does not depend on the subtree. -/
def rest (c : Option Bool) (b0 b1 : ℕ) : ℕ :=
  min (b0 + (if c = some true then 1 else 0)) (b1 + (if c = some false then 1 else 0))

theorem cost_node_left (l r : RTree α) (f : α → Bool) (c : Option Bool) :
    cost (node l r) f c = rest c (up r f false) (up r f true) +
      cost l f (ctx c (up r f false) (up r f true)) := by
  have h1 := up_false_le l f
  have h2 := up_true_le l f
  rcases c with _ | _ | _ <;> simp only [cost, up, rest, ctx, Bool.not_false, Bool.not_true] <;>
    simp <;> split_ifs <;> simp only [cost] <;> omega

theorem cost_node_right (l r : RTree α) (f : α → Bool) (c : Option Bool) :
    cost (node l r) f c = rest c (up l f false) (up l f true) +
      cost r f (ctx c (up l f false) (up l f true)) := by
  have h1 := up_false_le r f
  have h2 := up_true_le r f
  rcases c with _ | _ | _ <;> simp only [cost, up, rest, ctx, Bool.not_false, Bool.not_true] <;>
    simp <;> split_ifs <;> simp only [cost] <;> omega

section ctx
variable (b : ℕ)
theorem ctx_f1 : ctx (some false) b (b + 1) = some false := by simp [ctx]; omega
theorem ctx_f2 : ctx (some false) (b + 1) b = none := by simp [ctx]
theorem ctx_f3 : ctx (some false) b b = some false := by simp [ctx]
theorem ctx_t1 : ctx (some true) b (b + 1) = none := by simp [ctx]
theorem ctx_t2 : ctx (some true) (b + 1) b = some true := by unfold ctx; simp only [ite_true, reduceCtorEq, ite_false, Option.some.injEq, Bool.true_eq_false]; split_ifs <;> first | rfl | omega
theorem ctx_t3 : ctx (some true) b b = some true := by simp [ctx]
theorem ctx_n1 : ctx none b (b + 1) = some false := by simp [ctx]
theorem ctx_n2 : ctx none (b + 1) b = some true := by simp [ctx]
theorem ctx_n3 : ctx none b b = none := by simp [ctx]
end ctx

/-- The sum over all leaves `v` of `1 - (change of the cost when `v` is flipped)`. -/
def S (t : RTree α) (f : α → Bool) (c : Option Bool) : ℤ :=
  (t.leaves.map fun v => 1 - ((cost t (flip v f) c : ℤ) - cost t f c)).sum

theorem up_flip_of_notMem {t : RTree α} {v : α} (h : v ∉ t.leaves) (f : α → Bool) (s : Bool) :
    up t (flip v f) s = up t f s :=
  up_congr t (fun a ha => flip_ne (by rintro rfl; exact h ha) f) s

theorem S_node {l r : RTree α} (h : (node l r).leaves.Nodup) (f : α → Bool) (c : Option Bool) :
    S (node l r) f c = S l f (ctx c (up r f false) (up r f true)) +
      S r f (ctx c (up l f false) (up l f true)) := by
  have hd : ∀ v ∈ l.leaves, v ∉ r.leaves := fun v hv hv' =>
    (List.disjoint_of_nodup_append h) hv hv'
  unfold S
  rw [show (node l r).leaves = l.leaves ++ r.leaves from rfl, List.map_append, List.sum_append]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro v hv
    have hv' := hd v hv
    rw [cost_node_left, cost_node_left, up_flip_of_notMem hv', up_flip_of_notMem hv']
    omega
  · congr 1
    apply List.map_congr_left
    intro v hv
    have hv' : v ∉ l.leaves := fun h' => hd v h' hv
    rw [cost_node_right, cost_node_right, up_flip_of_notMem hv', up_flip_of_notMem hv']
    omega

/-- Bounds when one state is strictly best at the top (cost `x` for it, `x + 1` for the other). -/
def InvOne (x Sx Sy Sm n : ℤ) : Prop :=
  Sx ≤ 4 * x ∧ (1 ≤ x → Sx ≤ 4 * x - 1) ∧
  Sy ≤ 4 * x + 2 ∧ (Sy = 4 * x + 2 → n ≤ Sy) ∧
  ((n = 1 ∧ Sm = 1 ∧ x = 0) ∨ (Sm ≤ 4 * x ∧ (1 ≤ x → Sm = 4 * x → n ≤ Sm)))

/-- Bounds when both states are equally good at the top (cost `x`). -/
def InvTwo (x S0 S1 Sm n : ℤ) : Prop :=
  1 ≤ x ∧ S0 ≤ 4 * x - 1 ∧ (S0 = 4 * x - 1 → n ≤ S0) ∧
  S1 ≤ 4 * x - 1 ∧ (S1 = 4 * x - 1 → n ≤ S1) ∧
  Sm ≤ 4 * x ∧ (Sm = 4 * x → n ≤ Sm)

/-- The statement carried through the induction. -/
def Inv (e0 e1 S0 S1 Sm n : ℤ) : Prop :=
  (e1 = e0 + 1 ∧ InvOne e0 S0 S1 Sm n) ∨ (e0 = e1 + 1 ∧ InvOne e1 S1 S0 Sm n) ∨
  (e0 = e1 ∧ InvTwo e0 S0 S1 Sm n)

theorem inv (t : RTree α) (ht : t.leaves.Nodup) (f : α → Bool) :
    Inv (up t f false) (up t f true) (S t f (some false)) (S t f (some true)) (S t f none)
      t.leaves.length ∧ 1 ≤ t.leaves.length := by
  induction t with
  | leaf a =>
    unfold Inv InvOne InvTwo S
    cases h : f a <;> simp [leaves, cost, up, h]
  | node l r ihl ihr =>
    have hl := ihl (List.Nodup.of_append_left ht)
    have hr := ihr (List.Nodup.of_append_right ht)
    clear ihl ihr
    rw [S_node ht, S_node ht, S_node ht]
    have hn : ((node l r).leaves.length : ℤ) = l.leaves.length + r.leaves.length := by
      simp [leaves]
    have hu0 : up (node l r) f false =
      min (up l f false + up r f false) (up l f true + up r f true + 1) := rfl
    have hu1 : up (node l r) f true =
      min (up l f true + up r f true) (up l f false + up r f false + 1) := rfl
    refine ⟨?_, by simp [leaves]; omega⟩
    rw [hn, hu0, hu1]
    obtain ⟨hl, hl1⟩ := hl
    obtain ⟨hr, hr1⟩ := hr
    generalize up l f false = a0 at *
    generalize up l f true = a1 at *
    generalize up r f false = b0 at *
    generalize up r f true = b1 at *
    generalize l.leaves.length = nl at *
    generalize r.leaves.length = nr at *
    unfold Inv at hl hr
    rcases hl with ⟨ha, hl⟩ | ⟨ha, hl⟩ | ⟨ha, hl⟩ <;> rcases hr with ⟨hb, hr⟩ | ⟨hb, hr⟩ | ⟨hb, hr⟩ <;>
      norm_cast at ha hb <;> subst ha <;> subst hb <;>
      simp only [ctx_f1, ctx_f2, ctx_f3, ctx_t1, ctx_t2, ctx_t3, ctx_n1, ctx_n2, ctx_n3] <;>
      simp only [InvOne, InvTwo] at hl hr <;> simp only [Inv, InvOne, InvTwo]
    · refine Or.inl ⟨by omega, ?_⟩; omega
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩); omega
    · refine Or.inl ⟨by omega, ?_⟩; omega
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩); omega
    · refine Or.inr (Or.inl ⟨by omega, ?_⟩); omega
    · refine Or.inr (Or.inl ⟨by omega, ?_⟩); omega
    · refine Or.inl ⟨by omega, ?_⟩; omega
    · refine Or.inr (Or.inl ⟨by omega, ?_⟩); omega
    · refine Or.inr (Or.inr ⟨trivial, ?_⟩); omega

/-- **Lemma 1(a).** -/
theorem S_le (l r : RTree α) (ht : (node l r).leaves.Nodup) (f : α → Bool) :
    S (node l r) f none ≤ 4 * (cost (node l r) f none : ℤ) := by
  obtain ⟨h, h1⟩ := inv (node l r) ht f
  have hl := List.length_pos_iff.2 (leaves_ne_nil l)
  have hr := List.length_pos_iff.2 (leaves_ne_nil r)
  have hn : (node l r).leaves.length = l.leaves.length + r.leaves.length := by simp [leaves]
  simp only [Inv, InvOne, InvTwo] at h
  have hc : (cost (node l r) f none : ℤ) =
    min (up (node l r) f false : ℤ) (up (node l r) f true : ℤ) := by simp [cost]
  rw [hc]
  omega

/-- **Lemma 1(c).** -/
theorem S_lt (l r : RTree α) (ht : (node l r).leaves.Nodup) (f : α → Bool)
    (h1 : 1 ≤ cost (node l r) f none)
    (h2 : 4 * cost (node l r) f none + 1 ≤ (node l r).leaves.length) :
    S (node l r) f none ≤ 4 * (cost (node l r) f none : ℤ) - 1 := by
  obtain ⟨h, -⟩ := inv (node l r) ht f
  have hl := List.length_pos_iff.2 (leaves_ne_nil l)
  have hr := List.length_pos_iff.2 (leaves_ne_nil r)
  have hn : (node l r).leaves.length = l.leaves.length + r.leaves.length := by simp [leaves]
  simp only [Inv, InvOne, InvTwo] at h
  have hc : cost (node l r) f none =
    min (up (node l r) f false) (up (node l r) f true) := rfl
  rw [hc] at h1 h2 ⊢
  omega

/-- Changing the state of one leaf changes every cost by at most one. -/
theorem up_flip_le (t : RTree α) (ht : t.leaves.Nodup) (v : α) (f : α → Bool) (s : Bool) :
    up t (flip v f) s ≤ up t f s + 1 := by
  induction t generalizing s with
  | leaf a => simp only [up]; split <;> split <;> omega
  | node l r ihl ihr =>
    by_cases hv : v ∈ l.leaves
    · have hv' : v ∉ r.leaves := (List.disjoint_of_nodup_append ht) hv
      have := ihl (List.Nodup.of_append_left ht)
      simp only [up, up_flip_of_notMem hv']
      have h1 := this s
      have h2 := this (!s)
      omega
    · have := ihr (List.Nodup.of_append_right ht)
      simp only [up, up_flip_of_notMem hv]
      have h1 := this s
      have h2 := this (!s)
      omega

theorem cost_flip_le (t : RTree α) (ht : t.leaves.Nodup) (v : α) (f : α → Bool) (c : Option Bool) :
    cost t (flip v f) c ≤ cost t f c + 1 := by
  have h1 := up_flip_le t ht v f false
  have h2 := up_flip_le t ht v f true
  rcases c with _ | _ | _ <;> simp only [cost] <;> omega

end RTree
end Parsimony
