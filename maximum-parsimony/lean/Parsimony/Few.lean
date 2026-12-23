import Parsimony.Lemma1

/-!
# Many lowering leaves force a rare state

This lemma is not in the written proof. If a character of score `k ≥ 1` has at least `2k - 1`
lowering leaves, then one of the two states occurs on at most `k` leaves. Such a character has
score at most `k` on *every* tree. So in the double counting only `2k - 2` lowering leaves have to
be allowed for, instead of `2k - 1`.
-/

set_option linter.unusedSectionVars false

namespace Parsimony
namespace RTree

variable {α : Type*} [DecidableEq α]

/-- number of lowering leaves -/
def L (t : RTree α) (f : α → Bool) (c : Option Bool) : ℤ :=
  (t.leaves.map fun v => if cost t (flip v f) c + 1 = cost t f c then (1 : ℤ) else 0).sum

/-- number of leaves with state `s` -/
def cnt (t : RTree α) (f : α → Bool) (s : Bool) : ℤ :=
  (t.leaves.map fun v => if f v = s then (1 : ℤ) else 0).sum

theorem cnt_node (l r : RTree α) (f : α → Bool) (s : Bool) :
    cnt (node l r) f s = cnt l f s + cnt r f s := by
  simp [cnt, leaves]

theorem L_node {l r : RTree α} (h : (node l r).leaves.Nodup) (f : α → Bool) (c : Option Bool) :
    L (node l r) f c = L l f (ctx c (up r f false) (up r f true)) +
      L r f (ctx c (up l f false) (up l f true)) := by
  have hd : ∀ v ∈ l.leaves, v ∉ r.leaves := fun v hv hv' =>
    (List.disjoint_of_nodup_append h) hv hv'
  unfold L
  rw [show (node l r).leaves = l.leaves ++ r.leaves from rfl, List.map_append, List.sum_append]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro v hv
    have hv' := hd v hv
    rw [cost_node_left, cost_node_left, up_flip_of_notMem hv', up_flip_of_notMem hv']
    split_ifs <;> omega
  · congr 1
    apply List.map_congr_left
    intro v hv
    have hv' : v ∉ l.leaves := fun h' => hd v h' hv
    rw [cost_node_right, cost_node_right, up_flip_of_notMem hv', up_flip_of_notMem hv']
    split_ifs <;> omega

/-! Four kinds of bounds. `x` is a cost, `K` a number of lowering leaves, `m`, `m'` are numbers
of leaves with a given state. -/

/-- One state is strictly best and the rest does not prefer the other one; `m` counts the leaves
with the other state. -/
def BA (x K m : ℤ) : Prop :=
  0 ≤ x ∧ (x = 0 → K = 0 ∧ m = 0) ∧ (1 ≤ x → K ≤ 2 * x - 1) ∧ (1 ≤ x → K = 2 * x - 1 → m ≤ x)

/-- One state is strictly best but the rest prefers the other one; `m` counts the leaves with the
best state, `m'` those with the other state. -/
def BB (x K m m' : ℤ) : Prop :=
  0 ≤ x ∧ K ≤ 2 * x + 1 ∧ (K = 2 * x + 1 → m ≤ x + 1 ∧ m' ≤ x) ∧ (K = 2 * x → m ≤ x + 1 ∨ m' ≤ x)

/-- Both states are equally good and the rest prefers one of them; `m` counts the leaves with the
other state. -/
def BC (x K m : ℤ) : Prop := 1 ≤ x ∧ K ≤ 2 * x - 1 ∧ (K = 2 * x - 1 → m ≤ x)

/-- Both states are equally good and the rest does not mind. -/
def BE (x K m m' : ℤ) : Prop :=
  1 ≤ x ∧ K ≤ 2 * x ∧ (K = 2 * x → m ≤ x ∧ m' ≤ x) ∧ (K = 2 * x - 1 → m ≤ x ∨ m' ≤ x)

section combine
variable {x K m m' y K' k k' z N M M' : ℤ}

theorem aa_a (h : BA x K m) (h' : BA y K' k) (hz : z = x + y) (hN : N = K + K') (hM : M = m + k) :
    BA z N M := by
  unfold BA at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem aa_b (h : BA x K m') (h' : BA y K' k') (hz : z = x + y) (hN : N = K + K')
    (hM : M' = m' + k') : BB z N M M' := by
  unfold BA BB at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem ac_a (h : BA x K m) (h' : BC y K' k) (hz : z = x + y) (hN : N = K + K') (hM : M = m + k) :
    BA z N M := by
  unfold BA BC at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem be_b (h : BB x K m m') (h' : BE y K' k k') (hz : z = x + y) (hN : N = K + K')
    (hM : M = m + k) (hM' : M' = m' + k') : BB z N M M' := by
  unfold BB BE at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem ab_c (h : BA x K m) (h' : BB y K' k k') (hz : z = x + y + 1) (hN : N = K + K')
    (hM : M = m + k) : BC z N M := by
  unfold BA BB BC at *; refine ⟨?_, ?_, ?_⟩ <;> omega

theorem bb_e (h : BB x K m m') (h' : BB y K' k' k) (hz : z = x + y + 1) (hN : N = K + K')
    (hM : M = m + k) (hM' : M' = m' + k') : BE z N M M' := by
  unfold BB BE at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem cc_c (h : BC x K m) (h' : BC y K' k) (hz : z = x + y) (hN : N = K + K') (_hM : M = m + k) :
    BC z N M := by
  unfold BC at *; refine ⟨?_, ?_, ?_⟩ <;> omega

theorem ee_e (h : BE x K m m') (h' : BE y K' k k') (hz : z = x + y) (hN : N = K + K')
    (hM : M = m + k) (hM' : M' = m' + k') : BE z N M M' := by
  unfold BE at *; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end combine

/-- The statement carried through the induction. `n0`, `n1` count the leaves with state `false`
and `true`. -/
def FewInv (e0 e1 : ℕ) (L0 L1 Lm n0 n1 : ℤ) : Prop :=
  (e1 = e0 + 1 ∧ BA e0 L0 n1 ∧ BB e0 L1 n0 n1 ∧ BA e0 Lm n1) ∨
  (e0 = e1 + 1 ∧ BA e1 L1 n0 ∧ BB e1 L0 n1 n0 ∧ BA e1 Lm n0) ∨
  (e0 = e1 ∧ BC e0 L0 n1 ∧ BC e0 L1 n0 ∧ BE e0 Lm n0 n1)

theorem fewInv (t : RTree α) (ht : t.leaves.Nodup) (f : α → Bool) :
    FewInv (up t f false) (up t f true) (L t f (some false)) (L t f (some true)) (L t f none)
      (cnt t f false) (cnt t f true) := by
  induction t with
  | leaf a =>
    unfold FewInv BA BB BC BE L cnt
    cases h : f a <;> simp [leaves, cost, up, h]
  | node l r ihl ihr =>
    have hl := ihl (List.Nodup.of_append_left ht)
    have hr := ihr (List.Nodup.of_append_right ht)
    clear ihl ihr
    rw [L_node ht, L_node ht, L_node ht, cnt_node, cnt_node]
    have hu0 : up (node l r) f false =
      min (up l f false + up r f false) (up l f true + up r f true + 1) := rfl
    have hu1 : up (node l r) f true =
      min (up l f true + up r f true) (up l f false + up r f false + 1) := rfl
    rw [hu0, hu1]
    clear hu0 hu1
    generalize up l f false = a0 at *
    generalize up l f true = a1 at *
    generalize up r f false = b0 at *
    generalize up r f true = b1 at *
    unfold FewInv at hl hr
    rcases hl with ⟨rfl, p, q, u⟩ | ⟨rfl, p, q, u⟩ | ⟨rfl, p, q, u⟩ <;>
      rcases hr with ⟨rfl, p', q', u'⟩ | ⟨rfl, p', q', u'⟩ | ⟨rfl, p', q', u'⟩ <;>
      simp only [ctx_f1, ctx_f2, ctx_f3, ctx_t1, ctx_t2, ctx_t3, ctx_n1, ctx_n2, ctx_n3]
    · exact Or.inl ⟨by omega, aa_a p p' (by omega) rfl rfl, aa_b u u' (by omega) rfl rfl,
        aa_a p p' (by omega) rfl rfl⟩
    · exact Or.inr (Or.inr ⟨by omega, ab_c u q' (by omega) rfl rfl,
        ab_c u' q (by omega) (by omega) (by omega), bb_e q q' (by omega) rfl rfl rfl⟩)
    · exact Or.inl ⟨by omega, ac_a p p' (by omega) rfl rfl, be_b q u' (by omega) rfl rfl rfl,
        ac_a u p' (by omega) rfl rfl⟩
    · exact Or.inr (Or.inr ⟨by omega, ab_c u' q (by omega) (by omega) (by omega),
        ab_c u q' (by omega) rfl rfl,
        bb_e q' q (by omega) (by omega) (by omega) (by omega)⟩)
    · exact Or.inr (Or.inl ⟨by omega, aa_a p p' (by omega) rfl rfl, aa_b u u' (by omega) rfl rfl,
        aa_a p p' (by omega) rfl rfl⟩)
    · refine Or.inr (Or.inl ⟨by omega, ac_a p q' (by omega) rfl rfl, ?_,
        ac_a u q' (by omega) rfl rfl⟩)
      refine be_b (y := (b0 : ℤ)) (K' := L r f none) (k := cnt r f true) (k' := cnt r f false) q ?_ (by omega) rfl rfl rfl
      unfold BE at u' ⊢; omega
    · exact Or.inl ⟨by omega, ac_a p' p (by omega) (by omega) (by omega),
        be_b q' u (by omega) (by omega) (by omega) (by omega),
        ac_a u' p (by omega) (by omega) (by omega)⟩
    · refine Or.inr (Or.inl ⟨by omega, ac_a p' q (by omega) (by omega) (by omega), ?_,
        ac_a u' q (by omega) (by omega) (by omega)⟩)
      refine be_b (y := (a0 : ℤ)) (K' := L l f none) (k := cnt l f true) (k' := cnt l f false) q' ?_ (by omega) (by omega) (by omega)
        (by omega)
      unfold BE at u ⊢; omega
    · exact Or.inr (Or.inr ⟨by omega, cc_c p p' (by omega) rfl rfl, cc_c q q' (by omega) rfl rfl,
        ee_e u u' (by omega) rfl rfl rfl⟩)

/-- At least `2 X - 1` lowering leaves force a state that occurs on at most `X` leaves. -/
theorem few (t : RTree α) (ht : t.leaves.Nodup) (f : α → Bool) (h1 : 1 ≤ cost t f none)
    (h2 : 2 * (cost t f none : ℤ) ≤ L t f none + 1) : ∃ s, cnt t f s ≤ cost t f none := by
  have h := fewInv t ht f
  simp only [FewInv, BA, BB, BC, BE] at h
  have hc : cost t f none = min (up t f false) (up t f true) := rfl
  rw [hc] at h1 h2 ⊢
  by_cases h3 : cnt t f false ≤ (min (up t f false) (up t f true) : ℕ)
  · exact ⟨false, h3⟩
  · refine ⟨true, ?_⟩; omega

/-- The score is at most the number of leaves with a given state. -/
theorem up_le_cnt (t : RTree α) (f : α → Bool) (s : Bool) : (up t f (!s) : ℤ) ≤ cnt t f s := by
  induction t with
  | leaf a => cases h : f a <;> cases s <;> simp [up, cnt, leaves, h]
  | node l r ihl ihr => rw [cnt_node]; simp only [up]; omega

theorem cost_le_cnt (t : RTree α) (f : α → Bool) (s : Bool) : (cost t f none : ℤ) ≤ cnt t f s := by
  have := up_le_cnt t f s
  cases s <;> simp only [cost, Bool.not_false, Bool.not_true] at * <;> omega

end RTree
end Parsimony
