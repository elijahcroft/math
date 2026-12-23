import Parsimony.Few
import Parsimony.Counting

/-!
# Splits

The edge above a vertex of a hanging tree cuts off the set of leaves below that vertex, a
*cluster*. Characters of score one are exactly the splits of the tree, and a binary tree is
determined by its clusters.
-/

set_option linter.unusedSectionVars false

namespace Parsimony
namespace RTree

variable {α : Type*}

/-- `S` is the set of leaves below some vertex of `t`. -/
def IsCl : RTree α → Set α → Prop
  | leaf a, S => S = {a}
  | node l r, S => S = {a | a ∈ (node l r).leaves} ∨ IsCl l S ∨ IsCl r S

theorem isCl_self (t : RTree α) : IsCl t {a | a ∈ t.leaves} := by
  cases t with
  | leaf a => ext x; simp [leaves]
  | node l r => exact Or.inl rfl

theorem exists_leaf (t : RTree α) : ∃ a, a ∈ t.leaves :=
  List.exists_mem_of_ne_nil _ (leaves_ne_nil t)

theorem mem_node {l r : RTree α} {a : α} : a ∈ (node l r).leaves ↔ a ∈ l.leaves ∨ a ∈ r.leaves := by
  simp [leaves]

theorem IsCl.sub {t : RTree α} {S : Set α} (h : IsCl t S) : ∀ a ∈ S, a ∈ t.leaves := by
  induction t with
  | leaf b => intro a ha; rw [show S = {b} from h] at ha; simpa [leaves] using ha
  | node l r ihl ihr =>
    intro a ha
    rcases h with h | h | h
    · rw [h] at ha; exact ha
    · exact mem_node.2 (Or.inl (ihl h a ha))
    · exact mem_node.2 (Or.inr (ihr h a ha))

theorem IsCl.nonempty {t : RTree α} {S : Set α} (h : IsCl t S) : ∃ a, a ∈ S := by
  induction t with
  | leaf b => exact ⟨b, by rw [show S = {b} from h]; rfl⟩
  | node l r ihl ihr =>
    rcases h with h | h | h
    · obtain ⟨a, ha⟩ := exists_leaf (node l r)
      exact ⟨a, by rw [h]; exact ha⟩
    · exact ihl h
    · exact ihr h

theorem nodup_left {l r : RTree α} (h : (node l r).leaves.Nodup) : l.leaves.Nodup :=
  List.Nodup.of_append_left h

theorem nodup_right {l r : RTree α} (h : (node l r).leaves.Nodup) : r.leaves.Nodup :=
  List.Nodup.of_append_right h

theorem nodup_disj {l r : RTree α} (h : (node l r).leaves.Nodup) {a : α} (ha : a ∈ l.leaves)
    (ha' : a ∈ r.leaves) : False :=
  (List.disjoint_of_nodup_append h) ha ha'

/-! ### Characters of cost zero and one -/

theorem up_eq_zero (t : RTree α) (f : α → Bool) (s : Bool) :
    up t f s = 0 ↔ ∀ a ∈ t.leaves, f a = s := by
  induction t generalizing s with
  | leaf a => simp [up, leaves]
  | node l r ihl ihr =>
    have h1 := ihl s
    have h2 := ihr s
    simp only [mem_node, or_imp, forall_and, ← h1, ← h2, up]
    omega

/-- A character of cost at most one cuts along one edge. -/
theorem cluster_of_up_le_one (t : RTree α) (f : α → Bool) (s : Bool) (h : up t f s ≤ 1) :
    (∀ a ∈ t.leaves, f a = s) ∨ ∃ S, IsCl t S ∧ ∀ a ∈ t.leaves, (f a = !s) ↔ a ∈ S := by
  induction t with
  | leaf a =>
    by_cases hf : f a = s
    · left; simpa [leaves] using hf
    · right
      refine ⟨{a}, rfl, ?_⟩
      have : f a = !s := by cases h1 : f a <;> cases s <;> simp_all
      simpa [leaves] using this
  | node l r ihl ihr =>
    by_cases h0 : up l f (!s) + up r f (!s) = 0
    · right
      refine ⟨_, Or.inl rfl, fun a ha => ⟨fun _ => ha, fun _ => ?_⟩⟩
      rcases mem_node.1 ha with ha | ha
      · exact (up_eq_zero l f (!s)).1 (by omega) a ha
      · exact (up_eq_zero r f (!s)).1 (by omega) a ha
    · have h1 : up l f s + up r f s ≤ 1 := by simp only [up] at h; omega
      by_cases hl : up l f s = 0
      · have hl' := (up_eq_zero l f s).1 hl
        rcases ihr (by omega) with hr | ⟨S, hS, hS'⟩
        · left; intro a ha
          rcases mem_node.1 ha with ha | ha
          · exact hl' a ha
          · exact hr a ha
        · right
          refine ⟨S, Or.inr (Or.inr hS), fun a ha => ?_⟩
          by_cases har : a ∈ r.leaves
          · exact hS' a har
          · have : a ∈ l.leaves := (mem_node.1 ha).resolve_right har
            rw [hl' a this]
            constructor
            · intro h; cases s <;> simp at h
            · intro h; exact absurd (hS.sub a h) har
      · have hr' := (up_eq_zero r f s).1 (by omega)
        rcases ihl (by omega) with hl | ⟨S, hS, hS'⟩
        · left; intro a ha
          rcases mem_node.1 ha with ha | ha
          · exact hl a ha
          · exact hr' a ha
        · right
          refine ⟨S, Or.inr (Or.inl hS), fun a ha => ?_⟩
          by_cases hal : a ∈ l.leaves
          · exact hS' a hal
          · have : a ∈ r.leaves := (mem_node.1 ha).resolve_left hal
            rw [hr' a this]
            constructor
            · intro h; cases s <;> simp at h
            · intro h; exact absurd (hS.sub a h) hal

/-- Every split of the tree has cost at most one. -/
theorem up_le_one_of_cluster (t : RTree α) (ht : t.leaves.Nodup) (f : α → Bool) (s : Bool)
    (S : Set α) (hS : IsCl t S) (hf : ∀ a ∈ t.leaves, (f a = !s) ↔ a ∈ S) : up t f s ≤ 1 := by
  induction t with
  | leaf a => simp only [up]; split_ifs <;> omega
  | node l r ihl ihr =>
    have key : ∀ (u : RTree α), (∀ a ∈ u.leaves, a ∈ (node l r).leaves) →
        (∀ a ∈ u.leaves, a ∉ S) → up u f s = 0 := by
      intro u hu hu'
      rw [up_eq_zero]
      intro a ha
      by_contra hne
      have : f a = !s := by cases h1 : f a <;> cases s <;> simp_all
      exact hu' a ha ((hf a (hu a ha)).1 this)
    rcases hS with hS | hS | hS
    · have h1 : up l f (!s) = 0 := (up_eq_zero _ _ _).2 fun a ha =>
        (hf a (mem_node.2 (Or.inl ha))).2 (by rw [hS]; exact mem_node.2 (Or.inl ha))
      have h2 : up r f (!s) = 0 := (up_eq_zero _ _ _).2 fun a ha =>
        (hf a (mem_node.2 (Or.inr ha))).2 (by rw [hS]; exact mem_node.2 (Or.inr ha))
      simp only [up]; omega
    · have h1 := ihl (nodup_left ht) hS fun a ha => hf a (mem_node.2 (Or.inl ha))
      have h2 := key r (fun a ha => mem_node.2 (Or.inr ha))
        fun a ha hS' => nodup_disj ht (hS.sub a hS') ha
      simp only [up]; omega
    · have h1 := ihr (nodup_right ht) hS fun a ha => hf a (mem_node.2 (Or.inr ha))
      have h2 := key l (fun a ha => mem_node.2 (Or.inl ha))
        fun a ha hS' => nodup_disj ht ha (hS.sub a hS')
      simp only [up]; omega

/-! ### A binary tree is determined by its clusters -/

/-- Equality of hanging trees up to exchanging the two branches at any vertices. -/
inductive Same : RTree α → RTree α → Prop
  | leaf (a : α) : Same (leaf a) (leaf a)
  | node {l r l' r' : RTree α} : Same l l' → Same r r' → Same (node l r) (node l' r')
  | swap {l r l' r' : RTree α} : Same l r' → Same r l' → Same (node l r) (node l' r')

theorem isCl_swap {l r : RTree α} {S : Set α} (h : IsCl (node l r) S) : IsCl (node r l) S := by
  rcases h with h | h | h
  · left; rw [h]; ext a; simp only [Set.mem_ofPred_eq, mem_node, or_comm]
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem same_aux {l r l' r' : RTree α} (ht : (node l r).leaves.Nodup)
    (ht' : (node l' r').leaves.Nodup)
    (hs : ∀ a, a ∈ (node l r).leaves ↔ a ∈ (node l' r').leaves)
    (hc : ∀ S, IsCl (node l r) S → IsCl (node l' r') S)
    (h1 : ∀ a ∈ l.leaves, a ∈ l'.leaves) :
    (∀ a, a ∈ l.leaves ↔ a ∈ l'.leaves) ∧ (∀ a, a ∈ r.leaves ↔ a ∈ r'.leaves) ∧
    (∀ S, IsCl l S → IsCl l' S) ∧ (∀ S, IsCl r S → IsCl r' S) := by
  obtain ⟨x, hx⟩ := exists_leaf l
  obtain ⟨y, hy⟩ := exists_leaf r
  obtain ⟨y', hy'⟩ := exists_leaf r'
  have h2 : ∀ a ∈ r.leaves, a ∈ r'.leaves := by
    rcases hc _ (Or.inr (Or.inr (isCl_self r))) with h | h | h
    · exfalso
      have : x ∈ {a | a ∈ r.leaves} := by rw [h]; exact (hs x).1 (mem_node.2 (Or.inl hx))
      exact nodup_disj ht hx this
    · exfalso
      rcases mem_node.1 ((hs y').2 (mem_node.2 (Or.inr hy'))) with h' | h'
      · exact nodup_disj ht' (h1 _ h') hy'
      · exact nodup_disj ht' (h.sub y' h') hy'
    · exact h.sub
  have e1 : ∀ a, a ∈ l.leaves ↔ a ∈ l'.leaves := fun a => ⟨h1 a, fun ha =>
    ((mem_node.1 ((hs a).2 (mem_node.2 (Or.inl ha)))).resolve_right
      fun h => nodup_disj ht' ha (h2 a h))⟩
  have e2 : ∀ a, a ∈ r.leaves ↔ a ∈ r'.leaves := fun a => ⟨h2 a, fun ha =>
    ((mem_node.1 ((hs a).2 (mem_node.2 (Or.inr ha)))).resolve_left
      fun h => nodup_disj ht' (h1 a h) ha)⟩
  refine ⟨e1, e2, fun S hS => ?_, fun S hS => ?_⟩
  · rcases hc S (Or.inr (Or.inl hS)) with h | h | h
    · exfalso
      have : y ∈ S := by rw [h]; exact (hs y).1 (mem_node.2 (Or.inr hy))
      exact nodup_disj ht (hS.sub y this) hy
    · exact h
    · exfalso
      obtain ⟨z, hz⟩ := hS.nonempty
      exact nodup_disj ht' (h1 z (hS.sub z hz)) (h.sub z hz)
  · rcases hc S (Or.inr (Or.inr hS)) with h | h | h
    · exfalso
      have : x ∈ S := by rw [h]; exact (hs x).1 (mem_node.2 (Or.inl hx))
      exact nodup_disj ht hx (hS.sub x this)
    · exfalso
      obtain ⟨z, hz⟩ := hS.nonempty
      exact nodup_disj ht' (h.sub z hz) (h2 z (hS.sub z hz))
    · exact h

theorem same_of_clusters (t t' : RTree α) (ht : t.leaves.Nodup) (ht' : t'.leaves.Nodup)
    (hs : ∀ a, a ∈ t.leaves ↔ a ∈ t'.leaves) (hc : ∀ S, IsCl t S → IsCl t' S) : Same t t' := by
  induction t generalizing t' with
  | leaf a =>
    cases t' with
    | leaf b =>
      have : a = b := by simpa [leaves] using hs a
      subst this; exact Same.leaf a
    | node l' r' =>
      exfalso
      obtain ⟨x, hx⟩ := exists_leaf l'
      obtain ⟨y, hy⟩ := exists_leaf r'
      have hx' := (hs x).2 (mem_node.2 (Or.inl hx))
      have hy' := (hs y).2 (mem_node.2 (Or.inr hy))
      simp only [leaves, List.mem_singleton] at hx' hy'
      subst hx'; subst hy'
      exact nodup_disj ht' hx hy
  | node l r ihl ihr =>
    cases t' with
    | leaf a =>
      exfalso
      obtain ⟨x, hx⟩ := exists_leaf l
      obtain ⟨y, hy⟩ := exists_leaf r
      have hx' := (hs x).1 (mem_node.2 (Or.inl hx))
      have hy' := (hs y).1 (mem_node.2 (Or.inr hy))
      simp only [leaves, List.mem_singleton] at hx' hy'
      subst hx'; subst hy'
      exact nodup_disj ht hx hy
    | node l' r' =>
      rcases hc _ (Or.inr (Or.inl (isCl_self l))) with h | h | h
      · exfalso
        obtain ⟨y, hy⟩ := exists_leaf r
        have : y ∈ {a | a ∈ l.leaves} := by rw [h]; exact (hs y).1 (mem_node.2 (Or.inr hy))
        exact nodup_disj ht this hy
      · obtain ⟨e1, e2, c1, c2⟩ := same_aux ht ht' hs hc h.sub
        exact Same.node (ihl l' (nodup_left ht) (nodup_left ht') e1 c1)
          (ihr r' (nodup_right ht) (nodup_right ht') e2 c2)
      · have ht2 : (node r' l').leaves.Nodup := by
          simp only [leaves] at ht' ⊢; exact List.nodup_append_comm.1 ht'
        obtain ⟨e1, e2, c1, c2⟩ := same_aux ht ht2
          (fun a => by rw [hs a, mem_node, mem_node, or_comm])
          (fun S hS => isCl_swap (hc S hS)) h.sub
        exact Same.swap (ihl r' (nodup_left ht) (nodup_right ht') e1 c1)
          (ihr l' (nodup_right ht) (nodup_left ht') e2 c2)

/-! ### Whole trees, drawn from a leaf `o` -/

/-- The score of the whole tree that consists of the leaf `o` and the tree `b` hanging from it. -/
def score (o : α) (b : RTree α) (f : α → Bool) : ℕ := up b f (f o)

theorem score_eq_cost (o : α) (b : RTree α) (f : α → Bool) :
    score o b f = cost (node (leaf o) b) f none := by
  have h1 := up_false_le b f
  have h2 := up_true_le b f
  unfold score cost
  cases h : f o <;> simp only [up, h] <;> simp <;> omega

/-- `o` and the leaves of `b` are all labels, each used once. -/
def Full (o : α) (b : RTree α) : Prop :=
  (o :: b.leaves).Nodup ∧ ∀ a, a ∈ o :: b.leaves

variable [Fintype α] [DecidableEq α]

theorem Full.length {o : α} {b : RTree α} (h : Full o b) :
    (node (leaf o) b).leaves.length = Fintype.card α := by
  rw [show (node (leaf o) b).leaves = o :: b.leaves from rfl, ← List.toFinset_card_of_nodup h.1]
  rw [show (o :: b.leaves).toFinset = Finset.univ from Finset.eq_univ_iff_forall.2 fun a =>
    List.mem_toFinset.2 (h.2 a)]
  exact Finset.card_univ

theorem Full.sum_eq {o : α} {b : RTree α} (h : Full o b) (g : α → ℤ) :
    ∑ v, g v = ((node (leaf o) b).leaves.map g).sum := by
  rw [show (node (leaf o) b).leaves = o :: b.leaves from rfl, ← List.sum_toFinset g h.1]
  rw [show (o :: b.leaves).toFinset = Finset.univ from Finset.eq_univ_iff_forall.2 fun a =>
    List.mem_toFinset.2 (h.2 a)]

theorem Full.toFinset {o : α} {b : RTree α} (h : Full o b) :
    (node (leaf o) b).leaves.toFinset = Finset.univ :=
  Finset.eq_univ_iff_forall.2 fun a => List.mem_toFinset.2 (h.2 a)

theorem Full.card_eq {o : α} {b : RTree α} (h : Full o b) (p : α → Prop) [DecidablePred p] :
    (Finset.card {a | p a} : ℤ) =
      ((node (leaf o) b).leaves.map fun a => if p a then (1 : ℤ) else 0).sum := by
  rw [← h.sum_eq, Finset.sum_boole]

/-- Everything the counting arguments need holds for the score of a whole tree. -/
theorem Full.nice {o : α} {b : RTree α} (h : Full o b) : Nice (score o b) := by
  have hnd : (node (leaf o) b).leaves.Nodup := h.1
  have hfun : score o b = fun f => cost (node (leaf o) b) f none := funext (score_eq_cost o b)
  have hlen := h.length
  have hS : ∀ f, ∑ v, (1 - ((score o b (flip v f) : ℤ) - score o b f)) =
      S (node (leaf o) b) f none := by
    intro f; rw [h.sum_eq, hfun]; rfl
  refine ⟨fun v f => ?_, fun f => ?_, fun f => ?_, fun f h1 h2 => ?_, fun f s => ?_,
    fun f h1 h2 => ?_⟩
  · rw [hfun]; exact cost_flip_le _ hnd v f none
  · unfold score
    rw [up_eq_zero]
    constructor
    · intro hc
      have : ∀ a, f a = f o := by
        intro a
        rcases List.mem_cons.1 (h.2 a) with ha | ha
        · rw [ha]
        · exact hc a ha
      intro a a'; rw [this a, this a']
    · intro hc a _; exact hc a o
  · rw [hS, hfun]; exact S_le _ _ hnd f
  · rw [hS]
    rw [hfun] at h1 h2 ⊢
    exact S_lt _ _ hnd f h1 (by rw [hlen]; exact h2)
  · have := cost_le_cnt (node (leaf o) b) f s
    rw [cnt, ← h.card_eq fun a => f a = s] at this
    rw [hfun]; exact_mod_cast this
  · rw [hfun] at h1 h2 ⊢
    have h3 := h.card_eq fun v => cost (node (leaf o) b) (flip v f) none + 1 =
      cost (node (leaf o) b) f none
    obtain ⟨s, hs⟩ := few _ hnd f h1 (by unfold L; rw [← h3]; exact_mod_cast h2)
    refine ⟨s, ?_⟩
    rw [cnt, ← h.card_eq fun a => f a = s] at hs
    exact_mod_cast hs

/-- If the trees differ, some split of the first is not a split of the second. -/
theorem exists_split {o : α} {b b' : RTree α} (h : Full o b) (h' : Full o b') (hne : ¬ Same b b') :
    ∃ f, score o b f ≤ 1 ∧ 2 ≤ score o b' f := by
  classical
  have hb := List.nodup_cons.1 h.1
  have hb' := List.nodup_cons.1 h'.1
  have hs : ∀ a, a ∈ b.leaves ↔ a ∈ b'.leaves := by
    intro a
    have h1 := h.2 a
    have h2 := h'.2 a
    rw [List.mem_cons] at h1 h2
    constructor
    · intro ha; exact h2.resolve_left fun e => hb.1 (e ▸ ha)
    · intro ha; exact h1.resolve_left fun e => hb'.1 (e ▸ ha)
  have hS : ∃ S, IsCl b S ∧ ¬ IsCl b' S := by
    by_contra hc
    push Not at hc
    exact hne (same_of_clusters b b' hb.2 hb'.2 hs hc)
  obtain ⟨S, hS, hS'⟩ := hS
  refine ⟨fun a => decide (a ∈ S), ?_, ?_⟩
  · have ho : decide (o ∈ S) = false := decide_eq_false fun hh => hb.1 (hS.sub o hh)
    change up b (fun a => decide (a ∈ S)) (decide (o ∈ S)) ≤ 1
    rw [ho]
    exact up_le_one_of_cluster b hb.2 _ _ S hS fun a _ => by simp
  · have ho : decide (o ∈ S) = false := decide_eq_false fun hh => hb.1 (hS.sub o hh)
    by_contra hlt
    change ¬ 2 ≤ up b' (fun a => decide (a ∈ S)) (decide (o ∈ S)) at hlt
    rw [ho] at hlt
    rcases cluster_of_up_le_one b' _ _ (by omega : up b' (fun a => decide (a ∈ S)) false ≤ 1)
      with hz | ⟨R, hR, hR'⟩
    · obtain ⟨a, ha⟩ := hS.nonempty
      have := hz a ((hs a).1 (hS.sub a ha))
      simp [ha] at this
    · apply hS'
      have : S = R := by
        ext a
        constructor
        · intro ha; exact (hR' a ((hs a).1 (hS.sub a ha))).1 (by simp [ha])
        · intro ha; simpa using (hR' a (hR.sub a ha)).2 ha
      rw [this]; exact hR

end RTree
end Parsimony
