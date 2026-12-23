import LaplacianEnergy.Extra
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# An infinite family: the gap `2(n - α) - LE` is unbounded

For a number `m`, let `r = C(m-2, 2)`. The graph `G m` is the Kneser graph `K(m,2)` (the pairs
from an `m`-element set, joined when disjoint; it is `r`-regular) together with two copies of the
complete graph on `r - 1` vertices. The copy number `k` is attached by a single edge, from its
vertex `0` to the pair `{0, k+1}`.

For `m ≥ 9` the graph is connected and `2(n - α(G)) - LE(G) ≥ 2m - 6`.
-/

open Finset

namespace LaplacianEnergy.Family

variable (m : ℕ)

/-- The degree of the Kneser graph `K(m,2)`. -/
def r : ℕ := (m - 2).choose 2

/-- The two-element subsets of an `m`-element set. -/
abbrev Pair := {s : Finset (Fin m) // s.card = 2}

/-- The pairs, and two groups of `r - 1`. -/
abbrev Vert := Pair m ⊕ (Fin 2 × Fin (r m - 1))

/-- The pair `{0, k+1}`, to which the `k`-th complete graph is attached. -/
def anchor (k : Fin 2) : Finset (Fin m) := univ.filter fun a => a.1 = 0 ∨ a.1 = k.1 + 1

/-- When two vertices are joined. -/
def adj : Vert m → Vert m → Prop
  | .inl s, .inl t => Disjoint s.1 t.1
  | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2
  | .inl s, .inr q => q.2.1 = 0 ∧ s.1 = anchor m q.1
  | .inr p, .inl t => p.2.1 = 0 ∧ t.1 = anchor m p.1

instance : DecidableRel (adj m) := fun x y => by
  rcases x with s | p <;> rcases y with t | q <;> unfold adj <;> infer_instance

/-- The graph: `K(m,2)` with two copies of `K_{r-1}`, each attached by one edge. -/
def G : SimpleGraph (Vert m) where
  Adj := adj m
  symm := ⟨by
    rintro (s | p) (t | q) h
    · exact Disjoint.symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (s | p) h
    · have h0 : s.1 = ∅ := disjoint_self.1 h
      have := s.2
      simp [h0] at this
    · exact h.2 rfl⟩

instance : DecidableRel (G m).Adj := inferInstanceAs (DecidableRel (adj m))

variable {m}

/-! ### Basic counting -/

theorem anchor_eq (hm : 3 ≤ m) (k : Fin 2) :
    anchor m k = {⟨0, by omega⟩, ⟨k.1 + 1, by omega⟩} := by
  ext a
  simp only [anchor, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]

theorem anchor_card (hm : 3 ≤ m) (k : Fin 2) : (anchor m k).card = 2 := by
  rw [anchor_eq hm k]
  exact card_pair (Fin.ne_of_val_ne (Nat.succ_ne_zero _).symm)

/-- The two complete graphs are attached at different pairs. -/
theorem anchor_ne (hm : 3 ≤ m) : anchor m 0 ≠ anchor m 1 := by
  intro h
  have h1 : (⟨1, by omega⟩ : Fin m) ∈ anchor m 0 := by simp [anchor]
  rw [h] at h1
  simp [anchor] at h1

theorem r_ge (hm : 9 ≤ m) : 21 ≤ r m := by
  unfold r
  calc 21 = Nat.choose 7 2 := by decide
    _ ≤ (m - 2).choose 2 := Nat.choose_le_choose 2 (by omega)

theorem card_pair_type : Fintype.card (Pair m) = m.choose 2 := by
  simp [Fintype.card_finset_len]

theorem card_vert : Fintype.card (Vert m) = m.choose 2 + 2 * (r m - 1) := by
  simp [Fintype.card_finset_len]

/-- The number of pairs disjoint from a given pair. -/
theorem card_disjoint (s : Pair m) :
    #(univ.filter fun t : Pair m => Disjoint s.1 t.1) = r m := by
  have h : (univ.filter fun t : Pair m => Disjoint s.1 t.1).map (Function.Embedding.subtype _)
      = powersetCard 2 (s.1ᶜ) := by
    ext t
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply,
      mem_powersetCard]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨subset_compl_iff_disjoint_left.2 hu, u.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨t, h2⟩, subset_compl_iff_disjoint_left.1 h1, rfl⟩
  rw [← card_map, h, card_powersetCard, card_compl, s.2, Fintype.card_fin, r]

/-- Two different pairs meet in one point, unless they are disjoint. -/
theorem card_inter (s t : Pair m) (hne : s ≠ t) :
    #(s.1 ∩ t.1) = if Disjoint s.1 t.1 then 0 else 1 := by
  split_ifs with h
  · rw [disjoint_iff_inter_eq_empty.1 h, card_empty]
  · have h1 : 0 < #(s.1 ∩ t.1) := card_pos.2 (not_disjoint_iff_nonempty_inter.1 h)
    have h2 : #(s.1 ∩ t.1) ≤ 2 := (card_le_card inter_subset_left).trans (le_of_eq s.2)
    have h3 : #(s.1 ∩ t.1) ≠ 2 := by
      intro h3
      apply hne
      have h4 : s.1 ∩ t.1 = s.1 := eq_of_subset_of_card_le inter_subset_left (by rw [h3, s.2])
      have h5 : s.1 ⊆ t.1 := by rw [← h4]; exact inter_subset_right
      exact Subtype.ext (eq_of_subset_of_card_le h5 (by rw [s.2, t.2]))
    omega

/-! ### Degrees -/

theorem degree_inl (hm : 9 ≤ m) (s : Pair m) : (G m).degree (.inl s) =
    r m + ((if s.1 = anchor m 0 then 1 else 0) + (if s.1 = anchor m 1 then 1 else 0)) := by
  have hr := r_ge hm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_toLeft_add_card_toRight]
  congr 1
  · have h : ((G m).neighborFinset (.inl s)).toLeft
        = univ.filter fun t : Pair m => Disjoint s.1 t.1 := by
      ext t
      simp only [mem_toLeft, SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]
      exact Iff.rfl
    rw [h]
    exact card_disjoint s
  · have h : ((G m).neighborFinset (.inl s)).toRight
        = univ.filter fun q : Fin 2 × Fin (r m - 1) => q.2.1 = 0 ∧ s.1 = anchor m q.1 := by
      ext q
      simp only [mem_toRight, SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]
      exact Iff.rfl
    rw [h, card_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : ∀ P : Prop, [Decidable P] →
        (∑ i : Fin (r m - 1), if i.1 = 0 ∧ P then 1 else 0) = if P then 1 else 0 := by
      intro P _
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (r m - 1))]
      · simp
      · intro b _ hb
        have : b.1 ≠ 0 := fun h => hb (Fin.ext h)
        simp [this]
      · simp
    simp only [h0]

theorem degree_inr (hm : 9 ≤ m) (p : Fin 2 × Fin (r m - 1)) : (G m).degree (.inr p) =
    (r m - 2) + (if p.2.1 = 0 then 1 else 0) := by
  have hr := r_ge hm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_toLeft_add_card_toRight, add_comm]
  congr 1
  · have h : ((G m).neighborFinset (.inr p)).toRight
        = (univ.erase p.2).map ⟨fun i => (p.1, i), fun i j h => (Prod.ext_iff.1 h).2⟩ := by
      ext q
      simp only [mem_toRight, SimpleGraph.mem_neighborFinset, mem_map, mem_erase, mem_univ,
        and_true]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨q.2, fun h => h2 h.symm, Prod.ext h1 rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨rfl, fun h => hi h.symm⟩
    rw [h, card_map, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  · have h : ((G m).neighborFinset (.inr p)).toLeft
        = if p.2.1 = 0 then {⟨anchor m p.1, anchor_card (by omega) p.1⟩} else ∅ := by
      ext t
      split_ifs with h0
      · simp only [mem_toLeft, SimpleGraph.mem_neighborFinset, mem_singleton]
        constructor
        · rintro ⟨-, h2⟩
          exact Subtype.ext h2
        · rintro rfl
          exact ⟨h0, rfl⟩
      · simp only [mem_toLeft, SimpleGraph.mem_neighborFinset, notMem_empty, iff_false]
        rintro ⟨h1, -⟩
        exact h0 h1
    rw [h]
    split_ifs <;> simp

/-! ### The graph is connected -/

theorem reach_pair (hm : 9 ≤ m) (s t : Pair m) : (G m).Reachable (.inl s) (.inl t) := by
  have hc : 2 ≤ #((s.1 ∪ t.1)ᶜ) := by
    rw [card_compl, Fintype.card_fin]
    have := card_union_le s.1 t.1
    have := s.2
    have := t.2
    omega
  obtain ⟨u, hu, hu2⟩ := exists_subset_card_eq hc
  have h1 : Disjoint s.1 u := disjoint_left.2 fun a ha hau => by
    have := hu hau
    simp only [mem_compl, mem_union, not_or] at this
    exact this.1 ha
  have h2 : Disjoint u t.1 := disjoint_left.2 fun a hau ha => by
    have := hu hau
    simp only [mem_compl, mem_union, not_or] at this
    exact this.2 ha
  exact (SimpleGraph.Adj.reachable (G := G m) (u := .inl s) (v := .inl ⟨u, hu2⟩) h1).trans
    (SimpleGraph.Adj.reachable (G := G m) (u := .inl ⟨u, hu2⟩) (v := .inl t) h2)

theorem connected (hm : 9 ≤ m) : (G m).Connected := by
  have hr := r_ge hm
  have h3 : 3 ≤ m := by omega
  let root : Pair m := ⟨anchor m 0, anchor_card h3 0⟩
  have hub : ∀ (k : Fin 2) (i : Fin (r m - 1)), i.1 = 0 →
      (G m).Reachable (.inr (k, i)) (.inl root) := fun k i hi =>
    (SimpleGraph.Adj.reachable (G := G m) (u := .inr (k, i))
      (v := .inl ⟨anchor m k, anchor_card h3 k⟩) ⟨hi, rfl⟩).trans (reach_pair hm _ _)
  have h : ∀ x, (G m).Reachable x (.inl root) := by
    rintro (s | ⟨k, i⟩)
    · exact reach_pair hm _ _
    · by_cases hi : i.1 = 0
      · exact hub k i hi
      · exact (SimpleGraph.Adj.reachable (G := G m) (u := .inr (k, i))
          (v := .inr (k, ⟨0, by omega⟩)) ⟨rfl, fun h => hi (congrArg Fin.val h)⟩).trans (hub k _ rfl)
  have : Nonempty (Vert m) := ⟨.inl root⟩
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-! ### No `m + 2` vertices are pairwise unjoined -/

theorem card_le (hm : 9 ≤ m) {t : Finset (Vert m)} (ht : (G m).IsIndepSet t) : #t ≤ m + 1 := by
  have hL : #t.toLeft ≤ m - 1 := by
    have h := Finset.erdos_ko_rado (n := m) (r := 2)
      (𝒜 := t.toLeft.map (Function.Embedding.subtype _)) ?_ ?_ (by omega)
    · simpa using h
    · intro a ha b hb hab
      simp only [coe_map, Set.mem_image, mem_coe, mem_toLeft] at ha hb
      obtain ⟨s, hs, rfl⟩ := ha
      obtain ⟨s', hs', rfl⟩ := hb
      by_cases hss : s = s'
      · subst hss
        have h0 : s.1 = ∅ := disjoint_self.1 hab
        have := s.2
        simp [h0] at this
      · exact ht hs hs' (fun h => hss (Sum.inl.inj h)) hab
    · intro a ha
      simp only [coe_map, Set.mem_image, mem_coe] at ha
      obtain ⟨s, -, rfl⟩ := ha
      exact s.2
  have hR : #t.toRight ≤ 2 := by
    have h := Finset.card_le_card_of_injOn (s := t.toRight) (t := (univ : Finset (Fin 2)))
      Prod.fst (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    · simpa using h
    · intro p hp q hq hpq
      by_contra hne
      refine ht (mem_toRight.1 (mem_coe.1 hp)) (mem_toRight.1 (mem_coe.1 hq))
        (fun h => hne (Sum.inr.inj h)) ⟨hpq, fun h2 => hne (Prod.ext hpq h2)⟩
  have := t.card_toLeft_add_card_toRight
  omega

theorem indepNum_le (hm : 9 ≤ m) : (G m).indepNum ≤ m + 1 := by
  obtain ⟨s, hs⟩ := (G m).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  exact card_le hm hs.isIndepSet

/-! ### The rank-one pieces

`L - (r - 1)` is the sum of: one piece for each of the `m` points (the centred indicator of the
pairs containing the point), one piece for each of the two joining edges, minus a multiple of the
all-ones matrix on the pairs, minus the all-ones matrix on each complete graph. -/

/-- Labels for the pieces. -/
abbrev Piece (m : ℕ) := (Fin m ⊕ Fin 2) ⊕ (Unit ⊕ Fin 2)

/-- The weights. -/
noncomputable def wt : Piece m → ℝ
  | .inl (.inl _) => 1
  | .inl (.inr _) => 1
  | .inr (.inl _) => -(1 - 4 / m)
  | .inr (.inr _) => -1

/-- The vectors. -/
noncomputable def vec : Piece m → Vert m → ℝ
  | .inl (.inl a), .inl s => (if a ∈ s.1 then 1 else 0) - 2 / m
  | .inl (.inl _), .inr _ => 0
  | .inl (.inr k), .inl s => if s.1 = anchor m k then 1 else 0
  | .inl (.inr k), .inr p => if p.1 = k then (if p.2.1 = 0 then -1 else 0) else 0
  | .inr (.inl _), .inl _ => 1
  | .inr (.inl _), .inr _ => 0
  | .inr (.inr _), .inl _ => 0
  | .inr (.inr k), .inr p => if p.1 = k then 1 else 0

theorem r_cast (hm : 9 ≤ m) : (r m : ℝ) = ((m : ℝ) - 2) * ((m : ℝ) - 3) / 2 := by
  unfold r
  rw [Nat.cast_choose_two, Nat.cast_sub (by omega : 2 ≤ m)]
  push_cast
  ring

theorem kneser_sum (hm : 9 ≤ m) (s t : Pair m) :
    ∑ a : Fin m, ((if a ∈ s.1 then (1 : ℝ) else 0) - 2 / m) *
      ((if a ∈ t.1 then (1 : ℝ) else 0) - 2 / m) = (#(s.1 ∩ t.1) : ℝ) - 4 / m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : ∀ a : Fin m, ((if a ∈ s.1 then (1 : ℝ) else 0) - 2 / m) *
      ((if a ∈ t.1 then (1 : ℝ) else 0) - 2 / m)
      = (if a ∈ s.1 ∩ t.1 then (1 : ℝ) else 0) - 2 / m * (if a ∈ s.1 then (1 : ℝ) else 0)
        - 2 / m * (if a ∈ t.1 then (1 : ℝ) else 0) + 4 / (m : ℝ) ^ 2 := by
    intro a
    simp only [mem_inter]
    by_cases h1 : a ∈ s.1 <;> by_cases h2 : a ∈ t.1 <;> simp [h1, h2] <;> ring
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [sum_boole, filter_mem_eq_inter, univ_inter, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [s.2, t.2]
  push_cast
  field_simp
  ring

theorem lap_apply (x y : Vert m) : (G m).lapMatrix ℝ x y =
    (if x = y then ((G m).degree x : ℝ) else 0) - (if (G m).Adj x y then 1 else 0) := by
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]

/-- `L - (r - 1)` is the weighted sum of the pieces. -/
theorem identity (hm : 9 ≤ m) (x y : Vert m) :
    (G m).lapMatrix ℝ x y - (if x = y then ((r m : ℝ) - 1) else 0)
      = ∑ a, wt a * (vec a x * vec a y) := by
  have hr := r_ge hm
  rw [lap_apply]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton]
  rcases x with s | p <;> rcases y with t | q
  · simp only [wt, vec, one_mul, kneser_sum hm s t]
    by_cases hst : s = t
    · subst hst
      have hA : ¬ (G m).Adj (.inl s) (.inl s) := (G m).loopless.1 _
      simp only [↓reduceIte, hA, degree_inl hm, inter_self, s.2]
      push_cast
      split_ifs <;> ring
    · have hst' : (Sum.inl s : Vert m) ≠ Sum.inl t := fun h => hst (Sum.inl.inj h)
      simp only [hst', ↓reduceIte, card_inter s t hst]
      have hA : (G m).Adj (.inl s) (.inl t) ↔ Disjoint s.1 t.1 := Iff.rfl
      have e0 : ∀ k, (if s.1 = anchor m k then (1 : ℝ) else 0) *
          (if t.1 = anchor m k then (1 : ℝ) else 0) = 0 := by
        intro k
        by_cases h : s.1 = anchor m k
        · have : t.1 ≠ anchor m k := fun h' => hst (Subtype.ext (h.trans h'.symm))
          simp [this]
        · simp [h]
      simp only [hA, e0]
      split_ifs <;> push_cast <;> ring
  · obtain ⟨j, i⟩ := q
    have hA : (G m).Adj (.inl s) (.inr (j, i)) ↔ i.1 = 0 ∧ s.1 = anchor m j := Iff.rfl
    have hj : j = 0 ∨ j = 1 := by omega
    simp only [wt, vec, one_mul, reduceCtorEq, ↓reduceIte, hA]
    rcases hj with rfl | rfl
    · by_cases h1 : i.1 = 0 <;> by_cases h2 : s.1 = anchor m 0 <;> simp [h1, h2]
    · by_cases h1 : i.1 = 0 <;> by_cases h2 : s.1 = anchor m 1 <;> simp [h1, h2]
  · obtain ⟨j, i⟩ := p
    have hA : (G m).Adj (.inr (j, i)) (.inl t) ↔ i.1 = 0 ∧ t.1 = anchor m j := Iff.rfl
    have hj : j = 0 ∨ j = 1 := by omega
    simp only [wt, vec, one_mul, reduceCtorEq, ↓reduceIte, hA]
    rcases hj with rfl | rfl
    · by_cases h1 : i.1 = 0 <;> by_cases h2 : t.1 = anchor m 0 <;> simp [h1, h2]
    · by_cases h1 : i.1 = 0 <;> by_cases h2 : t.1 = anchor m 1 <;> simp [h1, h2]
  · obtain ⟨j, i⟩ := p
    obtain ⟨j', i'⟩ := q
    have hA : (G m).Adj (.inr (j, i)) (.inr (j', i')) ↔ j = j' ∧ i ≠ i' := Iff.rfl
    have hj : j = 0 ∨ j = 1 := by omega
    have hj' : j' = 0 ∨ j' = 1 := by omega
    have hr2 : ((r m - 2 : ℕ) : ℝ) = (r m : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ r m)]; norm_num
    simp only [wt, vec, one_mul, hA, Sum.inr.injEq, Prod.mk.injEq, degree_inr hm]
    by_cases hi : i = i'
    · subst hi
      rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl <;> by_cases h0 : i.1 = 0 <;>
        simp [h0, hr2] <;> ring
    · have h00 : ¬ (i.1 = 0 ∧ i'.1 = 0) := fun h => hi (Fin.ext (h.1.trans h.2.symm))
      rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl <;> by_cases h0 : i.1 = 0 <;>
        by_cases h0' : i'.1 = 0 <;> simp [h0, h0', hi] <;> exact absurd ⟨h0, h0'⟩ h00

/-! ### The total weight of the pieces -/

theorem sq_point (hm : 9 ≤ m) : ∑ a : Fin m, ∑ s : Pair m,
    ((if a ∈ s.1 then (1 : ℝ) else 0) - 2 / m) ^ 2 = ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Finset.sum_comm]
  have h : ∀ s : Pair m, ∑ a : Fin m, ((if a ∈ s.1 then (1 : ℝ) else 0) - 2 / m) ^ 2
      = (2 : ℝ) - 4 / m := by
    intro s
    have := kneser_sum hm s s
    rw [inter_self, s.2] at this
    simp only [sq]
    rw [this]; norm_num
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_const, Finset.card_univ, card_pair_type,
    nsmul_eq_mul, Nat.cast_choose_two]
  field_simp
  ring

theorem sq_edge_left (hm : 9 ≤ m) (k : Fin 2) :
    ∑ s : Pair m, (if s.1 = anchor m k then (1 : ℝ) else 0) ^ 2 = 1 := by
  rw [Finset.sum_eq_single (⟨anchor m k, anchor_card (by omega) k⟩ : Pair m)]
  · simp
  · intro b _ hb
    have : b.1 ≠ anchor m k := fun h => hb (Subtype.ext h)
    simp [this]
  · simp

theorem sq_edge_right (hm : 9 ≤ m) (k : Fin 2) : ∑ p : Fin 2 × Fin (r m - 1),
    (if p.1 = k then (if p.2.1 = 0 then (-1 : ℝ) else 0) else 0) ^ 2 = 1 := by
  have hr := r_ge hm
  rw [Finset.sum_eq_single ((k, ⟨0, by omega⟩) : Fin 2 × Fin (r m - 1))]
  · simp
  · intro b _ hb
    by_cases h1 : b.1 = k
    · have h2 : b.2.1 ≠ 0 := fun h2 => hb (Prod.ext h1 (Fin.ext h2))
      simp [h1, h2]
    · simp [h1]
  · simp

theorem sq_ones : ∑ _s : Pair m, (1 : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  simp [Nat.cast_choose_two]

theorem sq_clique (hm : 9 ≤ m) (k : Fin 2) : ∑ p : Fin 2 × Fin (r m - 1),
    (if p.1 = k then (1 : ℝ) else 0) ^ 2 = (r m : ℝ) - 1 := by
  have hr := r_ge hm
  have h : ∀ p : Fin 2 × Fin (r m - 1), (if p.1 = k then (1 : ℝ) else 0) ^ 2
      = if p.1 = k then 1 else 0 := by
    intro p; split_ifs <;> simp
  have hk : k = 0 ∨ k = 1 := by omega
  rw [Finset.sum_congr rfl fun p _ => h p, Fintype.sum_prod_type]
  rcases hk with rfl | rfl <;> simp [Nat.cast_sub (by omega : 1 ≤ r m)]

theorem total_abs (hm : 9 ≤ m) : ∑ a, |wt (m := m) a| * ∑ x, vec a x ^ 2
    = 3 * ((r m : ℝ) - 1) + ((m : ℝ) - 1) * ((m : ℝ) - 2) + 4 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm4 : (0 : ℝ) ≤ 1 - 4 / m := by
    have : (9 : ℝ) ≤ m := by exact_mod_cast hm
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton,
    wt, vec, abs_one, abs_neg, one_mul, abs_of_nonneg hm4, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, zero_add, sq_point hm,
    sq_edge_left hm, sq_edge_right hm, sq_ones, sq_clique hm]
  rw [r_cast hm]
  field_simp
  ring

theorem total_signed (hm : 9 ≤ m) : ∑ a, wt (m := m) a * ∑ x, vec a x ^ 2
    = ((m : ℝ) - 1) * ((m : ℝ) - 2) + 4 - 3 * ((r m : ℝ) - 1) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton,
    wt, vec, one_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, zero_add, sq_point hm,
    sq_edge_left hm, sq_edge_right hm, sq_ones, sq_clique hm]
  rw [r_cast hm]
  field_simp
  ring

/-! ### The result -/

/-- `LE(G m) ≤ 6 (r - 1) = 3 (m - 1) (m - 4)`. -/
theorem energy_le (hm : 9 ≤ m) : laplacianEnergy (G m) ≤ 6 * ((r m : ℝ) - 1) := by
  have : Nonempty (Vert m) := ⟨.inl ⟨anchor m 0, anchor_card (by omega) 0⟩⟩
  have h := laplacianEnergy_le_of_decomp (G m) ((r m : ℝ) - 1) wt vec (identity hm)
  rw [total_abs hm, total_signed hm] at h
  have hm9 : (9 : ℝ) ≤ m := by exact_mod_cast hm
  have hneg : ((m : ℝ) - 1) * ((m : ℝ) - 2) + 4 - 3 * ((r m : ℝ) - 1) ≤ 0 := by
    rw [r_cast hm]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m) (by linarith : (0 : ℝ) ≤ (m : ℝ) - 9)]
  rw [abs_of_nonpos hneg] at h
  linarith

/-- **The family.** For every `m ≥ 9` the graph `G m` is connected and
`2(n - α(G m)) - LE(G m) ≥ 2m - 6`. -/
theorem gap (hm : 9 ≤ m) : (G m).Connected ∧
    2 * (m : ℝ) - 6 ≤ 2 * ((Fintype.card (Vert m) : ℝ) - ((G m).indepNum : ℝ))
      - laplacianEnergy (G m) := by
  refine ⟨connected hm, ?_⟩
  have hr := r_ge hm
  have h1 := energy_le hm
  have h2 : ((G m).indepNum : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast indepNum_le hm
  have h3 : (Fintype.card (Vert m) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 + 2 * ((r m : ℝ) - 1) := by
    rw [card_vert]
    push_cast [Nat.cast_choose_two, Nat.cast_sub (by omega : 1 ≤ r m)]
    ring
  have hrc := r_cast hm
  rw [h3]
  rw [hrc] at h1 ⊢
  nlinarith

end LaplacianEnergy.Family

namespace LaplacianEnergy

/-- For every `m ≥ 9` there is a connected finite graph `H` with
`2(n - α(H)) - LE(H) ≥ 2m - 6`. -/
theorem exists_gap (m : ℕ) (hm : 9 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H.Connected ∧
      2 * (m : ℝ) - 6 ≤ 2 * ((Fintype.card V : ℝ) - (H.indepNum : ℝ)) - laplacianEnergy H :=
  ⟨Family.Vert m, inferInstance, inferInstance, Family.G m, inferInstance, Family.gap hm⟩

/-- **No constant repairs the conjecture.** For every real `C` there is a connected finite graph
`H` with `LE(H) < 2(n - α(H)) - C`. -/
theorem exists_gap_gt (C : ℝ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H.Connected ∧
      laplacianEnergy H < 2 * ((Fintype.card V : ℝ) - (H.indepNum : ℝ)) - C := by
  obtain ⟨V, i1, i2, H, i3, hc, hg⟩ := exists_gap (⌈C⌉₊ + 9) (by omega)
  refine ⟨V, i1, i2, H, i3, hc, ?_⟩
  have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have h2 : (0 : ℝ) ≤ (⌈C⌉₊ : ℝ) := Nat.cast_nonneg _
  push_cast at hg
  linarith

/-- The same, as the failure of every weakened conjecture `LE(H) ≥ 2(n - α(H)) - C`. -/
theorem weakened_conjecture_false (C : ℝ) :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → 2 * ((Fintype.card V : ℝ) - (H.indepNum : ℝ)) - C ≤ laplacianEnergy H := by
  intro h
  obtain ⟨V, i1, i2, H, i3, hc, hg⟩ := exists_gap_gt C
  have := @h V i1 i2 H i3 hc
  linarith

end LaplacianEnergy

#print axioms LaplacianEnergy.Family.gap
#print axioms LaplacianEnergy.exists_gap
#print axioms LaplacianEnergy.exists_gap_gt
#print axioms LaplacianEnergy.weakened_conjecture_false
