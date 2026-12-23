import Herd.Graph

/-!
# Part of a household is again a household

If we look only at the contacts inside a part `K` of the household, we see a random household with
`#K` members. `gg L k` is the mean number of pairs (i, j) with a chain of contacts from i to j in a
household of `k`; it equals `k μ_k`.
-/

set_option linter.unusedSectionVars false

namespace Herd
open Finset Polynomial Relation

section
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The members of `W` that are in `O` after the renaming `e`. -/
def pullSet (e : W ↪ V) (O : Finset V) : Finset W := {i | e i ∈ O}

/-- The contact pattern seen inside `W`. -/
def pull (e : W ↪ V) (G : V → Finset V) : W → Finset W := fun i => pullSet e (G (e i))

theorem mem_pullSet {e : W ↪ V} {O : Finset V} {i : W} : i ∈ pullSet e O ↔ e i ∈ O := by
  simp [pullSet]

theorem reach_pull {e : W ↪ V} {G : V → Finset V} {i j : W} :
    Reach (univ.map e) G (e i) (e j) ↔ Reach univ (pull e G) i j := by
  constructor
  · intro h
    have : ∀ a, Reach (univ.map e) G a (e j) → ∀ i, e i = a → Reach univ (pull e G) i j := by
      intro a h
      induction h using ReflTransGen.head_induction_on with
      | refl => exact fun i hi => e.injective hi ▸ ReflTransGen.refl
      | head hab _ ih =>
        intro i hi
        obtain ⟨b, _, hb⟩ := Finset.mem_map.1 hab.2.1
        refine ReflTransGen.head ⟨mem_univ _, mem_univ _, ?_⟩ (ih b hb)
        rw [pull, mem_pullSet, hb, hi]
        exact hab.2.2
    exact this _ h i rfl
  · intro h
    refine ReflTransGen.lift e (fun a b hab => ?_) _ _ h
    exact ⟨Finset.mem_map_of_mem _ (mem_univ _), Finset.mem_map_of_mem _ (mem_univ _),
      mem_pullSet.1 hab.2.2⟩

theorem card_anc_pull (e : W ↪ V) (G : V → Finset V) (j : W) :
    #(anc (univ.map e) G (e j)) = #(anc univ (pull e G) j) := by
  rw [← Finset.card_map e]
  congr 1
  ext a
  constructor
  · intro ha
    have : a ∈ univ.map e := anc_subset G (Finset.mem_map_of_mem _ (mem_univ j)) ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 this
    exact Finset.mem_map_of_mem _ (mem_anc.2 (reach_pull.1 (mem_anc.1 ha)))
  · intro ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ha
    exact mem_anc.2 (reach_pull.2 (mem_anc.1 hi))

variable {L : ℝ[X] →ₗ[ℝ] ℝ} (hL : Mom L)
include hL

/-- The contacts of `i` inside `W` have the law of a household `W`. -/
theorem wt_pull (e : W ↪ V) (i : W) (Q : Finset W) :
    ∑ O, wt L (e i) O * (if pullSet e O = Q then 1 else 0) = wt L i Q := by
  let a : V → ℝ[X] := fun j => if e i = j then 0 else 1 - X
  let b : V → ℝ[X] := fun j => if e i = j then 1 else X
  let a' : V → ℝ[X] := fun j => if j ∈ univ.map e ∧ j ∉ Q.map e then 0 else a j
  let b' : V → ℝ[X] := fun j => if j ∈ Q.map e then 0 else b j
  have hab : ∀ j, a j + b j = 1 := by intro j; simp only [a, b]; split_ifs <;> simp
  have h : ∀ O : Finset V, wt L (e i) O * (if pullSet e O = Q then 1 else 0) =
      L (∏ j, if j ∈ O then a' j else b' j) := by
    intro O
    split_ifs with hO
    · rw [mul_one, wt]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ O
      · have : ¬ (j ∈ univ.map e ∧ j ∉ Q.map e) := by
          rintro ⟨h1, h2⟩
          obtain ⟨k, _, rfl⟩ := Finset.mem_map.1 h1
          exact h2 (Finset.mem_map_of_mem _ (hO ▸ mem_pullSet.2 hj))
        simp only [hj, ite_true, a', this, ite_false, a]
      · have : j ∉ Q.map e := by
          intro h1
          obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 h1
          exact hj (mem_pullSet.1 (hO ▸ hk))
        simp only [hj, ite_false, b', this, b]
    · rw [mul_zero]
      have : ∃ k, ¬ (e k ∈ O ↔ k ∈ Q) := by
        by_contra hcon
        push Not at hcon
        exact hO (by ext k; rw [mem_pullSet, hcon k])
      obtain ⟨k, hk⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ (e k)), map_zero]
      by_cases hkO : e k ∈ O
      · have : k ∉ Q := fun h => hk ⟨fun _ => h, fun _ => hkO⟩
        simp [hkO, a', this]
      · have : k ∈ Q := by
          by_contra h
          exact hk ⟨fun h' => absurd h' hkO, fun h' => absurd h' h⟩
        simp [hkO, b', this]
  rw [Finset.sum_congr rfl fun O _ => h O, ← map_sum, sum_subsets, wt]
  congr 1
  rw [← Finset.prod_subset (Finset.subset_univ (univ.map e)), Finset.prod_map]
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ Q <;> simp [a', b', a, b, hj]
  · intro j _ hj
    have : j ∉ Q.map e := fun h => hj (Finset.map_subset_map.2 (Finset.subset_univ Q) h)
    simp only [a', b', hj, this, false_and, ite_false, hab]

/-- The mean of a quantity that depends only on the contacts inside `W`. -/
theorem Ex_pull (e : W ↪ V) (F : (W → Finset W) → ℝ) :
    Ex (wt L) (fun G : V → Finset V => F (pull e G)) = Ex (wt L) F := by
  have h1 : ∀ G : V → Finset V, F (pull e G) =
      ∑ H : W → Finset W, F H * ∏ v, ∏ i, (if e i = v then (if pullSet e (G v) = H i then (1 : ℝ) else 0) else 1) := by
    intro G
    have : ∀ H : W → Finset W,
        ∏ v, ∏ i, (if e i = v then (if pullSet e (G v) = H i then (1 : ℝ) else 0) else 1) =
          if pull e G = H then 1 else 0 := by
      intro H
      rw [Finset.prod_comm]
      simp only [Finset.prod_ite_eq, Finset.mem_univ, ite_true]
      split_ifs with hH
      · exact Finset.prod_eq_one fun i _ => by simp [← hH, pull]
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 hH
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Ex_congr _ h1, Ex_sum]
  rw [Ex]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Ex_mul_left, Ex_prod (wt L) (fun v O => ∏ i, (if e i = v then (if pullSet e O = H i then (1 : ℝ) else 0) else 1)),
    mul_comm]
  congr 1
  rw [← Finset.prod_subset (Finset.subset_univ (univ.map e)), Finset.prod_map]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [← wt_pull hL e i (H i)]
    refine Finset.sum_congr rfl fun O _ => ?_
    congr 1
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hk
      exact ite_eq_right fun h => hk (e.injective h)
    · simp
  · intro v _ hv
    refine Eq.trans ?_ (wt_sum hL v)
    refine Finset.sum_congr rfl fun O _ => ?_
    rw [Finset.prod_eq_one, mul_one]
    intro i _
    have : e i ≠ v := fun h => hv (h ▸ Finset.mem_map_of_mem _ (mem_univ i))
    exact ite_eq_right this

end

/-- The mean number of pairs (i, j) with a chain of contacts from i to j, in a household of `k`. -/
noncomputable def gg (L : ℝ[X] →ₗ[ℝ] ℝ) (k : ℕ) : ℝ :=
  Ex (wt L) fun G : Fin k → Finset (Fin k) => ∑ j, (#(anc univ G j) : ℝ)

/-- A sum over the members of a part `K` of a household has the same mean as in a household of `#K`. -/
theorem Ex_part_fun {V : Type} [Fintype V] [DecidableEq V] {L : ℝ[X] →ₗ[ℝ] ℝ} (hL : Mom L)
    (K : Finset V) (θ : ℕ → ℝ) :
    Ex (wt L) (fun G : V → Finset V => ∑ j ∈ K, θ #(anc K G j)) =
      Ex (wt L) (fun G : Fin #K → Finset (Fin #K) => ∑ j, θ #(anc univ G j)) := by
  let e : Fin #K ↪ V := K.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he : univ.map e = K := by
    ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (K.equivFin.symm i).2
    · intro hv; exact ⟨K.equivFin ⟨v, hv⟩, by simp [e]⟩
  rw [← Ex_pull hL e]
  refine Ex_congr _ fun G => ?_
  simp only [← card_anc_pull, he]
  conv_lhs => rw [← he, Finset.sum_map]
  simp only [he]

/-- `gg`, seen in a part `K` of a larger household. -/
theorem Ex_part {V : Type} [Fintype V] [DecidableEq V] {L : ℝ[X] →ₗ[ℝ] ℝ} (hL : Mom L)
    (K : Finset V) :
    Ex (wt L) (fun G : V → Finset V => ∑ j ∈ K, (#(anc K G j) : ℝ)) = gg L #K :=
  Ex_part_fun hL K fun k => (k : ℝ)

end Herd
