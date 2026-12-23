import Repairman.Combine
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Push

/-!
# The first skipped client

In an order (a list) with an improper pair we take the first client `x` that is the second member of
such a pair, and the first client `b` that forms one with `x`.
-/

namespace Repairman

variable {ι : Type*} (y : ι → ℝ) {p : ι → ℝ}

/-- `u` is served before `v`, the clients `C` between them. Either `v` lies on the way from `0` to `u`,
or both live at the same point, not `0`, and somebody of `C` lives elsewhere. -/
def Imp (y : ι → ℝ) (u : ι) (C : List ι) (v : ι) : Prop :=
  (0 ≤ y v ∧ y v < y u) ∨ (y u < y v ∧ y v ≤ 0) ∨ (y u = y v ∧ y u ≠ 0 ∧ ∃ c ∈ C, y c ≠ y u)

lemma Imp_neg (u : ι) (C : List ι) (v : ι) : Imp (fun c => -y c) u C v ↔ Imp y u C v := by
  unfold Imp
  have h1 : (∃ c ∈ C, -y c ≠ -y u) ↔ ∃ c ∈ C, y c ≠ y u := by simp
  rw [h1]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩)
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr (Or.inr ⟨by linarith, fun h0 => h' (by linarith), h''⟩)
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩)
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr (Or.inr ⟨by linarith, fun h0 => h' (by linarith), h''⟩)

lemma v_neg (Q : List ι) (z : ℝ) : v (fun c => -y c) p Q (-z) = v y p Q z := by
  induction Q generalizing z with
  | nil => rfl
  | cons c Q ih =>
    have : |-z - -y c| = |z - y c| := by rw [← abs_neg]; congr 1; ring
    simp only [v_cons, ih, this]

lemma pairwise_of_split (R : ι → ι → Prop) (Q : List ι)
    (h : ∀ P u C v S, Q = P ++ u :: C ++ v :: S → R u v) : Q.Pairwise R := by
  induction Q with
  | nil => exact List.Pairwise.nil
  | cons a Q ih =>
    refine List.pairwise_cons.2 ⟨fun d hd => ?_, ih fun P u C v S hQ => ?_⟩
    · obtain ⟨Q₁, Q₂, rfl⟩ := List.append_of_mem hd
      exact h [] a Q₁ d Q₂ (by simp)
    · exact h (a :: P) u C v S (by simp [hQ])

/-- The case that `b` lives on the positive side. -/
lemma better_pos (hp : ∀ c, 0 < p c ∧ p c ≤ 1) (P C S : List ι) (b x : ι) (hb : 0 < y b)
    (hbx : Imp y b C x)
    (hA : ∀ P' u C' v S', P ++ b :: C = P' ++ u :: C' ++ v :: S' → ¬ Imp y u C' v)
    (hB : ∀ P₁ u P₂, P = P₁ ++ u :: P₂ → ¬ Imp y u (P₂ ++ b :: C) x) :
    ∃ O : List ι, O.Perm (P ++ b :: C ++ x :: S) ∧
      v y p O 0 < v y p (P ++ b :: C ++ x :: S) 0 := by
  classical
  have hx : 0 ≤ y x ∧ y x ≤ y b := by
    rcases hbx with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, -, -⟩
    · exact ⟨h, h'.le⟩
    · linarith
    · exact ⟨by linarith, h.ge⟩
  -- nobody of `C` lies on the way to `b`
  have hC : ∀ c ∈ C, y c < 0 ∨ y b ≤ y c := by
    intro c hc
    obtain ⟨C₁, C₂, rfl⟩ := List.append_of_mem hc
    have h1 := hA P b C₁ c C₂ (by simp)
    by_contra hcon
    push Not at hcon
    exact h1 (Or.inl hcon)
  -- if `x` and `b` live at the same point, somebody else is served between them
  have hsplit : y x < y b ∨ ∃ c ∈ C, y c ≠ y x := by
    rcases hbx with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, -, c, hc, hcb⟩
    · exact Or.inl h'
    · linarith
    · exact Or.inr ⟨c, hc, by rw [← h]; exact hcb⟩
  -- the last condition for a start `z`
  have hlast : ∀ z, (∀ c ∈ C, y c ≠ y x → y x = y b → y c < 0 → z < y x) →
      (∃ c ∈ b :: C, y x < y c) ∨ (z < y x ∧ ∃ c ∈ C, y c < 0) := by
    intro z hz
    rcases hsplit with h | ⟨c, hc, hcx⟩
    · exact Or.inl ⟨b, by simp, h⟩
    · rcases hx.2.lt_or_eq with h | h
      · exact Or.inl ⟨b, by simp, h⟩
      · rcases hC c hc with h' | h'
        · exact Or.inr ⟨hz c hc hcx h h', c, hc, h'⟩
        · exact Or.inl ⟨c, by simp [hc], lt_of_le_of_ne (h ▸ h') (Ne.symm hcx)⟩
  refine exists_better y (fun c => y c < 0) hp P C S b x 0 (by simpa using hb.le) hx.2 ?_ ?_
  · -- the clients of the negative side come from near to far
    refine pairwise_of_split _ C fun P' u C' v S' hC' hu hv => ?_
    have h1 := hA (P ++ b :: P') u C' v S' (by simp [hC'])
    by_contra hcon
    push Not at hcon
    exact h1 (Or.inr (Or.inl ⟨hcon, hv.le⟩))
  · rintro z (rfl | ⟨u, hu, rfl⟩)
    · refine ⟨hx.1, fun c hc => ⟨fun h => h.le, fun h => ?_⟩, hlast _ ?_⟩
      · rcases hC c hc with h' | h'
        · exact absurd h' h
        · exact hx.2.trans h'
      · intro c _ _ h _; linarith
    · obtain ⟨P₁, P₂, hP⟩ := List.append_of_mem hu
      have h1 := hB P₁ u P₂ hP
      have hux : y u ≤ y x := by
        by_contra hcon
        push Not at hcon
        exact h1 (Or.inl ⟨hx.1, hcon⟩)
      refine ⟨hux, fun c hc => ⟨fun h => ?_, fun h => ?_⟩, hlast _ ?_⟩
      · obtain ⟨C₁, C₂, hC'⟩ := List.append_of_mem hc
        have h2 := hA P₁ u (P₂ ++ b :: C₁) c C₂ (by simp [hP, hC'])
        by_contra hcon
        push Not at hcon
        exact h2 (Or.inr (Or.inl ⟨hcon, h.le⟩))
      · rcases hC c hc with h' | h'
        · exact absurd h' h
        · exact hx.2.trans h'
      · intro c hc hcx hxb _
        refine lt_of_le_of_ne hux fun h => h1 (Or.inr (Or.inr ⟨h, ?_, c, by simp [hc], ?_⟩))
        · rw [h, hxb]; exact hb.ne'
        · rw [h]; exact hcx

/-- A list with an improper pair can be rearranged to a strictly cheaper one. -/
theorem better_of_imp (hp : ∀ c, 0 < p c ∧ p c ≤ 1) (O : List ι)
    (h : ∃ P u C v S, O = P ++ u :: C ++ v :: S ∧ Imp y u C v) :
    ∃ O' : List ι, O'.Perm O ∧ v y p O' 0 < v y p O 0 := by
  classical
  -- the first possible place of the second member ...
  have h1 : ∃ n, ∃ P u C v S, O = P ++ u :: C ++ v :: S ∧ Imp y u C v ∧
      P.length + C.length = n := by
    obtain ⟨P, u, C, v, S, h, h'⟩ := h
    exact ⟨_, P, u, C, v, S, h, h', rfl⟩
  -- ... and then of the first member
  have h2 : ∃ m, ∃ P u C v S, O = P ++ u :: C ++ v :: S ∧ Imp y u C v ∧
      P.length + C.length = Nat.find h1 ∧ P.length = m := by
    obtain ⟨P, u, C, v, S, h, h', h''⟩ := Nat.find_spec h1
    exact ⟨_, P, u, C, v, S, h, h', h'', rfl⟩
  obtain ⟨P, b, C, x, S, hO, hI, hn, hm⟩ := Nat.find_spec h2
  have hA : ∀ P' u C' v S', P ++ b :: C = P' ++ u :: C' ++ v :: S' → ¬ Imp y u C' v := by
    intro P' u C' v S' hE hI'
    have hlen := congrArg List.length hE
    simp only [List.length_append, List.length_cons] at hlen
    refine Nat.find_min h1 (m := P'.length + C'.length) (by omega)
      ⟨P', u, C', v, S' ++ x :: S, ?_, hI', rfl⟩
    rw [hO, hE]; simp
  have hB : ∀ P₁ u P₂, P = P₁ ++ u :: P₂ → ¬ Imp y u (P₂ ++ b :: C) x := by
    intro P₁ u P₂ hE hI'
    have hlen := congrArg List.length hE
    simp only [List.length_append, List.length_cons] at hlen
    refine Nat.find_min h2 (m := P₁.length) (by omega)
      ⟨P₁, u, P₂ ++ b :: C, x, S, ?_, hI', ?_, rfl⟩
    · rw [hO, hE]; simp
    · simp only [List.length_append, List.length_cons]; omega
  have hb0 : y b ≠ 0 := by
    rcases hI with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨-, h, -⟩
    · exact (by linarith : 0 < y b).ne'
    · exact (by linarith : y b < 0).ne
    · exact h
  rw [hO]
  rcases lt_or_gt_of_ne hb0 with hb | hb
  · obtain ⟨O', h3, h4⟩ := better_pos (fun c => -y c) hp P C S b x (by simpa using hb)
      ((Imp_neg y _ _ _).2 hI)
      (fun P' u C' v S' hE hI' => hA P' u C' v S' hE ((Imp_neg y _ _ _).1 hI'))
      (fun P₁ u P₂ hE hI' => hB P₁ u P₂ hE ((Imp_neg y _ _ _).1 hI'))
    refine ⟨O', h3, ?_⟩
    have h5 := v_neg y (p := p) O' 0
    have h6 := v_neg y (p := p) (P ++ b :: C ++ x :: S) 0
    rw [neg_zero] at h5 h6
    rwa [h5, h6] at h4
  · exact better_pos y hp P C S b x hb hI hA hB

/-! ### Permutations and lists -/

variable {n : ℕ}

lemma finRange_split (i j : Fin n) (hij : i < j) :
    ∃ P C S, List.finRange n = P ++ i :: C ++ j :: S ∧ ∀ k, i < k → k < j → k ∈ C := by
  have hs := List.pairwise_lt_finRange n
  obtain ⟨L, S, hL⟩ := List.append_of_mem (List.mem_finRange j)
  rw [hL, List.pairwise_append] at hs
  have hi : i ∈ L := by
    have := List.mem_finRange i
    rw [hL, List.mem_append, List.mem_cons] at this
    rcases this with h | h | h
    · exact h
    · exact absurd h hij.ne
    · exact absurd ((List.pairwise_cons.1 hs.2.1).1 i h) hij.le.not_gt
  obtain ⟨P, C, rfl⟩ := List.append_of_mem hi
  refine ⟨P, C, S, hL, fun k hik hkj => ?_⟩
  have hk := List.mem_finRange k
  rw [hL, List.mem_append, List.mem_append, List.mem_cons, List.mem_cons] at hk
  rcases hk with (h | h | h) | h | h
  · have := (List.pairwise_append.1 hs.1).2.2 k h i (by simp)
    exact absurd this hik.le.not_gt
  · exact absurd h hik.ne'
  · exact h
  · exact absurd h hkj.ne
  · exact absurd ((List.pairwise_cons.1 hs.2.1).1 k h) hkj.le.not_gt

/-- Every rearrangement of the list of an order is the list of an order. -/
lemma exists_order (σ : Equiv.Perm (Fin n)) (O : List (Fin n))
    (hO : O.Perm ((List.finRange n).map σ)) :
    ∃ τ : Equiv.Perm (Fin n), (List.finRange n).map τ = O := by
  have hlen : O.length = n := by simpa using hO.length_eq
  have hnd : O.Nodup := hO.nodup_iff.2 ((List.nodup_finRange n).map σ.injective)
  let f : Fin n → Fin n := fun i => O[(i : ℕ)]'(by rw [hlen]; exact i.2)
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext ((hnd.getElem_inj_iff).1 hij)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), ?_⟩
  refine List.ext_getElem (by simp [hlen]) fun k h1 h2 => ?_
  simp [f]

end Repairman
