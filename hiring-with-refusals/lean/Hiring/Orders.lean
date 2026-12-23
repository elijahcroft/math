import Hiring.Statement
import Hiring.Optimal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin

/-!
# From orders of arrival to relative ranks

The `n!` orders correspond one to one to the sequences `r_0, r_1, ..., r_(n-1)` of relative ranks with
`r_t ≤ t`, and the person who comes at time `t` can be computed from `r_t` and the later ones.
-/

namespace Hiring

open Finset

variable {n : ℕ}

/-- Number of applicants before time `m` who are better than the one who comes at time `t`. -/
def better (σ : Order n) (m : ℕ) (t : Fin n) : ℕ := #{s : Fin n | (s : ℕ) < m ∧ σ s < σ t}

lemma relRank_eq (σ : Order n) (t : Fin n) : relRank σ t = better σ t t := rfl

lemma better_step (σ : Order n) {m : ℕ} (hm : m < n) {t : Fin n} (ht : (t : ℕ) < m) :
    better σ (m + 1) t = skip (relRank σ ⟨m, hm⟩) (better σ m t) := by
  have hne : σ ⟨m, hm⟩ ≠ σ t := fun h => by
    have := σ.injective h; rw [← this] at ht; exact lt_irrefl _ ht
  rw [relRank_eq]
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : better σ m ⟨m, hm⟩ ≤ better σ m t := card_le_card fun s hs => by
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      exact ⟨hs.1, hs.2.trans h⟩
    have h2 : (univ.filter fun s : Fin n => (s : ℕ) < m + 1 ∧ σ s < σ t)
        = insert ⟨m, hm⟩ (univ.filter fun s : Fin n => (s : ℕ) < m ∧ σ s < σ t) := by
      ext s
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨a, b⟩
        by_cases hs : (s : ℕ) = m
        · exact Or.inl hs
        · exact Or.inr ⟨by omega, b⟩
      · rintro (a | ⟨a, b⟩)
        · have : s = ⟨m, hm⟩ := Fin.ext a
          exact ⟨by omega, this ▸ h⟩
        · exact ⟨by omega, b⟩
    have h3 : better σ (m + 1) t = better σ m t + 1 := by
      unfold better
      rw [h2, card_insert_of_notMem]
      simp
    rw [h3]; unfold skip; simp only at h1 ⊢
    split_ifs <;> omega
  · have h1 : better σ m t < better σ m ⟨m, hm⟩ := card_lt_card <| by
      refine ⟨fun s hs => ?_, fun hh => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hs ⊢
        exact ⟨hs.1, hs.2.trans h⟩
      · have : t ∈ univ.filter fun s : Fin n => (s : ℕ) < m ∧ σ s < σ t :=
          hh (by simp only [mem_filter, mem_univ, true_and]; exact ⟨ht, h⟩)
        simp at this
    have h3 : better σ (m + 1) t = better σ m t := by
      unfold better
      congr 1
      ext s
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨a, b⟩
        refine ⟨?_, b⟩
        by_contra hs
        have : s = ⟨m, hm⟩ := Fin.ext (by simp only; omega)
        subst this
        exact lt_asymm h b
      · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
    rw [h3]; unfold skip; simp only at h1 ⊢
    rw [ite_eq_left h1]

lemma better_self (σ : Order n) {m : ℕ} (hm : m < n) :
    better σ (m + 1) ⟨m, hm⟩ = relRank σ ⟨m, hm⟩ := by
  rw [relRank_eq]; unfold better
  congr 1; ext s
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨?_, b⟩
    by_contra hs
    have : s = ⟨m, hm⟩ := Fin.ext (by simp only; omega)
    subst this
    exact lt_irrefl _ b
  · rintro ⟨a, b⟩; exact ⟨by omega, b⟩

lemma better_all (σ : Order n) (t : Fin n) : better σ n t = σ t := by
  have h : better σ n t = #(Iio (σ t)) := card_equiv σ fun s => by simp
  rw [h, Fin.card_Iio]

lemma relRank_le (σ : Order n) (t : Fin n) : relRank σ t ≤ t := by
  have : relRank σ t ≤ #(Iio t) := card_le_card fun s hs => by
    simp only [mem_filter, mem_univ, true_and, mem_Iio] at hs ⊢; exact hs.1
  rwa [Fin.card_Iio] at this

/-- Final rank as a function of the present relative rank, given the relative ranks still to come. -/
def phi : List ℕ → ℕ → ℕ
  | [] => id
  | r :: l => phi l ∘ skip r

lemma phi_strictMono : ∀ l, StrictMono (phi l)
  | [] => strictMono_id
  | r :: l => (phi_strictMono l).comp (skip_strictMono r)

/-- The relative ranks from time `m` on. -/
def codeFrom (σ : Order n) (m : ℕ) : List ℕ := ((List.finRange n).drop m).map (relRank σ)

lemma drop_finRange {m : ℕ} (hm : m < n) :
    (List.finRange n).drop m = ⟨m, hm⟩ :: (List.finRange n).drop (m + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hm)]
  simp

lemma codeFrom_step (σ : Order n) {m : ℕ} (hm : m < n) :
    codeFrom σ m = relRank σ ⟨m, hm⟩ :: codeFrom σ (m + 1) := by
  unfold codeFrom; rw [drop_finRange hm, List.map_cons]

lemma codeFrom_end (σ : Order n) : codeFrom σ n = [] := by simp [codeFrom]

lemma phi_code (σ : Order n) : ∀ (k m : ℕ), m + k = n → ∀ t : Fin n, (t : ℕ) < m →
    phi (codeFrom σ m) (better σ m t) = σ t
  | 0, m, h, t, _ => by
      have : m = n := by omega
      subst this
      rw [codeFrom_end, better_all]; rfl
  | k + 1, m, h, t, ht => by
      have hm : m < n := by omega
      rw [codeFrom_step σ hm]
      simp only [phi, Function.comp]
      rw [← better_step σ hm ht]
      exact phi_code σ k (m + 1) (by omega) t (by omega)

/-- The person who comes at time `m`, from his or her relative rank and the later ones. -/
lemma phi_now (σ : Order n) {m : ℕ} (hm : m < n) :
    phi (codeFrom σ (m + 1)) (relRank σ ⟨m, hm⟩) = σ ⟨m, hm⟩ := by
  rw [← better_self]
  exact phi_code σ (n - (m + 1)) (m + 1) (by omega) _ (by simp)

/-! ## All sequences of relative ranks -/

/-- All lists `[r_m, ..., r_(m+k-1)]` with `r_t ≤ t`. -/
def codes : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | k + 1, m => (range (m + 1) ×ˢ codes k (m + 1)).map
      ⟨fun x => x.1 :: x.2, fun x y h => by
        simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2⟩

lemma sum_codes_succ (k m : ℕ) (F : List ℕ → ℝ) :
    ∑ l ∈ codes (k + 1) m, F l = ∑ j ∈ range (m + 1), ∑ l ∈ codes k (m + 1), F (j :: l) := by
  simp only [codes, sum_map, sum_product]
  rfl

lemma card_codes : ∀ k m : ℕ, #(codes k m) * m.factorial = (m + k).factorial
  | 0, m => by simp [codes]
  | k + 1, m => by
      have := card_codes k (m + 1)
      rw [codes, card_map, card_product, card_range, show m + (k + 1) = m + 1 + k by omega, ← this,
        Nat.factorial_succ]
      ring

lemma code_mem (σ : Order n) : ∀ k m : ℕ, m + k = n → codeFrom σ m ∈ codes k m
  | 0, m, h => by
      have : m = n := by omega
      subst this
      simp [codeFrom_end, codes]
  | k + 1, m, h => by
      have hm : m < n := by omega
      rw [codeFrom_step σ hm]
      simp only [codes, mem_map, mem_product, mem_range, Prod.exists]
      exact ⟨_, _, ⟨Nat.lt_succ_of_le (relRank_le σ ⟨m, hm⟩), code_mem σ k (m + 1) (by omega)⟩, rfl⟩

lemma code_injective : Function.Injective fun σ : Order n => codeFrom σ 0 := by
  intro σ τ h
  have h1 : ∀ t, relRank σ t = relRank τ t := by
    intro t
    simp only [codeFrom, List.drop_zero] at h
    exact List.map_inj_left.1 h t (List.mem_finRange t)
  have h2 : ∀ m, codeFrom σ m = codeFrom τ m := fun m => by
    simp only [codeFrom]; exact List.map_congr_left fun t _ => h1 t
  refine Equiv.ext fun t => Fin.ext ?_
  have a := phi_now σ t.2
  have b := phi_now τ t.2
  simp only [Fin.eta] at a b
  rw [← a, ← b, h1, h2]

/-- A sum over all orders is a sum over all sequences of relative ranks. -/
lemma sum_orders (F : List ℕ → ℝ) : ∑ σ : Order n, F (codeFrom σ 0) = ∑ l ∈ codes n 0, F l := by
  have himg : (univ : Finset (Order n)).image (fun σ => codeFrom σ 0) = codes n 0 := by
    refine eq_of_subset_of_card_le (fun l hl => ?_) ?_
    · obtain ⟨σ, _, rfl⟩ := mem_image.1 hl
      exact code_mem σ n 0 (by omega)
    · rw [card_image_of_injective _ code_injective, card_univ, Fintype.card_perm, Fintype.card_fin]
      have := card_codes n 0
      simp only [Nat.factorial_zero, mul_one, zero_add] at this
      exact this.le
  rw [← himg, sum_image fun σ _ τ _ h => code_injective h]

theorem notes_are_enough : NotesAreEnough := by
  intro n m σ τ h
  have h1 : ∀ k ≤ m, ∀ t : Fin n, (t : ℕ) < k → better σ k t = better τ k t := by
    intro k
    induction k with
    | zero => intro _ t ht; omega
    | succ k ih =>
        intro hk t ht
        by_cases hkn : k < n
        · rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h' | h'
          · rw [better_step σ hkn h', better_step τ hkn h', ih (by omega) t h', h ⟨k, hkn⟩ (by simp only; omega)]
          · have : t = ⟨k, hkn⟩ := Fin.ext h'
            rw [this, better_self, better_self, h ⟨k, hkn⟩ (by simp only; omega)]
        · have e : ∀ ρ : Order n, better ρ (k + 1) t = better ρ k t := fun ρ => by
            unfold better; congr 1; ext s
            have := s.2
            simp only [mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨_, b⟩; exact ⟨by omega, b⟩
            · rintro ⟨_, b⟩; exact ⟨by omega, b⟩
          have := t.2
          rw [e, e, ih (by omega) t (by omega)]
  have h2 : ∀ (ρ : Order n) (s t : Fin n), (s : ℕ) < m → (t : ℕ) < m →
      (ρ s < ρ t ↔ better ρ m s < better ρ m t) := by
    intro ρ s t hs ht
    have mono : ∀ x y : Fin n, ρ x ≤ ρ y → better ρ m x ≤ better ρ m y := fun x y hxy =>
      card_le_card fun z hz => by
        simp only [mem_filter, mem_univ, true_and] at hz ⊢
        exact ⟨hz.1, hz.2.trans_le hxy⟩
    constructor
    · intro hst
      refine card_lt_card ⟨fun z hz => ?_, fun hh => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hz ⊢
        exact ⟨hz.1, hz.2.trans hst⟩
      · have : s ∈ univ.filter fun z : Fin n => (z : ℕ) < m ∧ ρ z < ρ s :=
          hh (by simp only [mem_filter, mem_univ, true_and]; exact ⟨hs, hst⟩)
        simp at this
    · intro hb
      by_contra hc
      exact absurd (mono t s (not_lt.1 hc)) (not_le.2 hb)
  intro s t hs ht
  rw [h2 σ s t hs ht, h2 τ s t hs ht, h1 m le_rfl s hs, h1 m le_rfl t ht]

end Hiring
