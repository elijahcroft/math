import Hiring.Orders

/-!
# The main theorem

First the success chance is written as a sum over sequences of relative ranks, then the best person is
taken out of the sequence, which leaves the value `T` of `Optimal.lean`.
-/

namespace Hiring

open Finset

variable {n : ℕ}

/-- `coinChance` in terms of relative ranks only. `b i` is the refusal probability of person `i`. -/
noncomputable def cc (b : ℕ → ℝ) (p : CoinPolicy) : List ℕ → Notes → ℝ
  | [], _ => 0
  | r :: l, h =>
      p h r * ((1 - b (phi l r)) * (if phi l r = 0 then 1 else 0)
          + b (phi l r) * cc b p l (h ++ [(r, true)]))
        + (1 - p h r) * cc b p l (h ++ [(r, false)])

/-- `q` as a function on all natural numbers. -/
noncomputable def ext (q : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then q ⟨i, h⟩ else 0

lemma ext_val (q : Fin n → ℝ) (i : Fin n) : ext q i = q i := by simp [ext]

lemma coinChance_eq (q : Fin n → ℝ) (p : CoinPolicy) (σ : Order n) : ∀ (k m : ℕ) (h : Notes),
    m + k = n → coinChance q p σ ((List.finRange n).drop m) h = cc (ext q) p (codeFrom σ m) h
  | 0, m, h, hm => by
      have : m = n := by omega
      subst this
      rw [codeFrom_end, List.drop_eq_nil_of_le (by simp)]
      rfl
  | k + 1, m, h, hm => by
      have hm' : m < n := by omega
      rw [codeFrom_step σ hm', drop_finRange hm']
      simp only [coinChance, cc]
      rw [coinChance_eq q p σ k (m + 1) _ (by omega), coinChance_eq q p σ k (m + 1) _ (by omega),
        phi_now σ hm', ext_val]

lemma sum_phi : ∀ (k m : ℕ) (g : (ℕ → ℕ) → ℝ), ∑ l ∈ codes k m, g (phi l) = B k m g
  | 0, m, g => by simp [codes, phi, B]
  | k + 1, m, g => by
      rw [sum_codes_succ]
      exact sum_congr rfl fun j _ => sum_phi k (m + 1) (fun φ => g (φ ∘ skip j))

lemma B_congr (k m : ℕ) {g g' : (ℕ → ℕ) → ℝ} (h : ∀ φ, StrictMono φ → g φ = g' φ) :
    B k m g = B k m g' :=
  le_antisymm (B_mono k m fun φ hφ => (h φ hφ).le) (B_mono k m fun φ hφ => (h φ hφ).ge)

lemma B_zero (k m : ℕ) : B k m (fun _ => 0) = 0 := by
  have := B_mul k m 0 one
  simpa using this

/-- If the best of all is present (relative rank 0 and final rank 0), the others follow each other as in
a world without him or her. -/
lemma B_best : ∀ (k m : ℕ) (g : (ℕ → ℕ) → ℝ),
    B k (m + 1) (fun φ => if φ 0 = 0 then g (φ ∘ skip 0) else 0) = B k m (fun φ => g (fun i => φ i + 1))
  | 0, m, g => by
      have : (id ∘ skip 0 : ℕ → ℕ) = fun i => id i + 1 := by funext i; simp [skip]
      simp only [B, this]
      simp
  | k + 1, m, g => by
      simp only [B]
      rw [sum_range_succ']
      have h0 : B k (m + 1 + 1) (fun φ => if (φ ∘ skip 0) 0 = 0 then g ((φ ∘ skip 0) ∘ skip 0) else 0) = 0 := by
        refine (B_congr _ _ fun φ hφ => ?_).trans (B_zero k (m + 1 + 1))
        have h1 : 0 < φ 1 := lt_of_le_of_lt (Nat.zero_le _) (hφ Nat.zero_lt_one)
        have h2 : (φ ∘ skip 0) 0 ≠ 0 := by change φ 1 ≠ 0; omega
        exact ite_eq_right h2
      rw [h0, add_zero]
      refine sum_congr rfl fun j _ => ?_
      have ih := B_best k (m + 1) (fun ψ => g (ψ ∘ skip j))
      rw [show (fun φ : ℕ → ℕ => g fun i => (φ ∘ skip j) i + 1)
        = fun φ => g ((fun i => φ i + 1) ∘ skip j) from rfl, ← ih]
      refine congrArg _ (funext fun φ => ?_)
      have e1 : (φ ∘ skip (j + 1)) 0 = φ 0 := by simp [skip]
      have e2 : (φ ∘ skip (j + 1)) ∘ skip 0 = (φ ∘ skip 0) ∘ skip j := by
        funext i
        simp only [Function.comp, skip_zero]
        congr 1
        unfold skip; split_ifs <;> omega
      rw [e1, e2]

/-- Taking the best person out: all that counts happens before he or she comes. -/
lemma sum_cc (b : ℕ → ℝ) (p : CoinPolicy) : ∀ (k m : ℕ) (h : Notes) (g : (ℕ → ℕ) → ℝ),
    ∑ l ∈ codes (k + 1) m, g (phi l) * cc b p l h
      = (1 - b 0) * T p (fun i => b (i + 1)) k m h (fun φ => g (fun i => φ i + 1)) := by
  intro k
  -- the reward at once: offer to the present applicant, who is the best of all
  have now : ∀ (k m j : ℕ) (g : (ℕ → ℕ) → ℝ),
      ∑ l ∈ codes k (m + 1), g (phi l ∘ skip j) * ((1 - b (phi l j)) * (if phi l j = 0 then 1 else 0))
        = if j = 0 then (1 - b 0) * B k m (fun φ => g (fun i => φ i + 1)) else 0 := by
    intro k m j g
    split_ifs with hj
    · subst hj
      rw [← B_best, ← B_mul, ← sum_phi]
      refine sum_congr rfl fun l _ => ?_
      by_cases h0 : phi l 0 = 0
      · simp [h0]; ring
      · simp [h0]
    · refine sum_eq_zero fun l _ => ?_
      have : phi l j ≠ 0 := by
        have := phi_strictMono l (Nat.pos_of_ne_zero hj)
        omega
      simp [this]
  have split : ∀ (k m : ℕ) (h : Notes) (g : (ℕ → ℕ) → ℝ),
      ∑ l ∈ codes (k + 1) m, g (phi l) * cc b p l h
        = p h 0 * ((1 - b 0) * B k m (fun φ => g (fun i => φ i + 1)))
          + ∑ j ∈ range (m + 1), (p h j * ∑ l ∈ codes k (m + 1),
              (g (phi l ∘ skip j) * b (phi l j)) * cc b p l (h ++ [(j, true)])
            + (1 - p h j) * ∑ l ∈ codes k (m + 1), g (phi l ∘ skip j) * cc b p l (h ++ [(j, false)])) := by
    intro k m h g
    rw [sum_codes_succ]
    have e : ∀ j, ∑ l ∈ codes k (m + 1), g (phi (j :: l)) * cc b p (j :: l) h
        = p h j * (if j = 0 then (1 - b 0) * B k m (fun φ => g (fun i => φ i + 1)) else 0)
          + (p h j * ∑ l ∈ codes k (m + 1),
              (g (phi l ∘ skip j) * b (phi l j)) * cc b p l (h ++ [(j, true)])
            + (1 - p h j) * ∑ l ∈ codes k (m + 1), g (phi l ∘ skip j) * cc b p l (h ++ [(j, false)])) := by
      intro j
      rw [← now k m j g, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      simp only [cc, phi]
      ring
    simp only [e]
    rw [sum_add_distrib]
    congr 1
    rw [sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · intro hh; simp at hh
  induction k with
  | zero =>
      intro m h g
      rw [split]
      simp only [codes, sum_singleton, cc, T, B, mul_zero, add_zero, sum_const_zero]
      ring
  | succ k ih =>
      intro m h g
      rw [split]
      have i1 := fun j => ih (m + 1) (h ++ [(j, true)]) (fun φ => g (φ ∘ skip j) * b (φ j))
      have i2 := fun j => ih (m + 1) (h ++ [(j, false)]) (fun φ => g (φ ∘ skip j))
      simp only at i1 i2
      simp only [i1, i2, T]
      rw [mul_add, mul_sum]
      congr 1
      · ring
      · refine sum_congr rfl fun j _ => ?_
        have e : ∀ φ : ℕ → ℕ, ((fun i => φ i + 1) ∘ skip j) = fun i => (φ ∘ skip j) i + 1 := fun _ => rfl
        simp only [e]
        ring

/-- The success chance as a value in the world of relative ranks without the best person. -/
theorem coinSuccess_eq (N : ℕ) (q : Fin (N + 1) → ℝ) (p : CoinPolicy) :
    coinSuccess q p
      = (1 - ext q 0) * T p (fun i => ext q (i + 1)) N 0 [] one / ((N + 1).factorial : ℝ) := by
  unfold coinSuccess
  congr 1
  have h : ∀ σ : Order (N + 1), coinChance q p σ (List.finRange (N + 1)) []
      = cc (ext q) p (codeFrom σ 0) [] := fun σ => by
    have := coinChance_eq q p σ (N + 1) 0 [] (by omega)
    simpa using this
  simp only [h]
  rw [sum_orders (fun l => cc (ext q) p l [])]
  have := sum_cc (ext q) p N 0 [] one
  simp only [one, one_mul] at this
  exact this

/-- A policy without coins is a policy with coins that always fall on the same side. -/
noncomputable def asCoin (π : Policy) : CoinPolicy := fun h j => if π h j = true then 1 else 0

lemma chance_eq_coin (q : Fin n → ℝ) (π : Policy) (σ : Order n) : ∀ (later : List (Fin n)) (h : Notes),
    chance q π σ later h = coinChance q (asCoin π) σ later h
  | [], _ => rfl
  | t :: later, h => by
      simp only [chance, coinChance, asCoin, chance_eq_coin q π σ later]
      split_ifs <;> simp

lemma success_eq_coin (q : Fin n → ℝ) (π : Policy) : success q π = coinSuccess q (asCoin π) := by
  unfold success coinSuccess
  simp only [chance_eq_coin]

lemma asCoin_threshold (s : ℕ) : asCoin (threshold (s + 1)) = thr s := by
  funext h j
  simp [asCoin, threshold, thr]

theorem coin_theorem : CoinTheorem := by
  intro n hn q hq hmono
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have h0 : ∀ i, 0 ≤ ext q (i + 1) := fun i => by
    unfold ext; split_ifs
    · exact (hq _).1
    · exact le_rfl
  have h1 : ∀ i, ext q (i + 1) ≤ 1 := fun i => by
    unfold ext; split_ifs
    · exact (hq _).2
    · exact zero_le_one
  have ha : ∀ i j, i ≤ j → ext q (j + 1) ≤ ext q (i + 1) := fun i j hij => by
    unfold ext; split_ifs with hj hi hi
    · exact hmono _ _ (by simp) (Fin.mk_le_mk.2 (by omega))
    · omega
    · exact (hq _).1
    · exact le_rfl
  obtain ⟨s, _, hs, hopt⟩ := exists_threshold h0 h1 ha N 0
  have hc : 0 ≤ 1 - ext q 0 := by
    have : ext q 0 = q 0 := ext_val q 0
    rw [this]; exact sub_nonneg.2 (hq 0).2
  have hthr : success q (threshold (s + 1))
      = (1 - ext q 0) * V (fun i => ext q (i + 1)) N 0 one / ((N + 1).factorial : ℝ) := by
    rw [success_eq_coin, asCoin_threshold, coinSuccess_eq, hopt [] rfl]
  have hall : ∀ p : CoinPolicy, (∀ notes j, 0 ≤ p notes j ∧ p notes j ≤ 1) →
      coinSuccess q p ≤ success q (threshold (s + 1)) := fun p hp => by
    rw [hthr, coinSuccess_eq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (T_le_V h0 h1 hp N 0 [] good_one.1) hc) (by positivity)
  refine ⟨s + 1, by omega, by omega, fun π => ?_, hall⟩
  rw [success_eq_coin q π]
  refine hall _ fun h j => ?_
  unfold asCoin; split_ifs <;> simp

theorem main_theorem : MainTheorem := fun n hn q hq hmono =>
  let ⟨r, h1, h2, h3, _⟩ := coin_theorem n hn q hq hmono
  ⟨r, h1, h2, h3⟩

end Hiring
