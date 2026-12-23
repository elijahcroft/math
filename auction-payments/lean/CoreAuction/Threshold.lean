import CoreAuction.Main
import CoreAuction.Padding
import CoreAuction.SixWinners

/-!
# The exact threshold: the conjecture holds for `w` winners if and only if `w ≤ 5`
-/

open Finset

namespace CoreAuction

/-- The conjecture (increment form) for auctions with exactly `w` winners. -/
def IncrementHolds (w : ℕ) : Prop :=
  ∀ (M N : Type) [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (S : N → Finset M) (b : N → ℝ) (W : Finset N) (j : W) (x : ℝ), W.card = w →
    (∀ i, 0 ≤ b i) → b j < x →
    Efficient S b W → Efficient S (Function.update b j x) W →
    payment S (Function.update b j x) W j - payment S b W j ≤ x - b j

/-- The conjecture (derivative form) for auctions with exactly `w` winners. -/
def DerivativeHolds (w : ℕ) : Prop :=
  ∀ (M N : Type) [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (S : N → Finset M) (b : N → ℝ) (W : Finset N) (j : W) (m : ℝ), W.card = w →
    (∀ i, 0 ≤ b i) → Efficient S b W →
    HasDerivWithinAt (fun x => payment S (Function.update b j x) W j) m (Set.Ici (b j)) (b j) →
    m ≤ 1

/-- The conjecture is the conjunction of its versions for each number of winners. -/
theorem conjecture_iff_forall : PaymentRisesNoFasterThanBid ↔ ∀ w, IncrementHolds w :=
  ⟨fun h _ M N _ _ _ _ S b W j x _ => h M N S b W j x,
    fun h M N _ _ _ _ S b W j x => h W.card M N S b W j x rfl⟩

theorem derivative_conjecture_iff_forall : MarginalIncentiveAtMostOne ↔ ∀ w, DerivativeHolds w :=
  ⟨fun h _ M N _ _ _ _ S b W j m _ => h M N S b W j m,
    fun h M N _ _ _ _ S b W j m => h W.card M N S b W j m rfl⟩

/-- If a function rises by at most `x - a` from `a` to every `x > a`, a right-hand derivative at `a`
is at most `1`. -/
theorem deriv_le_one {f : ℝ → ℝ} {a m : ℝ} (h : ∀ x, a < x → f x - f a ≤ x - a)
    (hd : HasDerivWithinAt f m (Set.Ici a) a) : m ≤ 1 := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi a) (by simp)).1
    (hd.mono Set.Ioi_subset_Ici_self)
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : a < x := hx
  rw [slope_def_field, div_le_one (by linarith)]
  exact h x hx'

/-- A function that agrees with `(A x - B) / C` on `[a, d]` has right-hand derivative `A / C` at
`a`. -/
theorem hasDeriv_of_affine {f : ℝ → ℝ} {a d A B C : ℝ} (hd : a < d)
    (h : ∀ x, a ≤ x → x ≤ d → f x = (A * x - B) / C) :
    HasDerivWithinAt f (A / C) (Set.Ici a) a := by
  have h1 : HasDerivWithinAt (fun x : ℝ => (A * x - B) / C) (A / C) (Set.Ici a) a := by
    have := (((hasDerivAt_id a).const_mul A).sub_const B).div_const C
    simpa using this.hasDerivWithinAt
  refine h1.congr_of_eventuallyEq ?_ (h a le_rfl hd.le)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hd)] with x hx hx'
  exact h x hx (le_of_lt hx')

/-- **A counterexample for every number `w ≥ 6` of winners.** All bundles are nonempty; for every bid
`t` of buyer `j` between `9` and `10` all bids are positive, `W` is the only efficient coalition, and
`j` pays `(12 t - 21) / 11`. -/
theorem counterexample_every_w (w : ℕ) (hw : 6 ≤ w) :
    ∃ (M N : Type) (_ : Fintype M) (_ : DecidableEq M) (_ : Fintype N) (_ : DecidableEq N)
      (S : N → Finset M) (b : N → ℝ) (W : Finset N) (j : W),
      W.card = w ∧ (∀ i, (S i).Nonempty) ∧ b j = 9 ∧
      ∀ t, 9 ≤ t → t ≤ 10 → (∀ i, 0 < Function.update b j t i) ∧
        (∀ T, Efficient S (Function.update b j t) T ↔ T = W) ∧
        payment S (Function.update b j t) W j = (12 * t - 21) / 11 := by
  refine ⟨Fin 6 ⊕ Fin (w - 6), Fin 10 ⊕ Fin (w - 6), inferInstance, inferInstance, inferInstance,
    inferInstance, padS Six.S, padB (Six.bids 9) (fun _ => 1), padW Six.W, padOld Six.buyer0,
    ?_, ?_, rfl, fun t h9 h10 => ?_⟩
  · rw [card_padW, Fintype.card_fin, show Six.W.card = 6 by decide]; omega
  · have h : ∀ i, (Six.S i).Nonempty := by decide
    rintro (i | k)
    · simpa [padS] using h i
    · simp [padS]
  · have e : Function.update (padB (Six.bids 9) fun _ : Fin (w - 6) => (1 : ℝ))
        ((padOld Six.buyer0 : (padW Six.W : Finset (Fin 10 ⊕ Fin (w - 6)))) : Fin 10 ⊕ Fin (w - 6)) t
        = padB (Six.bids t) fun _ => 1 := by
      rw [← Six.update_bids 9 t]; exact update_padB _ _
    have h0 : 0 < t := by linarith
    have hE := Six.efficient_iff h0
    rw [e]
    refine ⟨?_, efficient_pad_iff hE fun _ => one_pos, ?_⟩
    · rintro (i | k)
      · exact Six.bids_pos h0 i
      · exact one_pos
    · rw [payment_pad ((hE _).2 rfl) (fun _ => zero_le_one), Six.payment_buyer0 h9 h10]

/-- **Exact threshold, increment form.** The conjecture holds for all auctions with `w` winners if
and only if `w ≤ 5`. -/
theorem increment_holds_iff (w : ℕ) : IncrementHolds w ↔ w ≤ 5 := by
  constructor
  · intro h
    by_contra hw
    obtain ⟨M, N, _, _, _, _, S, b, W, j, hcard, -, hbj, ht⟩ :=
      counterexample_every_w w (by omega)
    obtain ⟨h1, h2, h3⟩ := ht 9 le_rfl (by norm_num)
    obtain ⟨-, h5, h6⟩ := ht 10 (by norm_num) le_rfl
    have e : Function.update b j 9 = b := by rw [← hbj, Function.update_eq_self]
    rw [e] at h1 h2 h3
    have := h M N S b W j 10 hcard (fun i => (h1 i).le) (by rw [hbj]; norm_num) ((h2 W).2 rfl)
      ((h5 W).2 rfl)
    rw [h6, h3, hbj] at this
    norm_num at this
  · rintro hw M N _ _ _ _ S b W j x hcard - hx hW -
    exact conjecture_true_of_card_le_five hW (by omega) j hx.le

/-- **Exact threshold, derivative form.** -/
theorem derivative_holds_iff (w : ℕ) : DerivativeHolds w ↔ w ≤ 5 := by
  constructor
  · intro h
    by_contra hw
    obtain ⟨M, N, _, _, _, _, S, b, W, j, hcard, -, hbj, ht⟩ :=
      counterexample_every_w w (by omega)
    obtain ⟨h1, h2, -⟩ := ht 9 le_rfl (by norm_num)
    have e : Function.update b j 9 = b := by rw [← hbj, Function.update_eq_self]
    rw [e] at h1 h2
    have := h M N S b W j (12 / 11) hcard (fun i => (h1 i).le) ((h2 W).2 rfl) (by
      rw [hbj]
      exact hasDeriv_of_affine (by norm_num : (9 : ℝ) < 10) fun x h9 h10 => (ht x h9 h10).2.2)
    norm_num at this
  · rintro hw M N _ _ _ _ S b W j m hcard - hW hd
    refine deriv_le_one (fun x hx => ?_) hd
    have := conjecture_true_of_card_le_five hW (by omega) j hx.le
    simpa only [Function.update_eq_self] using this

end CoreAuction
