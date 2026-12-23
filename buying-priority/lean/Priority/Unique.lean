import Priority.FirstOrder
import Mathlib.Topology.Order.IntermediateValue

/-!
# At most one equilibrium

`compare` is the heart: if `L_e` is at least `L_b` at `t`, and every class with `b_k < t` sits in `e` at a level
`L_e(e_k)` not above its level `L_b(b_k)` in `b`, then `L_b ≤ L_e` on all of `[0, t]`.
-/

namespace Priority

open Finset Filter Topology

variable {N : ℕ} {Q : Queue N}

/-- Between two points without a rate `b_k` strictly inside, `L_b` is a straight line, so a concave function that is
at least `L_b` at both ends is at least `L_b` between them. -/
theorem between {b e : Fin N → ℝ} (hb : ∀ i, 0 < b i) (he : ∀ i, 0 < e i) {u₀ t : ℝ} (h0 : 0 ≤ u₀) (h0t : u₀ < t)
    (hno : ∀ k, b k < t → b k ≤ u₀) (h1 : L Q b u₀ ≤ L Q e u₀) (h2 : L Q b t ≤ L Q e t) {u : ℝ} (hu0 : u₀ ≤ u)
    (hut : u ≤ t) : L Q b u ≤ L Q e u := by
  have hpos : 0 < t - u₀ := sub_pos.2 h0t
  have e0 := L_stretch (Q := Q) hb h0t.le hno
  have e1 := L_stretch (Q := Q) hb hut fun k hk => (hno k hk).trans hu0
  have e2 := L_stretch (Q := Q) hb (le_refl t) fun k hk => hk.le
  set p := (t - u) / (t - u₀) with hp
  set q := (u - u₀) / (t - u₀) with hq
  have hp0 : 0 ≤ p := div_nonneg (sub_nonneg.2 hut) hpos.le
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.2 hu0) hpos.le
  have hpq : p + q = 1 := by rw [hp, hq, ← add_div, div_eq_one_iff_eq hpos.ne']; ring
  have hu : p * u₀ + q * t = u := by rw [hp, hq]; field_simp; ring
  have hc := (L_concave (Q := Q) he).2 (x := u₀) (y := t) (Set.mem_Ici.2 h0) (Set.mem_Ici.2 (h0.trans h0t.le)) hp0 hq0 hpq
  simp only [smul_eq_mul, hu] at hc
  have h3 := mul_le_mul_of_nonneg_left h1 hp0
  have h4 := mul_le_mul_of_nonneg_left h2 hq0
  have h5 : L Q b u = p * L Q b u₀ + q * L Q b t := by
    rw [e0, e1, e2, ← hu]
    linear_combination (-(1 - ∑ k, Q.load k + ∑ k with b k < t, Q.load k)) * hpq
  linarith

theorem compare_step {b e : Fin N → ℝ} (hb : ∀ i, 0 < b i) (he : ∀ i, 0 < e i) {β t : ℝ} (hβ : 0 < β) (hβt : β < t)
    (hno : ∀ k, b k < t → b k ≤ β) (htop : ∃ k, t ≤ b k) (ht : L Q b t ≤ L Q e t)
    (hlev : ∀ k, b k < t → L Q e (e k) ≤ L Q b (b k)) : L Q b β ≤ L Q e β := by
  by_contra hcon
  have hcon := not_le.1 hcon
  obtain ⟨top, htop⟩ := htop
  have hlt : L Q b β < L Q b t := L_lt hb hβt htop
  obtain ⟨v, ⟨hv1, hv2⟩, hv⟩ : ∃ v ∈ Set.Icc β t, L Q e v = L Q b β :=
    intermediate_value_Icc hβt.le (L_continuous he).continuousOn ⟨hcon.le, hlt.le.trans ht⟩
  have hβv : β < v := lt_of_le_of_ne hv1 (by rintro rfl; exact hcon.ne hv)
  have hv0 : 0 < v := hβ.trans hβv
  have hev : ∀ k, b k < t → e k ≤ v := by
    intro k hk
    by_contra hvk
    have h1 := L_lt (Q := Q) he (not_le.1 hvk) le_rfl
    have h2 := (hlev k hk).trans (L_mono hb (hno k hk))
    linarith
  -- every class, compared at the points `v` and `t`
  have hterm : ∀ k, (if b k < t then 0 else Q.load k)
      - t / v * ((if b k < t then 0 else Q.load k) - Q.load k * max (1 - v / e k) 0)
        ≤ Q.load k * max (1 - t / e k) 0 := by
    intro k
    have hr := (Q.load_pos k).le
    split_ifs with hk
    · have h1 : max (1 - v / e k) 0 = 0 := by
        rw [max_eq_right]; rw [sub_nonpos, one_le_div (he k)]; exact hev k hk
      rw [h1]
      have := mul_nonneg hr (le_max_right (1 - t / e k) 0)
      linarith
    · have h1 : 1 - t / v * (1 - max (1 - v / e k) 0) ≤ max (1 - t / e k) 0 := by
        rcases le_total (1 - v / e k) 0 with h2 | h2
        · rw [max_eq_right h2]
          have h3 : 1 ≤ t / v := (one_le_div hv0).2 hv2
          exact le_trans (by linarith) (le_max_right _ _)
        · rw [max_eq_left h2]
          have h3 : t / v * (1 - (1 - v / e k)) = t / e k := by field_simp; ring
          rw [h3]; exact le_max_left _ _
      have := mul_le_mul_of_nonneg_left h1 hr
      linarith
  have hsum := sum_le_sum fun k (_ : k ∈ univ) => hterm k
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib] at hsum
  have hR : ∑ k, (if b k < t then 0 else Q.load k) = ∑ k, Q.load k - ∑ k with b k < t, Q.load k := by
    rw [sum_filter, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by split_ifs <;> ring
  have e1 := L_stretch (Q := Q) hb hβt.le hno
  have e2 := L_stretch (Q := Q) hb (le_refl t) fun k hk => hk.le
  have e3 := L_eq (Q := Q) he t
  have e4 := L_eq (Q := Q) he v
  rw [hR] at hsum
  set S := ∑ k, Q.load k / b k - ∑ k with b k < t, Q.load k / b k
  have hS : 0 < S := by
    have : 0 < (t - β) * S := by linarith
    exact (mul_pos_iff_of_pos_left (sub_pos.2 hβt)).1 this
  have h5 : L Q e t ≤ (1 - ∑ k, Q.load k + ∑ k with b k < t, Q.load k) + t / v * (β * S) := by
    have h6 : ∑ k, Q.load k - ∑ k with b k < t, Q.load k - ∑ k, Q.load k * max (1 - v / e k) 0 = β * S := by
      linarith
    rw [h6] at hsum
    linarith
  have h7 : t / v * (β * S) < t * S := by
    have h8 : β / v < 1 := (div_lt_one hv0).2 hβv
    have h9 : t / v * (β * S) = β / v * (t * S) := by ring
    rw [h9]
    have : 0 < t * S := mul_pos (hβ.trans hβt) hS
    nlinarith
  linarith

/-- **Comparison lemma.** -/
theorem compare {b e : Fin N → ℝ} (hb : ∀ i, 0 < b i) (he : ∀ i, 0 < e i) :
    ∀ n : ℕ, ∀ t, 0 < t → #{k | b k < t} = n → (∃ k, t ≤ b k) → L Q b t ≤ L Q e t →
      (∀ k, b k < t → L Q e (e k) ≤ L Q b (b k)) → ∀ u, 0 ≤ u → u ≤ t → L Q b u ≤ L Q e u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht hn htop hLt hlev u hu hut
    rcases ({k | b k < t} : Finset (Fin N)).eq_empty_or_nonempty with hemp | hne
    · refine between hb he le_rfl ht (fun k hk => ?_) ?_ hLt hu hut
      · have : k ∈ ({k | b k < t} : Finset (Fin N)) := by simpa using hk
        rw [hemp] at this
        exact absurd this (notMem_empty k)
      · rw [L_zero hb, L_zero he]
    · obtain ⟨j, hj, hmax⟩ := exists_max_image _ b hne
      have hj := (mem_filter.1 hj).2
      have hno : ∀ k, b k < t → b k ≤ b j := fun k hk => hmax k (by simpa using hk)
      have hs := compare_step hb he (hb j) hj hno htop hLt hlev
      rcases le_total u (b j) with h | h
      · exact ih _ (hn ▸ card_lt_card (filter_ssubset hj)) (b j) (hb j) rfl ⟨j, le_rfl⟩ hs
          (fun k hk => hlev k (hk.trans hj)) u hu h
      · exact between hb he (hb j).le hj hno hs hLt h hut

theorem L_scale (d : Fin N → ℝ) {lam : ℝ} (hl : 0 < lam) (hd : ∀ i, 0 < d i) (u : ℝ) :
    L Q (fun k => d k / lam) u = L Q d (lam * u) := by
  rw [L_eq (fun k => div_pos (hd k) hl), L_eq hd]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have := (hd k).ne'
  congr 3
  field_simp

/-- If `L_b(u) ≤ L_d(lam u)` near `0`, the first slopes satisfy `∑ r_k / b_k ≤ lam ∑ r_k / d_k`. -/
theorem slope_le {b d : Fin N → ℝ} (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 < d i) {lam t : ℝ} (ht : 0 < t)
    (h : ∀ u, 0 ≤ u → u ≤ t → L Q b u ≤ L Q d (lam * u)) :
    ∑ k, Q.load k / b k ≤ lam * ∑ k, Q.load k / d k := by
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), u < t ∧ ∀ k, u < b k :=
    (gt_mem_nhds ht).and (eventually_all.2 fun k => gt_mem_nhds (hb k))
  obtain ⟨u, ⟨hut, hub⟩, hu⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hu : 0 < u := hu
  have h1 := h u hu.le hut.le
  rw [L_eq hb, L_eq hd] at h1
  have h2 : ∑ k, Q.load k * max (1 - u / b k) 0 = ∑ k, Q.load k - u * ∑ k, Q.load k / b k := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have := (hb k).ne'
    rw [max_eq_left (sub_nonneg.2 ((div_le_one (hb k)).2 (hub k).le))]
    field_simp
  have h3 : ∑ k, Q.load k - lam * u * ∑ k, Q.load k / d k ≤ ∑ k, Q.load k * max (1 - lam * u / d k) 0 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun k _ => ?_
    have h4 := mul_le_mul_of_nonneg_left (le_max_left (1 - lam * u / d k) 0) (Q.load_pos k).le
    have h5 : Q.load k - lam * u * (Q.load k / d k) = Q.load k * (1 - lam * u / d k) := by ring
    rw [h5]; exact h4
  have h6 : u * ∑ k, Q.load k / b k ≤ u * (lam * ∑ k, Q.load k / d k) := by
    rw [h2] at h1
    linarith
  exact le_of_mul_le_mul_left h6 hu

/-- Rates `b` with mean wait `W` satisfying all first-order conditions. -/
structure Solves (Q : Queue N) (b : Fin N → ℝ) (W : ℝ → ℝ) : Prop where
  pos : ∀ i, 0 < b i
  wait : IsWait Q b W
  foc : ∀ i, M (L Q b) (area Q W) (b i) = 1 / (Q.cost i * Q.W0)

theorem Solves.lt_iff {b : Fin N → ℝ} {W : ℝ → ℝ} (h : Solves Q b W) (i j : Fin N) :
    b i < b j ↔ Q.cost i < Q.cost j := by
  have : Nonempty (Fin N) := ⟨i⟩
  have h1 := (queue_prof h.pos h.wait).M_strictAnti.lt_iff_gt (Set.mem_Ioi.2 (h.pos j)) (Set.mem_Ioi.2 (h.pos i))
  rw [h.foc i, h.foc j, one_div_lt_one_div (mul_pos (Q.cost_pos j) Q.W0_pos) (mul_pos (Q.cost_pos i) Q.W0_pos),
    mul_lt_mul_iff_left₀ Q.W0_pos] at h1
  exact h1.symm

variable {b d : Fin N → ℝ} {W Z : ℝ → ℝ}

/-- One step of the induction: `w` is the rate at which `L_d` takes the value `L_b(b_i)`. -/
theorem step (hb : Solves Q b W) (hd : Solves Q d Z) (hs : ∑ k, Q.load k / d k ≤ ∑ k, Q.load k / b k) {i : Fin N}
    (hlev : ∀ k, b k < b i → L Q d (d k) ≤ L Q b (b k)) {w : ℝ} (hw : 0 < w) (hwL : L Q d w = L Q b (b i)) :
    b i ≤ w ∧ d i ≤ w ∧ w * M (L Q d) (area Q Z) w ≤ b i * M (L Q b) (area Q W) (b i) ∧
      ∀ u, 0 ≤ u → u ≤ b i → L Q b u ≤ L Q d (w / b i * u) := by
  have : Nonempty (Fin N) := ⟨i⟩
  have hbi := hb.pos i
  have hl : 0 < w / b i := div_pos hw hbi
  have hlb : w / b i * b i = w := div_mul_cancel₀ _ hbi.ne'
  have hcmp : ∀ u, 0 ≤ u → u ≤ b i → L Q b u ≤ L Q d (w / b i * u) := by
    intro u hu hui
    rw [← L_scale d hl hd.pos]
    refine compare hb.pos (fun k => div_pos (hd.pos k) hl) _ (b i) hbi rfl ⟨i, le_rfl⟩ ?_ ?_ u hu hui
    · rw [L_scale d hl hd.pos, hlb, hwL]
    · intro k hk
      rw [L_scale d hl hd.pos, mul_div_cancel₀ _ hl.ne']
      exact hlev k hk
  have hsd : 0 < ∑ k, Q.load k / d k := sum_pos (fun k _ => div_pos (Q.load_pos k) (hd.pos k)) univ_nonempty
  have hl1 : 1 ≤ w / b i := by
    have h1 := hs.trans (slope_le hb.pos hd.pos hbi hcmp)
    by_contra hcon
    have := mul_lt_mul_of_pos_right (not_le.1 hcon) hsd
    linarith
  have hbw : b i ≤ w := (one_le_div hbi).1 hl1
  have hM : w * M (L Q d) (area Q Z) w ≤ b i * M (L Q b) (area Q W) (b i) := by
    have h1 := (queue_prof hb.pos hb.wait).area_le (queue_prof hd.pos hd.wait) hl hbi.le hcmp
    rw [hlb] at h1
    have h2 : w * M (L Q d) (area Q Z) w = area Q Z w / w - 1 / L Q d w ^ 2 := by
      unfold M; field_simp
    have h3 : b i * M (L Q b) (area Q W) (b i) = area Q W (b i) / b i - 1 / L Q b (b i) ^ 2 := by
      unfold M; field_simp
    rw [h2, h3, hwL]
    have h4 : area Q Z w / w ≤ area Q W (b i) / b i := by
      rw [div_le_iff₀ hw]
      calc area Q Z w ≤ w / b i * area Q W (b i) := h1
        _ = area Q W (b i) / b i * w := by ring
    linarith
  refine ⟨hbw, ?_, hM, hcmp⟩
  have hm : 0 < 1 / (Q.cost i * Q.W0) := one_div_pos.2 (mul_pos (Q.cost_pos i) Q.W0_pos)
  by_contra hcon
  have h5 := (queue_prof hd.pos hd.wait).M_strictAnti (Set.mem_Ioi.2 hw) (Set.mem_Ioi.2 (hd.pos i)) (not_le.1 hcon)
  rw [hd.foc i] at h5
  rw [hb.foc i] at hM
  have h6 := mul_lt_mul_of_pos_left h5 hw
  have h7 := mul_le_mul_of_nonneg_right hbw hm.le
  linarith

/-- Such a `w` exists, at most the highest rate in `d`. -/
theorem exists_w (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 < d i) (i : Fin N) {top : Fin N} (htop : ∀ k, d k ≤ d top) :
    ∃ w, 0 < w ∧ w ≤ d top ∧ L Q d w = L Q b (b i) := by
  have : Nonempty (Fin N) := ⟨i⟩
  have h0 : L Q d 0 < L Q b (b i) := by rw [L_zero hd]; exact L_inc hb (hb i)
  have h1 : L Q b (b i) ≤ L Q d (d top) := by rw [L_eq_one hd htop]; exact L_le_one hb _
  obtain ⟨w, ⟨hw0, hw1⟩, hw⟩ := intermediate_value_Icc (hd top).le (L_continuous (Q := Q) hd).continuousOn ⟨h0.le, h1⟩
  refine ⟨w, lt_of_le_of_ne hw0 ?_, hw1, hw⟩
  rintro rfl
  exact h0.ne hw

/-- Every class sits in `d` at a level not above its level in `b`. -/
theorem levels (hb : Solves Q b W) (hd : Solves Q d Z) (hs : ∑ k, Q.load k / d k ≤ ∑ k, Q.load k / b k)
    {top : Fin N} (htop : ∀ k, d k ≤ d top) :
    ∀ n : ℕ, ∀ i, #{k | b k < b i} = n → L Q d (d i) ≤ L Q b (b i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn
    obtain ⟨w, hw, -, hwL⟩ := exists_w (Q := Q) hb.pos hd.pos i htop
    have h := step hb hd hs (i := i) (fun k hk => ih _ (hn ▸ card_lt_card (filter_ssubset hk)) k rfl) hw hwL
    rw [← hwL]
    exact L_mono hd.pos h.2.1

theorem half (hb : Solves Q b W) (hd : Solves Q d Z) (hs : ∑ k, Q.load k / d k ≤ ∑ k, Q.load k / b k)
    {top : Fin N} (htop : ∀ k, Q.cost k ≤ Q.cost top) :
    b top = d top ∧ ∑ k, Q.load k / b k ≤ ∑ k, Q.load k / d k ∧
      ∀ u, 0 ≤ u → u ≤ b top → L Q b u ≤ L Q d u := by
  have ht : ∀ k, d k ≤ d top := fun k => not_lt.1 fun h => absurd ((hd.lt_iff _ _).1 h) (not_lt.2 (htop k))
  obtain ⟨w, hw, hwt, hwL⟩ := exists_w (Q := Q) hb.pos hd.pos top ht
  obtain ⟨h1, h2, h3, h4⟩ := step hb hd hs (i := top) (fun k _ => levels hb hd hs ht _ k rfl) hw hwL
  obtain rfl : w = d top := le_antisymm hwt h2
  rw [hb.foc, hd.foc] at h3
  have hm : 0 < 1 / (Q.cost top * Q.W0) := one_div_pos.2 (mul_pos (Q.cost_pos top) Q.W0_pos)
  have h5 : b top = d top := le_antisymm h1 (le_of_mul_le_mul_right h3 hm)
  have h6 : d top / b top = 1 := by rw [h5]; exact div_self (hd.pos top).ne'
  rw [h6] at h4
  have h7 := slope_le hb.pos hd.pos (hb.pos top) h4
  simp only [one_mul] at h4 h7
  exact ⟨h5, h7, h4⟩

theorem solves_unique (hb : Solves Q b W) (hd : Solves Q d Z) : b = d := by
  funext i
  have : Nonempty (Fin N) := ⟨i⟩
  obtain ⟨top, htop⟩ := Finite.exists_max Q.cost
  have hL : ∀ u, 0 ≤ u → u ≤ b top → L Q b u = L Q d u := by
    rcases le_total (∑ k, Q.load k / d k) (∑ k, Q.load k / b k) with hs | hs
    · obtain ⟨h1, h2, h3⟩ := half hb hd hs htop
      obtain ⟨-, -, h4⟩ := half hd hb h2 htop
      exact fun u hu hut => le_antisymm (h3 u hu hut) (h4 u hu (h1 ▸ hut))
    · obtain ⟨h1, h2, h3⟩ := half hd hb hs htop
      obtain ⟨-, -, h4⟩ := half hb hd h2 htop
      exact fun u hu hut => le_antisymm (h4 u hu hut) (h3 u hu (h1 ▸ hut))
  have hit : b i ≤ b top := not_lt.1 fun h => absurd ((hb.lt_iff _ _).1 h) (not_lt.2 (htop i))
  have h1 : M (L Q b) (area Q W) (b i) = M (L Q d) (area Q Z) (b i) := by
    unfold M
    rw [hL _ (hb.pos i).le hit, (queue_prof hb.pos hb.wait).area_unique (queue_prof hd.pos hd.wait) (hb.pos i).le
      fun u hu hui => hL u hu (hui.trans hit)]
  rw [hb.foc, ← hd.foc] at h1
  exact ((queue_prof hd.pos hd.wait).M_strictAnti.injOn (Set.mem_Ioi.2 (hd.pos i)) (Set.mem_Ioi.2 (hb.pos i)) h1).symm

theorem IsEquilibrium.solves (h : IsEquilibrium Q b) : ∃ W, Solves Q b W := by
  obtain ⟨hb, W, hW, h⟩ := h
  exact ⟨W, hb, hW, fun i => first_order hb hW (h i)⟩

theorem Solves.isEquilibrium (h : Solves Q b W) : IsEquilibrium Q b :=
  ⟨h.pos, W, h.wait, fun i => haveI : Nonempty (Fin N) := ⟨i⟩; of_first_order h.pos h.wait (h.foc i)⟩

/-- **At most one equilibrium.** -/
theorem equilibrium_unique (hb : IsEquilibrium Q b) (hd : IsEquilibrium Q d) : b = d := by
  obtain ⟨W, hW⟩ := hb.solves
  obtain ⟨Z, hZ⟩ := hd.solves
  exact solves_unique hW hZ

theorem equilibrium_ordered : EquilibriumOrdered := by
  intro N Q b hb i j
  obtain ⟨W, hW⟩ := hb.solves
  exact hW.lt_iff i j

theorem nothing_is_not_better : NothingIsNotBetter := by
  intro N Q b hb W hW
  obtain ⟨hpos, W', hW', hbest⟩ := hb
  have hlim : Tendsto W (𝓝[>] 0) (𝓝 (Q.W0 / (1 - ∑ k, Q.load k) ^ 2)) := by
    have ha := (alpha_pos Q).ne'
    have h1 : Tendsto (fun t => Q.W0 / ((1 - ∑ k, Q.load k) * L Q b t)) (𝓝[>] 0)
        (𝓝 (Q.W0 / ((1 - ∑ k, Q.load k) * L Q b 0))) := by
      refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
      have h0 : (1 - ∑ k, Q.load k) * L Q b 0 ≠ 0 := by rw [L_zero hpos]; exact mul_ne_zero ha ha
      exact continuousAt_const.div (continuousAt_const.mul (L_continuous hpos).continuousAt) h0
    rw [L_zero hpos, ← pow_two] at h1
    refine h1.congr' ?_
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k, t < b k := eventually_all.2 fun k => gt_mem_nhds (hpos k)
    filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    have ht0 : 0 < t := ht0
    have h3 := (closed_form N Q b hpos W hW).2.2.2 t ht0 fun k => not_lt.2 (ht k).le
    have h4 : t * W t = t * (Q.W0 / ((1 - ∑ k, Q.load k) * L Q b t)) := by rw [h3]; ring
    exact (mul_left_cancel₀ ht0.ne' h4).symm
  refine ⟨hlim, fun i => ?_⟩
  have hWW : ∀ a, 0 < a → W a = W' a := (wait_exists_unique N Q b hpos).2 W W' hW hW'
  have h5 : Tendsto (fun a => Q.cost i * W a + a) (𝓝[>] 0)
      (𝓝 (Q.cost i * (Q.W0 / (1 - ∑ k, Q.load k) ^ 2) + 0)) :=
    (hlim.const_mul _).add (tendsto_id.mono_left nhdsWithin_le_nhds)
  rw [add_zero] at h5
  refine ge_of_tendsto h5 ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [hWW a ha, hWW _ (hpos i)]
  exact hbest i a ha

end Priority
