import Herd.Explore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The law of the number who escape, and the single crossing

* `escape_formula`: the triangular equations for the final size determine the mean of `C(S, b) φ^(S - b)`, where
  `S` is the number who escape an epidemic; the answer is expressed by the weighted epidemic `vv`.
* `rr_step`: the ratio of the two epidemics, as a function of the size `b` of a group of escaping people,
  crosses the value 1 at most once, from below to above.
* `weighted_crossing`: such a ratio, with mean 1, is positively correlated with any increasing function of `b`.
-/

set_option linter.unusedSectionVars false

namespace Herd
open Finset

variable {A : Subalgebra ℝ (ℝ → ℝ)}

/-- The mean of `g (number who escape)`, starting from the state `(N, s)`; see `Herd/Explore.lean`. -/
noncomputable def ff (L : A →ₗ[ℝ] ℝ) (q : A) (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => g 0
  | N + 1 => fun s => if N + 1 ≤ s then g (N + 1) else L (binA (ff L q g N) s q)

section
variable (L : A →ₗ[ℝ] ℝ)

theorem binA_lin (n : ℕ) (q : A) (a c : ℝ) (g h : ℕ → ℝ) :
    binA (fun k => a * g k + c * h k) n q = a • binA g n q + c • binA h n q := by
  refine ext_ev fun t => ?_
  simpa using bin_lin n ((q : ℝ → ℝ) t) a c 0 g h

theorem binA_congr {n : ℕ} (q : A) {g h : ℕ → ℝ} (hg : ∀ k, k ≤ n → g k = h k) : binA g n q = binA h n q :=
  ext_ev fun t => by simpa using bin_congr hg

theorem ff_lin (q : A) (a c : ℝ) (g h : ℕ → ℝ) (N s : ℕ) :
    ff L q (fun k => a * g k + c * h k) N s = a * ff L q g N s + c * ff L q h N s := by
  induction N generalizing s with
  | zero => rfl
  | succ N ih =>
    simp only [ff]
    split_ifs with hs
    · rfl
    · rw [show ff L q (fun k => a * g k + c * h k) N = fun k => a * ff L q g N k + c * ff L q h N k from
        funext ih, binA_lin]
      simp

theorem ff_zero (q : A) {g : ℕ → ℝ} (N s : ℕ) (hg : ∀ k, k ≤ N → g k = 0) : ff L q g N s = 0 := by
  induction N generalizing s with
  | zero => exact hg 0 le_rfl
  | succ N ih =>
    simp only [ff]
    split_ifs with hs
    · exact hg _ le_rfl
    · rw [binA_congr q (h := fun _ => 0) fun k _ => ih k fun j hj => hg j (by omega)]
      have : binA (fun _ => (0 : ℝ)) s q = 0 := ext_ev fun t => by simpa using bin_const s _ 0
      rw [this, map_zero]

/-- The number who escape, on test functions that count groups of `b` who escape. -/
theorem ff_choose {x y : A} (b : ℕ) (hx : 0 < L (x ^ b)) (N s : ℕ) (hs : s ≤ N) :
    ff L (x * y) (fun j => (j.choose b : ℝ) * L (x ^ b) ^ (j - b)) N s =
      s.choose b * (L (x ^ b) ^ (N - b) * vv L x y b b (N - b) (s - b)) := by
  induction N generalizing s with
  | zero =>
    obtain rfl : s = 0 := by omega
    simp [ff, vv]
  | succ N ih =>
    rcases Nat.lt_or_ge N s with h | h
    · obtain rfl : s = N + 1 := by omega
      simp only [ff, le_refl, ite_true]
      rw [vv_of_le _ _ _ _ _ le_rfl, mul_one]
    · simp only [ff]
      rw [ite_eq_right (by omega)]
      rcases Nat.lt_or_ge s b with hb | hb
      · rw [binA_congr _ (h := fun _ => 0) fun k hk => by
          rw [ih k (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp]
        have : binA (fun _ => (0 : ℝ)) s (x * y) = 0 := ext_ev fun t => by simpa using bin_const s _ 0
        rw [this, map_zero, Nat.choose_eq_zero_of_lt hb]; simp
      · have e : binA (ff L (x * y) (fun j => (j.choose b : ℝ) * L (x ^ b) ^ (j - b)) N) s (x * y) =
            ((s.choose b : ℝ) * L (x ^ b) ^ (N - b)) •
              (x ^ b * y ^ b * binA (vv L x y b b (N - b)) (s - b) (x * y)) := by
          rw [binA_congr _ (h := fun k => (k.choose b : ℝ) *
            (fun i => L (x ^ b) ^ (N - b) * vv L x y b b (N - b) i) (k - b)) fun k hk => ih k (by omega)]
          refine ext_ev fun t => ?_
          simp only [binA_ev, smul_ev, mul_ev, pow_ev]
          have h1 := bin_choose (fun i => L (x ^ b) ^ (N - b) * vv L x y b b (N - b) i) b s
            ((x : ℝ → ℝ) t * (y : ℝ → ℝ) t)
          rw [h1, bin_smul]
          ring
        rw [e, map_smul, smul_eq_mul, show N + 1 - b = N - b + 1 by omega, vv_of_lt _ _ _ _ _ (by omega)]
        field_simp
        ring

theorem vv_one {x : A} (b e : ℕ) (hx : 0 < L (x ^ b)) (N s : ℕ) : vv L x 1 b e N s = 1 := by
  induction N generalizing s with
  | zero => rfl
  | succ N ih =>
    rcases Nat.lt_or_ge N s with h | h
    · exact vv_of_le _ _ _ _ _ h
    · rw [vv_of_lt _ _ _ _ _ h, binA_congr _ (h := fun _ => 1) fun k _ => ih k]
      have : binA (fun _ => (1 : ℝ)) s (x * 1) = 1 := ext_ev fun t => by simpa using bin_const s _ 1
      rw [this, one_pow, mul_one, mul_one, div_self hx.ne']

end

/-- A linear functional of functions on `0, ..., n` that vanishes on a triangular family is zero. -/
theorem functional_unique {n : ℕ} (F : (ℕ → ℝ) → ℝ)
    (hlin : ∀ a c g h, F (fun k => a * g k + c * h k) = a * F g + c * F h)
    (hs : ∀ g, (∀ k, k ≤ n → g k = 0) → F g = 0) (G : ℕ → ℕ → ℝ)
    (h0 : ∀ u k, k < u → G u k = 0) (h1 : ∀ u, G u u = 1) (hz : ∀ u, u ≤ n → F (G u) = 0) (g : ℕ → ℝ) :
    F g = 0 := by
  have key : ∀ m, m ≤ n + 1 → ∀ g, (∀ k, k < n + 1 - m → g k = 0) → F g = 0 := by
    intro m
    induction m with
    | zero => exact fun _ g hg => hs g fun k hk => hg k (by omega)
    | succ m ih =>
      intro hm g hg
      have hu : n + 1 - (m + 1) = n - m := by omega
      rw [hu] at hg
      have h2 := ih (by omega) (fun k => 1 * g k + (-g (n - m)) * G (n - m) k) fun k hk => by
        rcases Nat.lt_or_ge k (n - m) with h | h
        · rw [hg k h, h0 _ _ h]; simp
        · obtain rfl : k = n - m := by omega
          rw [h1]; ring
      rw [hlin, hz (n - m) (by omega)] at h2
      linarith
  exact key (n + 1) le_rfl g fun k hk => by omega

/-- `HH n b p`: the mean of `∏ y(t_i)^b` over the infected, in an epidemic among `n - b` members who
escape infection from outside with probability `p`, each `t_i` weighted with `x^b`. -/
noncomputable def HH (L : A →ₗ[ℝ] ℝ) (x y : A) (n b : ℕ) (p : ℝ) : ℝ := bin (vv L x y b b (n - b)) (n - b) p

section
variable {L : A →ₗ[ℝ] ℝ} (hL : Avg L) {x y : A}

/-- If the numbers `P i` (chance that `i` of `n` are infected) solve the triangular equations of an epidemic
with contacts `x * y`, this is the mean of `C(S, b) E[x^b]^(S - b)`, `S = n - i` the number who escape. -/
theorem escape_formula {n : ℕ} {P : ℕ → ℝ} {p : ℝ} (hq : ∀ u : ℕ, 0 < L ((x * y) ^ u))
    (hx : ∀ u : ℕ, 0 < L (x ^ u))
    (hP : ∀ u, ∑ i ∈ range (n + 1), ((n - i).choose u : ℝ) * L ((x * y) ^ u) ^ (n - i - u) * P i =
      n.choose u * (p ^ u * L ((x * y) ^ u) ^ (n - u))) (b : ℕ) :
    ∑ i ∈ range (n + 1), ((n - i).choose b : ℝ) * L (x ^ b) ^ (n - i - b) * P i =
      n.choose b * (p ^ b * L (x ^ b) ^ (n - b) * HH L x y n b p) := by
  have hev : ∀ (x y : A) (u : ℕ), 0 < L (x ^ u) →
      bin (ff L (x * y) (fun j => (j.choose u : ℝ) * L (x ^ u) ^ (j - u)) n) n p =
        n.choose u * (p ^ u * L (x ^ u) ^ (n - u) * HH L x y n u p) := by
    intro x y u hu
    rw [bin_congr (h := fun j => (j.choose u : ℝ) *
      (fun i => L (x ^ u) ^ (n - u) * vv L x y u u (n - u) i) (j - u)) fun k hk => ff_choose L u hu n k hk,
      bin_choose (fun i => L (x ^ u) ^ (n - u) * vv L x y u u (n - u) i) u n, bin_smul, HH]
    ring
  have h := functional_unique (n := n)
    (fun g => ∑ i ∈ range (n + 1), g (n - i) * P i - bin (ff L (x * y) g n) n p)
    (fun a c g h => by
      rw [show ff L (x * y) (fun k => a * g k + c * h k) n =
        fun k => a * ff L (x * y) g n k + c * ff L (x * y) h n k + 0 from
        funext fun s => by rw [ff_lin, add_zero], bin_lin]
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      ring)
    (fun g hg => by
      rw [bin_congr (h := fun _ => 0) fun k _ => ff_zero L _ n k hg, bin_const,
        Finset.sum_eq_zero fun i _ => by rw [hg _ (Nat.sub_le n i), zero_mul], sub_zero])
    (fun u j => (j.choose u : ℝ) * L ((x * y) ^ u) ^ (j - u))
    (fun u k hk => by simp [Nat.choose_eq_zero_of_lt hk]) (fun u => by simp)
    (fun u _ => by
      have e := hev (x * y) 1 u (hq u)
      rw [mul_one] at e
      rw [e, hP u, HH, bin_congr (h := fun _ => 1) fun k _ => vv_one L u u (hq u) _ _, bin_const, mul_one, sub_self])
    (fun j => (j.choose b : ℝ) * L (x ^ b) ^ (j - b))
  simp only at h
  rw [hev x y b (hx b)] at h
  linarith

variable (h : Rates L x y)
include hL h

theorem HH_mem {n b : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ HH L x y n b p ∧ HH L x y n b p ≤ 1 :=
  bin_mem h0 h1 (vv_mem hL h b b _)

theorem HH_mono {n b : ℕ} {p p' : ℝ} (h0 : 0 ≤ p) (hp : p ≤ p') (h1 : p' ≤ 1) :
    HH L x y n b p ≤ HH L x y n b p' := bin_le_arg h0 hp h1 (vv_mono hL h b b _)

omit hL h in
theorem HH_one (n b : ℕ) : HH L x y n b 1 = 1 := by rw [HH, bin_one, vv_of_le _ _ _ _ _ le_rfl]

omit hL h in
theorem HH_self (n : ℕ) (p : ℝ) : HH L x y n n p = 1 := by simp [HH, bin, vv]

/-- **The single crossing.** With `r b = ρ^b HH n b p`: if `r b ≥ 1` then `r (b + 1) ≥ 1`. -/
theorem rr_step {n b : ℕ} (hb : b < n) {ρ p : ℝ} (hρ : 0 ≤ ρ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (b + 1) * (ρ ^ b * HH L x y n b p - 1) ≤ b * (ρ ^ (b + 1) * HH L x y n (b + 1) p - 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, n = b + 1 + M := ⟨n - (b + 1), by omega⟩
  have e1 : b + 1 + M - b = M + 1 := by omega
  have e2 : b + 1 + M - (b + 1) = M := by omega
  simp only [HH, e1, e2]
  -- one member less, and more weight on short periods
  have a1 : bin (vv L x y b (b + 1) (M + 1)) (M + 1) p ≤ bin (vv L x y b (b + 1) M) M p := by
    have c1 := bin_le (n := M) h0 h1 fun k _ => vv_succ hL h b (b + 1) M k
    have c2 := bin_le (n := M) h0 h1 fun k _ => vv_succ_succ hL h b (b + 1) M k
    simp only [bin]
    nlinarith [mul_le_mul_of_nonneg_left c1 (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left c2 h0]
  have a2 : bin (vv L x y b (b + 1) M) M p ≤ bin (vv L x y (b + 1) (b + 1) M) M p :=
    bin_le h0 h1 fun k _ => vv_tilt hL h b (b + 1) M k
  -- Jensen
  have a3 := bin_le (n := M + 1) h0 h1 fun k _ => vv_bernoulli hL h b b (M + 1) k hρ
  have a4 := bin_lin (M + 1) p (b * ρ ^ (b + 1)) 0 1 (vv L x y b (b + 1) (M + 1)) fun _ => 0
  simp only [mul_zero, add_zero, zero_mul] at a4
  rw [a4, bin_smul] at a3
  have a5 := mul_le_mul_of_nonneg_left (a1.trans a2) (mul_nonneg (Nat.cast_nonneg b) (pow_nonneg hρ (b + 1)))
  linarith

/-- In an epidemic that is not empty, the extra contacts matter. -/
theorem HH_lt_one {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) (hxy : L (x * y) < L x) :
    HH L x y n 1 p < 1 := by
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 + 1 := ⟨n - 2, by omega⟩
  have hx0 : 0 < L x := by simpa using h.mean_pos 1
  have a1 : ∀ k, k ≤ M → vv L x y 1 1 (M + 1) k ≤ L (x * y) / L x := by
    intro k hk
    have := step_le hL h (b := 1) (e := 1) (m := k) (n := k) (g := vv L x y 1 1 M) (g' := fun _ => 1)
      fun q q0 q1 => bin_le q0 q1 fun j _ => (vv_mem hL h 1 1 M j).2
    rw [vv_of_lt _ _ _ _ _ hk]
    refine this.trans_eq ?_
    have e : binA (fun _ => (1 : ℝ)) k (x * y) = 1 := ext_ev fun t => by simpa using bin_const k _ 1
    rw [e, pow_one, pow_one, mul_one]
  have a2 := bin_le (n := M) h0 h1.le a1
  rw [bin_const] at a2
  have a3 := bin_le (n := M) h0 h1.le fun k _ => (vv_mem hL h 1 1 (M + 1) (k + 1)).2
  rw [bin_const] at a3
  have a4 : L (x * y) / L x < 1 := (div_lt_one hx0).2 hxy
  simp only [HH, Nat.add_sub_cancel, bin]
  nlinarith [mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 h1.le), mul_le_mul_of_nonneg_left a3 h0,
    mul_lt_mul_of_pos_left a4 (sub_pos.2 h1)]

end

/-- A sequence `d` that changes sign at most once, from `-` to `+`, and has mean 0 for the weights `w`, is
positively correlated with every increasing sequence `e`. -/
theorem weighted_crossing {n : ℕ} (hn : 1 ≤ n) {w d e : ℕ → ℝ} (hw : ∀ b, 1 ≤ b → b ≤ n → 0 < w b)
    (hd : ∀ b, 1 ≤ b → b < n → 0 ≤ d b → 0 ≤ d (b + 1)) (hd' : ∀ b, 1 ≤ b → b < n → 0 < d b → 0 < d (b + 1))
    (hsum : ∑ b ∈ Icc 1 n, w b * d b = 0) (hne : d 1 ≠ 0 ∨ d n ≠ 0)
    (he : ∀ b, 1 ≤ b → b < n → e b ≤ e (b + 1)) (hen : e 1 < e n) :
    0 < ∑ b ∈ Icc 1 n, w b * (e b * d b) := by
  classical
  -- the last value is positive, the first one negative
  have up : ∀ b, 1 ≤ b → ∀ c, b ≤ c → c ≤ n → (0 ≤ d b → 0 ≤ d c) ∧ (0 < d b → 0 < d c) ∧ e b ≤ e c := by
    intro b hb c hc
    induction c, hc using Nat.le_induction with
    | base => exact fun _ => ⟨id, id, le_rfl⟩
    | succ c hc ih =>
      intro hcn
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      exact ⟨fun h => hd c (by omega) (by omega) (h1 h), fun h => hd' c (by omega) (by omega) (h2 h),
        h3.trans (he c (by omega) (by omega))⟩
  have hpos : 0 < d n := by
    by_contra hcon
    have h1 : ∀ b ∈ Icc 1 n, w b * d b ≤ 0 := fun b hb => by
      rw [Finset.mem_Icc] at hb
      refine mul_nonpos_of_nonneg_of_nonpos (hw b hb.1 hb.2).le ?_
      by_contra h2
      exact hcon ((up b hb.1 n hb.2 le_rfl).2.1 (not_le.1 h2))
    have h2 := (Finset.sum_eq_zero_iff_of_nonpos h1).1 hsum
    have h3 : ∀ b, 1 ≤ b → b ≤ n → d b = 0 := fun b hb hbn =>
      (mul_eq_zero.1 (h2 b (Finset.mem_Icc.2 ⟨hb, hbn⟩))).resolve_left (hw b hb hbn).ne'
    exact hne.elim (fun h => h (h3 1 le_rfl hn)) fun h => h (h3 n hn le_rfl)
  have hneg : d 1 < 0 := by
    by_contra hcon
    have h1 : ∀ b ∈ Icc 1 n, 0 ≤ w b * d b := fun b hb => by
      rw [Finset.mem_Icc] at hb
      exact mul_nonneg (hw b hb.1 hb.2).le ((up 1 le_rfl b hb.1 hb.2).1 (not_lt.1 hcon))
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 hsum n (Finset.mem_Icc.2 ⟨hn, le_rfl⟩)
    exact (mul_pos (hw n hn le_rfl) hpos).ne' h2
  -- the first index `m` with `d m ≥ 0`
  have hex : ∃ b, 1 ≤ b ∧ 0 ≤ d b := ⟨n, hn, hpos.le⟩
  obtain ⟨hm1, hm2⟩ := Nat.find_spec hex
  have hmn : Nat.find hex ≤ n := Nat.find_min' hex ⟨hn, hpos.le⟩
  have hmin : ∀ b, 1 ≤ b → b < Nat.find hex → d b < 0 := fun b hb hbm => by
    have := Nat.find_min hex hbm
    push Not at this
    exact this hb
  set m := Nat.find hex
  have hterm : ∀ b ∈ Icc 1 n, 0 ≤ w b * ((e b - e m) * d b) := fun b hb => by
    rw [Finset.mem_Icc] at hb
    refine mul_nonneg (hw b hb.1 hb.2).le ?_
    rcases Nat.lt_or_ge b m with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (up b hb.1 m h.le hmn).2.2) (hmin b hb.1 h).le
    · exact mul_nonneg (sub_nonneg.2 (up m hm1 b h hb.2).2.2) ((up m hm1 b h hb.2).1 hm2)
  have key : 0 < ∑ b ∈ Icc 1 n, w b * ((e b - e m) * d b) := by
    refine Finset.sum_pos' hterm ?_
    rcases lt_or_ge (e 1) (e m) with h | h
    · exact ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩, mul_pos (hw 1 le_rfl hn) (mul_pos_of_neg_of_neg (sub_neg.2 h) hneg)⟩
    · exact ⟨n, Finset.mem_Icc.2 ⟨hn, le_rfl⟩, mul_pos (hw n hn le_rfl) (mul_pos (sub_pos.2 (h.trans_lt hen)) hpos)⟩
  have e1 : ∑ b ∈ Icc 1 n, w b * ((e b - e m) * d b) =
      ∑ b ∈ Icc 1 n, w b * (e b * d b) - e m * ∑ b ∈ Icc 1 n, w b * d b := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rwa [e1, hsum, mul_zero, sub_zero] at key

end Herd
