import SumDiff.Count
import SumDiff.Ball

/-!
# The theorem, and the conjecture is false
-/

namespace SumDiff

open Finset

/-! ### The two indices are attained -/

lemma exists_injective (V : Type) [Finite V] : ∃ f : V → ℤ, Function.Injective f := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  exact ⟨fun v => ((e v : ℕ) : ℤ), fun v w h => e.injective (Fin.ext (by simpa using h))⟩

theorem indices_are_attained : IndicesAreAttained := by
  intro V _ G
  obtain ⟨f₀, hf₀⟩ := exists_injective V
  refine ⟨fun f => ⟨sums_finite G f, differences_finite G f⟩, ?_, ?_, fun f hf => ⟨?_, ?_⟩⟩
  · exact Nat.sInf_mem (s := {m | ∃ f : V → ℤ, Function.Injective f ∧ (sums G f).ncard = m})
      ⟨_, f₀, hf₀, rfl⟩
  · exact Nat.sInf_mem (s := {m | ∃ f : V → ℤ, Function.Injective f ∧ (differences G f).ncard = m})
      ⟨_, f₀, hf₀, rfl⟩
  · exact Nat.sInf_le ⟨f, hf, rfl⟩
  · exact Nat.sInf_le ⟨f, hf, rfl⟩

/-! ### The starting vector and the seven vertices -/

/-- `(1, 1, 1, -2, 0, ..., 0)`. -/
def start (k : ℕ) : Fin k → ℤ := fun i => if (i : ℕ) < 3 then 1 else if (i : ℕ) = 3 then -2 else 0

lemma start_bound (k : ℕ) (i : Fin k) : |start k i| ≤ 2 := by
  unfold start; split_ifs <;> simp

section seven

variable {k : ℕ} (hk : 4 ≤ k)

/-- The fourth place. -/
def three : Fin k := ⟨3, by omega⟩

lemma start_three : start k (three hk) = -2 := by simp [start, three]

lemma start_lt (i : Fin k) (hi : (i : ℕ) < 3) : start k i = 1 := by simp [start, hi]

lemma ne_three (i : Fin k) (hi : (i : ℕ) < 3) : i ≠ three hk := by
  intro h; rw [h] at hi; simp [three] at hi

/-- `wᵢ = 2 eᵢ - z`. -/
def wv (i : Fin k) : Fin k → ℤ := Pi.single i 2 - start k

/-- `vᵢ = 2 e₄ - wᵢ`. -/
def vv (i : Fin k) : Fin k → ℤ := Pi.single (three hk) 2 - wv i

lemma wv_mem (i : Fin k) {R : ℕ} (hR : 2 ≤ R) : wv i ∈ ball (start k) R :=
  ball_mono _ (by omega) (step_mem _ (self_mem _ 0) i)

lemma vv_mem (i : Fin k) {R : ℕ} (hR : 2 ≤ R) : vv hk i ∈ ball (start k) R :=
  ball_mono _ hR (step_mem _ (step_mem _ (self_mem _ 0) i) (three hk))

/-- The fourth entries of `wᵢ`, `vᵢ` are `2` and `0`; the one of `z` is `-2`. -/
lemma wv_three (i : Fin k) (hi : (i : ℕ) < 3) : wv i (three hk) = 2 := by
  simp [wv, start_three, (ne_three hk i hi).symm]

lemma vv_three (i : Fin k) (hi : (i : ℕ) < 3) : vv hk i (three hk) = 0 := by
  simp [vv, wv_three hk i hi]

lemma vv_self (i : Fin k) (hi : (i : ℕ) < 3) : vv hk i i = -1 := by
  simp [vv, wv, start_lt i hi, ne_three hk i hi]

lemma vv_other (i j : Fin k) (hj : (j : ℕ) < 3) (hij : i ≠ j) : vv hk i j = 1 := by
  simp [vv, wv, start_lt j hj, ne_three hk j hj, hij.symm]

/-- The triangle. -/
lemma vv_add (i j l : Fin k) (hi : (i : ℕ) < 3) (hj : (j : ℕ) < 3) (hl : (l : ℕ) < 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : vv hk i + vv hk j = Pi.single l 2 := by
  funext x
  rw [Pi.add_apply]
  have hiv : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have hilv : (i : ℕ) ≠ l := fun h => hil (Fin.ext h)
  have hjlv : (j : ℕ) ≠ l := fun h => hjl (Fin.ext h)
  by_cases h1 : x = i
  · subst h1; rw [vv_self hk x hi, vv_other hk j x hi hij.symm]; simp [hil]
  by_cases h2 : x = j
  · subst h2; rw [vv_self hk x hj, vv_other hk i x hj hij]; simp [hjl]
  by_cases h3 : x = l
  · subst h3; rw [vv_other hk i x hl hil, vv_other hk j x hl hjl]; simp
  by_cases h4 : x = three hk
  · subst h4; rw [vv_three hk i hi, vv_three hk j hj]; simp [h3]
  · have hx : ¬ (x : ℕ) < 3 := by
      intro hx
      have e1 : (x : ℕ) ≠ i := fun h => h1 (Fin.ext h)
      have e2 : (x : ℕ) ≠ j := fun h => h2 (Fin.ext h)
      have e3 : (x : ℕ) ≠ l := fun h => h3 (Fin.ext h)
      omega
    have hx' : (x : ℕ) ≠ 3 := fun h => h4 (Fin.ext h)
    simp [vv, wv, start, h1, h2, h3, h4, hx, hx']

include hk in
/-- The seven vertices lie in the ball: a triangle `v₁ v₂ v₃` and paths `z wᵢ vᵢ`. -/
lemma seven_vertices (R : ℕ) (hR : 2 ≤ R) :
    ∃ w v : Fin 3 → ball (start k) R,
      (∀ i, (ballGraph (start k) R).Adj ⟨start k, self_mem _ R⟩ (w i)) ∧
      (∀ i, (ballGraph (start k) R).Adj (w i) (v i)) ∧
      (∀ i j, i ≠ j → (ballGraph (start k) R).Adj (v i) (v j)) ∧
      (∀ i, v i ≠ ⟨start k, self_mem _ R⟩) ∧ ∀ i j, w i ≠ v j := by
  let c : Fin 3 → Fin k := fun i => ⟨i, by omega⟩
  have hc : ∀ i, (c i : ℕ) < 3 := fun i => i.2
  have hci : ∀ i j, i ≠ j → c i ≠ c j := fun i j h h' => h (Fin.ext (by
    have := congrArg Fin.val h'; exact this))
  have hwv : ∀ i j, (wv (c i) : Fin k → ℤ) ≠ vv hk (c j) := by
    intro i j h
    have := congrFun h (three hk)
    rw [vv_three hk _ (hc j), wv_three hk _ (hc i)] at this; omega
  refine ⟨fun i => ⟨wv (c i), wv_mem _ hR⟩, fun i => ⟨vv hk (c i), vv_mem hk _ hR⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine fun i => ⟨fun h => ?_, c i, by simp [wv]⟩
    have := congrFun (congrArg Subtype.val h) (three hk)
    simp only at this
    rw [wv_three hk _ (hc i), start_three hk] at this; omega
  · exact fun i => ⟨fun h => hwv i i (congrArg Subtype.val h), three hk, by simp [vv]⟩
  · intro i j hij
    obtain ⟨l, hil, hjl⟩ : ∃ l : Fin 3, i ≠ l ∧ j ≠ l := by revert i j; decide
    refine ⟨fun h => ?_, c l, vv_add hk _ _ _ (hc i) (hc j) (hc l) (hci _ _ hij) (hci _ _ hil)
      (hci _ _ hjl)⟩
    have := congrFun (congrArg Subtype.val h) (c i)
    simp only at this
    rw [vv_self hk _ (hc i), vv_other hk _ _ (hc i) (hci _ _ hij).symm] at this; omega
  · intro i h
    have := congrFun (congrArg Subtype.val h) (three hk)
    simp only at this
    rw [vv_three hk _ (hc i), start_three hk] at this; omega
  · exact fun i j h => hwv i j (congrArg Subtype.val h)

end seven

/-! ### The difference index -/

/-- Seven such vertices in any graph, and a numbering in which every edge is a step: then there are two
relations that are not parallel. -/
lemma relations_of_seven {V : Type} (G : SimpleGraph V) (f : V → ℤ) (hf : Function.Injective f)
    {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℤ) (hpos : ∀ i, 0 < d i)
    (hlab : ∀ u v, G.Adj u v → ∃ x : Lab ι, f v = f u + val d x)
    (z : V) (w v : Fin 3 → V) (hzw : ∀ i, G.Adj z (w i)) (hwv : ∀ i, G.Adj (w i) (v i))
    (hvv : ∀ i j, i ≠ j → G.Adj (v i) (v j)) (hvz : ∀ i, v i ≠ z) (hne : ∀ i j, w i ≠ v j) :
    ∃ r₁ r₂ : ι → ℤ, ev d r₁ = 0 ∧ ev d r₂ = 0 ∧ (∀ i, |r₁ i| ≤ 5) ∧ (∀ i, |r₂ i| ≤ 5) ∧
      ∃ i j, r₁ i * r₂ j - r₁ j * r₂ i ≠ 0 := by
  obtain ⟨a, ha⟩ := hlab _ _ (hvv 0 1 (by decide))
  obtain ⟨b, hb⟩ := hlab _ _ (hvv 1 2 (by decide))
  obtain ⟨c, hc⟩ := hlab _ _ (hvv 2 0 (by decide))
  choose g hg using fun i => hlab _ _ (hzw i)
  choose h hh using fun i => hlab _ _ (hwv i)
  have hv : ∀ i, f (v i) = f z + (val d (g i) + val d (h i)) := by
    intro i; rw [hh, hg]; ring
  have z' : ∀ i, val d (g i) + val d (h i) ≠ 0 := by
    intro i h0
    exact hvz i (hf (by rw [hv, h0, add_zero]))
  have w' : ∀ i j, val d (g i) ≠ val d (g j) + val d (h j) := by
    intro i j h0
    exact hne i j (hf (by rw [hv, hg, h0]))
  rw [hv 0, hv 1] at ha
  rw [hv 1, hv 2] at hb
  rw [hv 2, hv 0] at hc
  exact two_relations hpos a b c (g 0) (h 0) (g 1) (h 1) (g 2) (h 2) (by linarith) (by linarith)
    (by linarith) (z' 0) (z' 1) (z' 2) (w' 0 1) (w' 0 2) (w' 1 0) (w' 1 2) (w' 2 0) (w' 2 1)

/-- With at most `k` differences, the ball can only have `(300 R + 1) ^ (k - 2)` vertices. -/
lemma card_ball_le {k : ℕ} (hk : 4 ≤ k) (R : ℕ) (hR : 2 ≤ R) (f : ball (start k) R → ℤ)
    (hf : Function.Injective f) (hD : (differences (ballGraph (start k) R) f).ncard ≤ k) :
    (ball (start k) R).card ≤ (300 * R + 1) ^ (k - 2) := by
  classical
  have hfin := differences_finite (ballGraph (start k) R) f
  -- the differences that occur are the index set
  let D : Finset ℤ := hfin.toFinset
  have hDcard : Fintype.card D ≤ k := by
    rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ hfin]; exact hD
  have hpos : ∀ i : D, 0 < (i : ℤ) := by
    rintro ⟨x, hx⟩
    obtain ⟨u, v, huv, rfl⟩ := hfin.mem_toFinset.1 hx
    exact abs_pos.2 (sub_ne_zero.2 fun h => huv.ne (hf h))
  -- every edge is a step
  have hlab : ∀ u v, (ballGraph (start k) R).Adj u v →
      ∃ x : Lab D, f v = f u + val (fun i : D => (i : ℤ)) x := by
    intro u v huv
    have hx : |f v - f u| ∈ D := hfin.mem_toFinset.2 ⟨v, u, huv.symm, rfl⟩
    rcases le_total 0 (f v - f u) with h | h
    · refine ⟨(true, ⟨_, hx⟩), ?_⟩
      have : val (fun i : D => (i : ℤ)) (true, ⟨_, hx⟩) = |f v - f u| := by simp [val, sg]
      rw [this, abs_of_nonneg h]; ring
    · refine ⟨(false, ⟨_, hx⟩), ?_⟩
      have : val (fun i : D => (i : ℤ)) (false, ⟨_, hx⟩) = -|f v - f u| := by simp [val, sg]
      rw [this, abs_of_nonpos h]; ring
  obtain ⟨w, v, hzw, hwv, hvv, hvz, hne⟩ := seven_vertices hk R hR
  obtain ⟨r₁, r₂, e₁, e₂, b₁, b₂, i, j, hij⟩ :=
    relations_of_seven _ f hf _ hpos hlab _ w v hzw hwv hvv hvz hne
  -- every vertex is reached by at most `R` steps
  have hpath : ∀ x : ball (start k) R, ∃ n : D → ℤ, (∀ i, |n i| ≤ R) ∧
      f x - f ⟨start k, self_mem _ R⟩ = ev (fun i : D => (i : ℤ)) n := by
    refine ball_induction (start k) R
      (fun r x => ∃ n : D → ℤ, (∀ i, |n i| ≤ r) ∧
        f x - f ⟨start k, self_mem _ R⟩ = ev (fun i : D => (i : ℤ)) n) ?_ ?_ ?_
    · exact ⟨0, by simp, by simp [ev]⟩
    · rintro r x ⟨n, hn, hx⟩
      exact ⟨n, fun i => (hn i).trans (by push_cast; linarith), hx⟩
    · rintro r x y hxy ⟨n, hn, hx⟩
      obtain ⟨u, hu⟩ := hlab x y hxy
      refine ⟨n + vec u, fun i => ?_, ?_⟩
      · have h1 := abs_le.1 (hn i)
        have h2 := vec_bound u i
        rw [Pi.add_apply, abs_le]; push_cast
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      · rw [ev_add, ev_vec, ← hx, hu]; ring
  have h := card_bound f hf _ _ R hpath r₁ r₂ e₁ e₂ b₁ b₂ i j hij
  rw [Fintype.card_coe] at h
  exact h.trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- The radius that is large enough for `k = m + 1`. -/
def radius (m : ℕ) : ℕ := 2 * m * (600 * m) ^ (m - 1)

lemma ball_too_large (m : ℕ) (hm : 3 ≤ m) :
    (300 * radius m + 1) ^ (m + 1 - 2) < (ball (start (m + 1)) (radius m)).card := by
  refine lt_of_lt_of_le ?_ (le_card_ball (start (m + 1)) ((600 * m) ^ (m - 1)))
  set u := (600 * m) ^ (m - 1) with hu
  have h1 : 300 * radius m + 1 ≤ 600 * m * (u + 1) := by
    have : 300 * radius m = 600 * m * u := by unfold radius; rw [← hu]; ring
    rw [this, Nat.mul_add]; omega
  have h2 : m + 1 - 2 = m - 1 := by omega
  rw [h2]
  calc (300 * radius m + 1) ^ (m - 1) ≤ (600 * m * (u + 1)) ^ (m - 1) := Nat.pow_le_pow_left h1 _
    _ = u * (u + 1) ^ (m - 1) := by rw [mul_pow]
    _ < (u + 1) * (u + 1) ^ (m - 1) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self u) (by positivity)
    _ = (u + 1) ^ m := by rw [← pow_succ']; congr 1; omega

theorem main_theorem : MainTheorem := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hR : 2 ≤ radius m := by
    have h1 : 0 < (600 * m) ^ (m - 1) := Nat.pow_pos (by omega)
    unfold radius
    calc 2 ≤ 2 * m * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  refine ⟨ball (start (m + 1)) (radius m), inferInstance, ballGraph _ _, ball_connected _ _, ?_, ?_⟩
  · -- the sum index
    obtain ⟨-, ⟨f, hf, hfs⟩, -, hle⟩ := indices_are_attained _ (ballGraph (start (m + 1)) (radius m))
    refine le_antisymm ?_ ?_
    · obtain ⟨f', hf', h⟩ := sums_le (start (m + 1)) (start_bound _) (radius m)
      exact ((hle f' hf').1).trans h
    · rw [← hfs]
      refine le_sums (start (m + 1)) (fun i h => ?_) (radius m) (by omega) f hf
      have := congrFun h (three hk)
      rw [Pi.sub_apply, start_three hk, Pi.single_apply] at this
      split_ifs at this <;> omega
  · -- the difference index
    obtain ⟨-, -, ⟨f, hf, hfd⟩, -⟩ := indices_are_attained _ (ballGraph (start (m + 1)) (radius m))
    by_contra hcon
    have h1 := card_ball_le hk (radius m) hR f hf (by omega)
    have h2 := ball_too_large m (by omega)
    omega

/-- The conjecture is false. -/
theorem conjecture_false : ¬ Conjecture := by
  intro h
  obtain ⟨V, _, G, -, h1, h2⟩ := main_theorem 4 le_rfl
  have := h V G
  omega

end SumDiff
