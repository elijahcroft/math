import Feldman.Statement
import Feldman.Core
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-!
# From the probability model to the recursion

The value of a strategy, defined by a sum over all outcomes, satisfies the recursion of
`Feldman/Core.lean`. So `best` is an upper bound for every strategy, and a strategy which always
plays a best arm (in terms of the weights) reaches it.
-/

namespace Feldman
open Finset

variable {Arm : Type}

/-- The rest of the strategy `σ` after the first result `b`. -/
def after (σ : Strategy Arm) (b : Bool) : Strategy Arm := fun l => σ (b :: l)

@[simp] lemma earlier_zero {n : ℕ} (r : Fin n → Bool) : earlier r 0 = [] := by simp [earlier]

@[simp] lemma earlier_cons {n : ℕ} (b : Bool) (r : Fin n → Bool) (t : ℕ) :
    earlier (Fin.cons b r : Fin (n + 1) → Bool) (t + 1) = b :: earlier r t := by
  simp [earlier, List.ofFn_succ]

lemma wins_cons {n : ℕ} (b : Bool) (r : Fin n → Bool) :
    wins (Fin.cons b r : Fin (n + 1) → Bool) = wins r + if b then 1 else 0 := by
  simp only [wins, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [add_comm]

/-- A sum over `n + 1` results: first the first result, then the others. -/
lemma sum_cons {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ r, f r = ∑ r : Fin n → Bool, f (Fin.cons true r) + ∑ r : Fin n → Bool, f (Fin.cons false r) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp f, Fintype.sum_prod_type,
    Fintype.sum_bool]
  rfl

variable [Fintype Arm] [DecidableEq Arm] (α β : ℝ)

/-- The chance of the results `r` if `h` is the special arm. -/
def path {n : ℕ} (σ : Strategy Arm) (h : Arm) (r : Fin n → Bool) : ℝ :=
  ∏ t : Fin n, pr α β h (σ (earlier r t)) (r t)

/-- The chance of the first `t` of the results `r` if `h` is the special arm. -/
def lik {n : ℕ} (σ : Strategy Arm) (h : Arm) (r : Fin n → Bool) (t : ℕ) : ℝ :=
  ∏ s : Fin n with s.val < t, pr α β h (σ (earlier r s)) (r s)

/-- The value of the strategy `σ` for `n` games, the reward `φ` and the weights `w`. -/
def val (n : ℕ) (φ : ℕ → ℝ) (w : Arm → ℝ) (σ : Strategy Arm) : ℝ :=
  ∑ h, w h * ∑ r : Fin n → Bool, path α β σ h r * φ (wins r)

variable {α β}

omit [Fintype Arm] in
lemma path_cons {n : ℕ} (σ : Strategy Arm) (h : Arm) (b : Bool) (r : Fin n → Bool) :
    path α β σ h (Fin.cons b r : Fin (n + 1) → Bool) =
      pr α β h (σ []) b * path α β (after σ b) h r := by
  simp [path, Fin.prod_univ_succ, after]

omit [Fintype Arm] in
@[simp] lemma lik_zero {n : ℕ} (σ : Strategy Arm) (h : Arm) (r : Fin n → Bool) :
    lik α β σ h r 0 = 1 := by simp [lik]

omit [Fintype Arm] in
lemma lik_cons {n : ℕ} (σ : Strategy Arm) (h : Arm) (b : Bool) (r : Fin n → Bool) (t : ℕ) :
    lik α β σ h (Fin.cons b r : Fin (n + 1) → Bool) (t + 1) =
      pr α β h (σ []) b * lik α β (after σ b) h r t := by
  simp [lik, prod_filter, Fin.prod_univ_succ, after]

lemma val_zero (φ : ℕ → ℝ) (w : Arm → ℝ) (σ : Strategy Arm) :
    val α β 0 φ w σ = φ 0 * ∑ h, w h := by
  simp [val, path, wins, sum_mul, mul_comm (φ 0)]

/-- The recursion: play the first game, change the weights, go on. -/
lemma val_succ (n : ℕ) (φ : ℕ → ℝ) (w : Arm → ℝ) (σ : Strategy Arm) :
    val α β (n + 1) φ w σ =
      val α β n (fun k => φ (k + 1)) (upd α β (σ []) true w) (after σ true) +
        val α β n φ (upd α β (σ []) false w) (after σ false) := by
  simp only [val, sum_cons, path_cons, wins_cons, ← sum_add_distrib, upd]
  refine sum_congr rfl fun h _ => ?_
  simp only [mul_add, mul_sum, ite_true, Bool.false_eq_true, ite_false, add_zero, mul_assoc, sum_add_distrib]

/-- No strategy has a larger value than `best`. -/
lemma val_le_best [Nonempty Arm] (n : ℕ) : ∀ (φ : ℕ → ℝ) (w : Arm → ℝ) (σ : Strategy Arm),
    val α β n φ w σ ≤ best α β n φ w := by
  induction n with
  | zero => intro φ w σ; rw [val_zero]; exact le_rfl
  | succ n ih =>
    intro φ w σ
    rw [val_succ]
    exact (add_le_add (ih _ _ _) (ih _ _ _)).trans (first_le_best n φ (σ []) w)

variable (α β) in
/-- The strategy `σ` always plays a best arm in terms of the current weights. -/
def GreedyW (n : ℕ) (w : Arm → ℝ) (σ : Strategy Arm) : Prop :=
  ∀ (r : Fin n → Bool) (t : Fin n), Top α β (fun h => w h * lik α β σ h r t) (σ (earlier r t))

omit [Fintype Arm] in
lemma greedyW_succ (n : ℕ) (w : Arm → ℝ) (σ : Strategy Arm) :
    GreedyW α β (n + 1) w σ ↔
      Top α β w (σ []) ∧ ∀ b, GreedyW α β n (upd α β (σ []) b w) (after σ b) := by
  constructor
  · intro h
    refine ⟨by simpa using h (fun _ => true) 0, fun b r t => ?_⟩
    have := h (Fin.cons b r) t.succ
    simpa [lik_cons, upd, mul_assoc, after] using this
  · rintro ⟨h0, h1⟩ r t
    obtain ⟨b, r', rfl⟩ : ∃ b r', r = Fin.cons b r' := ⟨r 0, Fin.tail r, (Fin.cons_self_tail r).symm⟩
    refine Fin.cases ?_ (fun t => ?_) t
    · simpa using h0
    · simpa [lik_cons, upd, mul_assoc, after] using h1 b r' t

/-- A strategy which always plays a best arm has the value `best`. -/
lemma val_eq_best [Nonempty Arm] (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1) (n : ℕ) :
    ∀ (φ : ℕ → ℝ), Monotone φ → ∀ (w : Arm → ℝ) (σ : Strategy Arm), GreedyW α β n w σ →
      val α β n φ w σ = best α β n φ w := by
  induction n with
  | zero => intro φ _ w σ _; rw [val_zero]; rfl
  | succ n ih =>
    intro φ hφ w σ h
    obtain ⟨h0, h1⟩ := (greedyW_succ n w σ).1 h
    rw [val_succ, ih _ (fun a b h => hφ (Nat.succ_le_succ h)) _ _ (h1 true), ih _ hφ _ _ (h1 false),
      best_eq_first (increment hα hβ n) hφ h0]
    rfl

/-- The optimality of the greedy rule for every nondecreasing reward. -/
theorem val_le_val (hα : 0 ≤ α ∧ α ≤ 1) (hβ : 0 ≤ β ∧ β ≤ 1) {n : ℕ} {φ : ℕ → ℝ}
    (hφ : Monotone φ) {w : Arm → ℝ} {σ : Strategy Arm} (h : GreedyW α β n w σ) (τ : Strategy Arm) :
    val α β n φ w τ ≤ val α β n φ w σ := by
  have : Nonempty Arm := ⟨σ []⟩
  rw [val_eq_best hα hβ n φ hφ w σ h]
  exact val_le_best n φ w τ

/-! ### A strategy which always plays a best arm -/

omit [DecidableEq Arm] in
variable (α β) in
lemma exists_top [Nonempty Arm] (w : Arm → ℝ) : ∃ M, Top α β w M := by
  obtain ⟨M, _, h⟩ := exists_max_image univ (fun i => (α - β) * w i) univ_nonempty
  exact ⟨M, fun i => h i (mem_univ i)⟩

variable (α β) in
/-- Play a best arm, change the weights, go on in the same way. -/
noncomputable def greedyFrom [Nonempty Arm] : (Arm → ℝ) → Strategy Arm
  | w, [] => (exists_top α β w).choose
  | w, b :: l => greedyFrom (upd α β (exists_top α β w).choose b w) l

lemma greedyW_greedyFrom [Nonempty Arm] (n : ℕ) :
    ∀ w : Arm → ℝ, GreedyW α β n w (greedyFrom α β w) := by
  induction n with
  | zero => intro w r t; exact t.elim0
  | succ n ih =>
    intro w
    refine (greedyW_succ n w _).2 ⟨?_, fun b => ?_⟩
    · rw [greedyFrom]; exact (exists_top α β w).choose_spec
    · have : after (greedyFrom α β w) b =
          greedyFrom α β (upd α β (greedyFrom α β w []) b w) := by
        funext l; simp only [after, greedyFrom]
      rw [this]; exact ih _

/-! ### Summing out the results that are not yet known -/

omit [Fintype Arm] in
lemma pr_add (h i : Arm) : pr α β h i true + pr α β h i false = 1 := by simp [pr]

omit [Fintype Arm] in
/-- If `h` is special, the chance of seeing the first `t` results of `r` is the product `lik`. -/
lemma sum_path (n : ℕ) : ∀ (σ : Strategy Arm) (h : Arm) (r : Fin n → Bool) (t : ℕ),
    ∑ r' : Fin n → Bool, (if earlier r' t = earlier r t then path α β σ h r' else 0) =
      lik α β σ h r t := by
  induction n with
  | zero => intro σ h r t; simp [earlier, path, lik]
  | succ n ih =>
    intro σ h r t
    obtain ⟨b, r, rfl⟩ : ∃ b r', r = Fin.cons b r' := ⟨r 0, Fin.tail r, (Fin.cons_self_tail r).symm⟩
    rw [sum_cons]
    cases t with
    | zero =>
      have e : ∀ c, ∑ r' : Fin n → Bool, path α β (after σ c) h r' = 1 := fun c => by
        simpa using ih (after σ c) h r 0
      simp only [earlier_zero, ite_true, path_cons, ← mul_sum, e, lik_zero, mul_one, pr_add]
    | succ t =>
      simp only [earlier_cons, lik_cons, path_cons, List.cons.injEq]
      cases b <;> simp [← ih, mul_sum]

end Feldman
