import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Internal model: binary trees drawn downwards from an edge

The final theorems are about graphs (see `Statement.lean`). For the inductions we use an
ordinary inductive type of binary trees whose leaves carry labels, and the usual
bottom-up computation of best costs. `Bridge.lean` proves that the two pictures agree.
-/

namespace Parsimony

/-- Binary trees hanging from a point; every leaf carries a label. -/
inductive RTree (α : Type*) where
  | leaf (a : α) : RTree α
  | node (l r : RTree α) : RTree α

namespace RTree

variable {α : Type*}

/-- The labels of the leaves, from left to right. -/
def leaves : RTree α → List α
  | leaf a => [a]
  | node l r => l.leaves ++ r.leaves

/-- `up t f s`: the least number of changes for the character `f` on the tree `t` together
with an edge above its top vertex, when the upper end of that edge has state `s`. -/
def up : RTree α → (α → Bool) → Bool → ℕ
  | leaf a, f, s => if f a = s then 0 else 1
  | node l r, f, s => min (up l f s + up r f s) (up l f (!s) + up r f (!s) + 1)

/-- The three situations a hanging tree can be in: the rest prefers state `s`
(`some s`), or the rest does not mind (`none`). -/
def cost (t : RTree α) (f : α → Bool) : Option Bool → ℕ
  | some s => up t f s
  | none => min (up t f false) (up t f true)

theorem leaves_ne_nil (t : RTree α) : t.leaves ≠ [] := by
  induction t with
  | leaf a => simp [leaves]
  | node l r ihl ihr => simp [leaves, ihl]

theorem up_congr (t : RTree α) {f g : α → Bool} (h : ∀ a ∈ t.leaves, f a = g a) (s : Bool) :
    up t f s = up t g s := by
  induction t generalizing s with
  | leaf a => simp [up, h a (by simp [leaves])]
  | node l r ihl ihr =>
    have hl := ihl fun a ha => h a (by simp [leaves, ha])
    have hr := ihr fun a ha => h a (by simp [leaves, ha])
    simp only [up, hl, hr]

/-- The two costs of a tree differ by at most one. -/
theorem up_le_succ (t : RTree α) (f : α → Bool) (s : Bool) : up t f s ≤ up t f (!s) + 1 := by
  cases t with
  | leaf a => simp only [up]; split <;> omega
  | node l r => simp only [up, Bool.not_not]; omega

theorem up_false_le (t : RTree α) (f : α → Bool) : up t f false ≤ up t f true + 1 :=
  up_le_succ t f false

theorem up_true_le (t : RTree α) (f : α → Bool) : up t f true ≤ up t f false + 1 :=
  up_le_succ t f true

end RTree

/-- The character `f` with the state of leaf `v` changed. -/
def flip {α : Type*} [DecidableEq α] (v : α) (f : α → Bool) : α → Bool :=
  Function.update f v (!f v)

section flip
variable {α : Type*} [DecidableEq α]

@[simp] theorem flip_same (v : α) (f : α → Bool) : flip v f v = !f v := by simp [flip]

theorem flip_ne {v a : α} (h : a ≠ v) (f : α → Bool) : flip v f a = f a := by simp [flip, h]

@[simp] theorem flip_flip (v : α) (f : α → Bool) : flip v (flip v f) = f := by
  funext a
  by_cases h : a = v
  · subst h; simp
  · simp [flip_ne h]

end flip

end Parsimony
