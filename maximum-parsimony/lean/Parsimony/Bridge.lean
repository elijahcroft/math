import Parsimony.Statement
import Parsimony.Clusters

/-!
# From graphs to hanging trees

Every `PhyloTree` is drawn from its leaf 0. This file proves that the drawing has the same score,
and that two trees with the same drawing (up to exchanging branches) are isomorphic.
-/

namespace Parsimony

open Finset

/-! ### Rooting a tree at a vertex -/

section rooting

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] in
theorem path_unique (hG : ∀ (v : V) (c : G.Walk v v), ¬ c.IsCycle) {u v : V} (p q : G.Walk u v)
    (hp : p.IsPath) (hq : q.IsPath) : p = q := by
  by_contra h
  obtain ⟨u', v', p', q', -, -, hc⟩ := hp.exists_isCycle_of_ne hq h
  exact hG _ _ hc

/-- In a tree with a chosen vertex `r` every other vertex `b` has a parent `par b`, one step
closer to `r`, and all edges go from a parent to a child. -/
theorem exists_parent (hc : G.Connected) (hG : ∀ (v : V) (c : G.Walk v v), ¬ c.IsCycle) (r : V) :
    ∃ (par : V → V) (d : V → ℕ), d r = 0 ∧ (∀ v, d v < Fintype.card V) ∧
      (∀ a b, G.Adj a b → (d b = d a + 1 ∧ par b = a) ∨ (d a = d b + 1 ∧ par a = b)) ∧
      (∀ b, b ≠ r → G.Adj (par b) b ∧ d b = d (par b) + 1) := by
  have hP : ∀ v, ∃ p : G.Walk v r, p.IsPath := fun v => by
    obtain ⟨w⟩ := hc.preconnected v r
    exact ⟨w.toPath, w.toPath.2⟩
  choose P hP using hP
  have f1 : ∀ a b (h : G.Adj b a), b ∉ (P a).support → P b = SimpleGraph.Walk.cons h (P a) :=
    fun a b h hb => path_unique hG _ _ (hP b) ((SimpleGraph.Walk.cons_isPath_iff h _).2 ⟨hP a, hb⟩)
  have f2 : ∀ a b, b ∈ (P a).support → a ≠ b → (P b).length < (P a).length := by
    intro a b hb hab
    have e : P b = (P a).dropUntil b hb := path_unique hG _ _ (hP b) ((hP a).dropUntil hb)
    have h1 := congrArg SimpleGraph.Walk.length ((P a).take_spec hb)
    rw [SimpleGraph.Walk.length_append, ← e] at h1
    by_contra h2
    exact hab (SimpleGraph.Walk.eq_of_length_eq_zero
      (p := (P a).takeUntil b hb) (by omega))
  let d : V → ℕ := fun v => (P v).length
  have g1 : ∀ a b, G.Adj a b → b ∉ (P a).support → d b = d a + 1 := by
    intro a b h hb
    simp only [d, f1 a b h.symm hb, SimpleGraph.Walk.length_cons]
  have g2 : ∀ a b, G.Adj a b → d b = d a + 1 → b ∉ (P a).support := by
    intro a b h hd hb
    have := f2 a b hb h.ne
    simp only [d] at hd; omega
  have g3 : ∀ a b, G.Adj a b → d b = d a + 1 ∨ d a = d b + 1 := by
    intro a b h
    by_cases h1 : b ∈ (P a).support
    · right
      apply g1 b a h.symm
      intro h2
      have := f2 a b h1 h.ne
      have := f2 b a h2 h.ne.symm
      omega
    · exact Or.inl (g1 a b h h1)
  have g4 : ∀ a a' b, G.Adj a b → G.Adj a' b → d b = d a + 1 → d b = d a' + 1 → a = a' := by
    intro a a' b h h' e e'
    have h1 := f1 a b h.symm (g2 a b h e)
    have h2 := f1 a' b h'.symm (g2 a' b h' e')
    rw [h1] at h2
    exact (SimpleGraph.Walk.cons.inj h2).1
  have g5 : ∀ b, ∃ a, b ≠ r → G.Adj a b ∧ d b = d a + 1 := by
    intro b
    by_cases hb : b = r
    · exact ⟨b, fun h => absurd hb h⟩
    · have : ∀ (x : V) (p : G.Walk b x), p.IsPath → x = r → ∃ a, G.Adj a b ∧ d b = d a + 1 := by
        intro x p hp hx
        cases p with
        | nil => exact absurd hx hb
        | @cons _ a _ h q =>
          subst hx
          have hq := (SimpleGraph.Walk.cons_isPath_iff h q).1 hp
          have : q = P a := path_unique hG _ _ hq.1 (hP a)
          exact ⟨a, h.symm, g1 a b h.symm (this ▸ hq.2)⟩
      obtain ⟨a, ha⟩ := this r (P b) (hP b) rfl
      exact ⟨a, fun _ => ha⟩
  choose par hpar using g5
  have hr : d r = 0 := by
    have : P r = SimpleGraph.Walk.nil := path_unique hG _ _ (hP r) SimpleGraph.Walk.IsPath.nil
    simp only [d, this, SimpleGraph.Walk.length_nil]
  have hpos : ∀ b, d b ≠ 0 → b ≠ r := by rintro b h rfl; exact h hr
  refine ⟨par, d, hr, fun v => (hP v).length_lt, fun a b h => ?_, hpar⟩
  rcases g3 a b h with h1 | h1
  · left
    obtain ⟨h2, h3⟩ := hpar b (hpos b (by omega))
    exact ⟨h1, g4 _ _ b h2 h h3 h1⟩
  · right
    obtain ⟨h2, h3⟩ := hpar a (hpos a (by omega))
    exact ⟨h1, g4 _ _ a h2 h.symm h3 h1⟩

end rooting

/-! ### Hanging trees that remember the vertices of the graph -/

/-- A hanging tree with the vertices of the graph written on it. -/
inductive VT (V ι : Type) where
  | leaf (v : V) (i : ι) : VT V ι
  | node (v : V) (l r : VT V ι) : VT V ι

namespace VT

variable {V V' ι : Type}

/-- the top vertex -/
def top : VT V ι → V
  | leaf v _ => v
  | node v _ _ => v

/-- all vertices -/
def verts : VT V ι → List V
  | leaf v _ => [v]
  | node v l r => v :: (l.verts ++ r.verts)

/-- forget the vertices, keep shape and labels -/
def forget : VT V ι → RTree ι
  | leaf _ i => RTree.leaf i
  | node _ l r => RTree.node l.forget r.forget

/-- the leaf entry `(v, i)` occurs in the tree -/
def Entry (v : V) (i : ι) : VT V ι → Prop
  | leaf v' i' => v' = v ∧ i' = i
  | node _ l r => l.Entry v i ∨ r.Entry v i

theorem top_mem (s : VT V ι) : s.top ∈ s.verts := by cases s <;> simp [top, verts]

theorem mem_verts_node {v : V} {l r : VT V ι} {w : V} :
    w ∈ (node v l r).verts ↔ w = v ∨ w ∈ l.verts ∨ w ∈ r.verts := by simp [verts]

theorem Entry.mem_verts {v : V} {i : ι} {s : VT V ι} (h : s.Entry v i) : v ∈ s.verts := by
  induction s with
  | leaf v' i' => simp [verts, h.1]
  | node v' l r ihl ihr =>
    rcases h with h | h
    · exact mem_verts_node.2 (Or.inr (Or.inl (ihl h)))
    · exact mem_verts_node.2 (Or.inr (Or.inr (ihr h)))

theorem entry_iff {i : ι} {s : VT V ι} : i ∈ s.forget.leaves ↔ ∃ v, s.Entry v i := by
  induction s with
  | leaf v' i' => simp [forget, RTree.leaves, Entry, eq_comm]
  | node v' l r ihl ihr => simp only [forget, RTree.mem_node, ihl, ihr, Entry, exists_or]

/-- number of changes on the edges of a hanging tree, including the edge above the top vertex,
whose upper end has state `σ` -/
def ch (g : V → Bool) : Bool → VT V ι → ℕ
  | σ, leaf v _ => if g v = σ then 0 else 1
  | σ, node v l r => (if g v = σ then 0 else 1) + (ch g (g v) l + ch g (g v) r)

theorem ch_congr {g g' : V → Bool} (s : VT V ι) (h : ∀ w ∈ s.verts, g w = g' w) (σ : Bool) :
    ch g σ s = ch g' σ s := by
  induction s generalizing σ with
  | leaf v i => simp [ch, h v (by simp [verts])]
  | node v l r ihl ihr =>
    simp only [ch, h v (by simp [verts]), ihl fun w hw => h w (by simp [verts, hw]),
      ihr fun w hw => h w (by simp [verts, hw])]

/-- No assignment of states does better than `up`. -/
theorem up_le_ch (g : V → Bool) (f : ι → Bool) (s : VT V ι) (h : ∀ v i, s.Entry v i → g v = f i)
    (σ : Bool) : RTree.up s.forget f σ ≤ ch g σ s := by
  induction s generalizing σ with
  | leaf v i => simp [forget, RTree.up, ch, h v i ⟨rfl, rfl⟩]
  | node v l r ihl ihr =>
    have h1 := ihl (fun v i hv => h v i (Or.inl hv)) (g v)
    have h2 := ihr (fun v i hv => h v i (Or.inr hv)) (g v)
    simp only [forget, RTree.up, ch]
    by_cases e : g v = σ
    · rw [e] at h1 h2 ⊢; simp only [ite_true]; omega
    · have e' : g v = !σ := by cases h3 : g v <;> cases σ <;> simp_all
      rw [e'] at h1 h2 ⊢
      rw [ite_eq_right (by cases σ <;> simp)]; omega

variable [DecidableEq V]

/-- Some assignment of states does as well as `up`. -/
theorem exists_ch (f : ι → Bool) (s : VT V ι) (hs : s.verts.Nodup) (σ : Bool) :
    ∃ g : V → Bool, (∀ v i, s.Entry v i → g v = f i) ∧ ch g σ s = RTree.up s.forget f σ := by
  induction s generalizing σ with
  | leaf v i =>
    refine ⟨fun _ => f i, ?_, ?_⟩
    · rintro v' i' ⟨-, rfl⟩; rfl
    · simp [ch, forget, RTree.up]
  | node v l r ihl ihr =>
    have hs' := List.nodup_cons.1 hs
    have hl := List.Nodup.of_append_left hs'.2
    have hr := List.Nodup.of_append_right hs'.2
    have hd := List.disjoint_of_nodup_append hs'.2
    -- `τ` is the state of the top vertex
    have main : ∀ τ : Bool, ∃ g : V → Bool, g v = τ ∧ (∀ v' i, (node v l r).Entry v' i → g v' = f i) ∧
        ch g τ l + ch g τ r = RTree.up l.forget f τ + RTree.up r.forget f τ := by
      intro τ
      obtain ⟨gl, hgl, el⟩ := ihl hl τ
      obtain ⟨gr, hgr, er⟩ := ihr hr τ
      let g : V → Bool := fun w => if w = v then τ else if w ∈ l.verts then gl w else gr w
      have a1 : ∀ w ∈ l.verts, g w = gl w := by
        intro w hw
        have : w ≠ v := by rintro rfl; exact hs'.1 (List.mem_append_left _ hw)
        simp [g, this, hw]
      have a2 : ∀ w ∈ r.verts, g w = gr w := by
        intro w hw
        have : w ≠ v := by rintro rfl; exact hs'.1 (List.mem_append_right _ hw)
        have h2 : w ∉ l.verts := fun h => hd h hw
        simp [g, this, h2]
      refine ⟨g, by simp [g], ?_, ?_⟩
      · intro v' i h
        rcases h with h | h
        · rw [a1 _ h.mem_verts]; exact hgl _ _ h
        · rw [a2 _ h.mem_verts]; exact hgr _ _ h
      · rw [ch_congr l a1, ch_congr r a2, el, er]
    by_cases hc : RTree.up l.forget f σ + RTree.up r.forget f σ ≤
        RTree.up l.forget f (!σ) + RTree.up r.forget f (!σ) + 1
    · obtain ⟨g, g1, g2, g3⟩ := main σ
      refine ⟨g, g2, ?_⟩
      simp only [ch, g1, forget, RTree.up, ite_true]
      omega
    · obtain ⟨g, g1, g2, g3⟩ := main (!σ)
      refine ⟨g, g2, ?_⟩
      simp only [ch, g1, forget, RTree.up]
      rw [ite_eq_right (by cases σ <;> simp)]
      omega

/-- `φ` sends the vertices of `s` to the vertices of `s'` in the same places. -/
def Match (φ : V → V') : VT V ι → VT V' ι → Prop
  | leaf v _, leaf v' _ => φ v = v'
  | node v l r, node v' l' r' => φ v = v' ∧ Match φ l l' ∧ Match φ r r'
  | _, _ => False

omit [DecidableEq V] in
theorem Match.congr {φ ψ : V → V'} {s : VT V ι} {s' : VT V' ι} (h : Match φ s s')
    (hs : ∀ w ∈ s.verts, ψ w = φ w) : Match ψ s s' := by
  induction s generalizing s' with
  | leaf v i =>
    cases s' with
    | leaf v' i' => exact (hs v (by simp [verts])).trans h
    | node v' l' r' => exact h
  | node v l r ihl ihr =>
    cases s' with
    | leaf v' i' => exact h
    | node v' l' r' =>
      exact ⟨(hs v (by simp [verts])).trans h.1, ihl h.2.1 fun w hw => hs w (by simp [verts, hw]),
        ihr h.2.2 fun w hw => hs w (by simp [verts, hw])⟩

theorem exists_match (s : VT V ι) (s' : VT V' ι) (hs : s.verts.Nodup)
    (h : s.forget = s'.forget) : ∃ φ : V → V', Match φ s s' := by
  induction s generalizing s' with
  | leaf v i =>
    cases s' with
    | leaf v' i' => exact ⟨fun _ => v', rfl⟩
    | node v' l' r' => simp [forget] at h
  | node v l r ihl ihr =>
    cases s' with
    | leaf v' i' => simp [forget] at h
    | node v' l' r' =>
      have hs' := List.nodup_cons.1 hs
      have hd := List.disjoint_of_nodup_append hs'.2
      simp only [forget, RTree.node.injEq] at h
      obtain ⟨φl, hl⟩ := ihl l' (List.Nodup.of_append_left hs'.2) h.1
      obtain ⟨φr, hr⟩ := ihr r' (List.Nodup.of_append_right hs'.2) h.2
      refine ⟨fun w => if w = v then v' else if w ∈ l.verts then φl w else φr w, by simp, ?_, ?_⟩
      · refine hl.congr fun w hw => ?_
        have : w ≠ v := by rintro rfl; exact hs'.1 (List.mem_append_left _ hw)
        simp [this, hw]
      · refine hr.congr fun w hw => ?_
        have : w ≠ v := by rintro rfl; exact hs'.1 (List.mem_append_right _ hw)
        have h2 : w ∉ l.verts := fun h => hd h hw
        simp [this, h2]

omit [DecidableEq V] in
theorem Match.top {φ : V → V'} {s : VT V ι} {s' : VT V' ι} (h : Match φ s s') :
    φ s.top = s'.top := by
  cases s <;> cases s' <;> first | exact h | exact h.1 | exact h.elim

omit [DecidableEq V] in
theorem Match.inv {φ : V → V'} {ψ : V' → V} {s : VT V ι} {s' : VT V' ι} (h : Match φ s s')
    (h' : Match ψ s' s) : ∀ w ∈ s.verts, ψ (φ w) = w := by
  induction s generalizing s' with
  | leaf v i =>
    cases s' with
    | leaf v' i' =>
      intro w hw
      have hw' : w = v := by simpa [verts] using hw
      rw [hw', show φ v = v' from h]; exact h'
    | node v' l' r' => exact h.elim
  | node v l r ihl ihr =>
    cases s' with
    | leaf v' i' => exact h.elim
    | node v' l' r' =>
      intro w hw
      rcases mem_verts_node.1 hw with hw | hw | hw
      · rw [hw, h.1]; exact h'.1
      · exact ihl h.2.1 h'.2.1 w hw
      · exact ihr h.2.2 h'.2.2 w hw

omit [DecidableEq V] in
theorem Match.entry {φ : V → V'} {s : VT V ι} {s' : VT V' ι} (h : Match φ s s')
    (hf : s.forget = s'.forget) : ∀ v i, s.Entry v i → s'.Entry (φ v) i := by
  induction s generalizing s' with
  | leaf v i =>
    cases s' with
    | leaf v' i' =>
      rintro w j ⟨rfl, rfl⟩
      simp only [forget, RTree.leaf.injEq] at hf
      exact ⟨h.symm, hf.symm⟩
    | node v' l' r' => exact h.elim
  | node v l r ihl ihr =>
    cases s' with
    | leaf v' i' => exact h.elim
    | node v' l' r' =>
      simp only [forget, RTree.node.injEq] at hf
      intro w j hw
      rcases hw with hw | hw
      · exact Or.inl (ihl h.2.1 hf.1 w j hw)
      · exact Or.inr (ihr h.2.2 hf.2 w j hw)

end VT

/-! ### The drawing of a tree from its leaf 0 -/

namespace PhyloTree

open VT

variable {n : ℕ}

/-- `s` is what hangs from the vertex `p` in one direction. -/
def Rep (T : PhyloTree n) : T.V → VT T.V (Fin n) → Prop
  | p, .leaf v i => v = T.leaf i ∧ ∀ w, T.G.Adj v w ↔ w = p
  | p, .node v l r => (∀ w, T.G.Adj v w ↔ w = p ∨ w = l.top ∨ w = r.top) ∧
      p ≠ l.top ∧ p ≠ r.top ∧ l.top ≠ r.top ∧ Rep T v l ∧ Rep T v r

theorem Rep.adj {T : PhyloTree n} {p : T.V} {s : VT T.V (Fin n)} (h : T.Rep p s) :
    T.G.Adj s.top p := by
  cases s with
  | leaf v i => exact (h.2 p).2 rfl
  | node v l r => exact (h.1 p).2 (Or.inl rfl)

/-- The vertices below the top are closed under going to neighbours. -/
theorem Rep.closed {T : PhyloTree n} {p : T.V} {s : VT T.V (Fin n)} (h : T.Rep p s) :
    ∀ w ∈ s.verts, ∀ x, T.G.Adj w x → x = p ∨ x ∈ s.verts := by
  induction s generalizing p with
  | leaf v i =>
    intro w hw x hx
    have hw' : w = v := by simpa [verts] using hw
    rw [hw'] at hx
    exact Or.inl ((h.2 x).1 hx)
  | node v l r ihl ihr =>
    obtain ⟨h1, -, -, -, h5, h6⟩ := h
    intro w hw x hx
    rcases mem_verts_node.1 hw with hw | hw | hw
    · rw [hw] at hx
      rcases (h1 x).1 hx with hx | hx | hx
      · exact Or.inl hx
      · exact Or.inr (mem_verts_node.2 (Or.inr (Or.inl (hx ▸ l.top_mem))))
      · exact Or.inr (mem_verts_node.2 (Or.inr (Or.inr (hx ▸ r.top_mem))))
    · rcases ihl h5 w hw x hx with hx | hx
      · exact Or.inr (mem_verts_node.2 (Or.inl hx))
      · exact Or.inr (mem_verts_node.2 (Or.inr (Or.inl hx)))
    · rcases ihr h6 w hw x hx with hx | hx
      · exact Or.inr (mem_verts_node.2 (Or.inl hx))
      · exact Or.inr (mem_verts_node.2 (Or.inr (Or.inr hx)))

/-- A labelled vertex has only one neighbour. -/
theorem leaf_nbr (T : PhyloTree n) (i : Fin n) {a b : T.V} (ha : T.G.Adj (T.leaf i) a)
    (hb : T.G.Adj (T.leaf i) b) : a = b := by
  obtain ⟨c, -, hc⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).1 (T.degree_leaf i)
  rw [hc a ha, hc b hb]

theorem Rep.entry {T : PhyloTree n} {p : T.V} {s : VT T.V (Fin n)} (h : T.Rep p s) {i : Fin n}
    (hi : T.leaf i ∈ s.verts) : s.Entry (T.leaf i) i := by
  induction s generalizing p with
  | leaf v j =>
    have hv : T.leaf i = v := by simpa [verts] using hi
    exact ⟨hv.symm, T.leaf_injective (h.1.symm.trans hv.symm)⟩
  | node v l r ihl ihr =>
    obtain ⟨h1, h2, -, -, h5, h6⟩ := h
    rcases mem_verts_node.1 hi with hw | hw | hw
    · exfalso
      subst hw
      exact h2 (T.leaf_nbr i ((h1 p).2 (Or.inl rfl)) ((h1 l.top).2 (Or.inr (Or.inl rfl))))
    · exact Or.inl (ihl h5 hw)
    · exact Or.inr (ihr h6 hw)

theorem Rep.entry_eq {T : PhyloTree n} {p : T.V} {s : VT T.V (Fin n)} (h : T.Rep p s) {v : T.V}
    {i : Fin n} (hi : s.Entry v i) : v = T.leaf i := by
  induction s generalizing p with
  | leaf v' j => obtain ⟨rfl, rfl⟩ := hi; exact h.1
  | node v' l r ihl ihr =>
    obtain ⟨-, -, -, -, h5, h6⟩ := h
    rcases hi with hi | hi
    · exact ihl h5 hi
    · exact ihr h6 hi

/-- The branches of a drawing may be exchanged. -/
theorem Rep.rearrange {T : PhyloTree n} {p : T.V} {s : VT T.V (Fin n)} (h : T.Rep p s)
    {t : RTree (Fin n)} (ht : RTree.Same s.forget t) :
    ∃ s2 : VT T.V (Fin n), s2.forget = t ∧ T.Rep p s2 ∧ s2.top = s.top := by
  induction s generalizing p t with
  | leaf v i =>
    simp only [forget] at ht
    cases ht
    exact ⟨.leaf v i, rfl, h, rfl⟩
  | node v l r ihl ihr =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    simp only [forget] at ht
    cases ht with
    | node a b =>
      obtain ⟨l2, e1, r1, t1⟩ := ihl h5 a
      obtain ⟨r2, e2, r2', t2⟩ := ihr h6 b
      refine ⟨.node v l2 r2, by simp only [forget, e1, e2], ⟨?_, ?_, ?_, ?_, r1, r2'⟩, rfl⟩
      · rw [t1, t2]; exact h1
      · rw [t1]; exact h2
      · rw [t2]; exact h3
      · rw [t1, t2]; exact h4
    | swap a b =>
      obtain ⟨l2, e1, r1, t1⟩ := ihl h5 a
      obtain ⟨r2, e2, r2', t2⟩ := ihr h6 b
      refine ⟨.node v r2 l2, by simp only [forget, e1, e2], ⟨?_, ?_, ?_, ?_, r2', r1⟩, rfl⟩
      · intro w; rw [t1, t2, h1 w, or_comm (a := w = l.top)]
      · rw [t2]; exact h3
      · rw [t1]; exact h2
      · rw [t1, t2]; exact h4.symm

/-- A matching of two drawings respects the edges. -/
theorem Rep.hom {T T' : PhyloTree n} {p : T.V} {p' : T'.V} {s : VT T.V (Fin n)}
    {s' : VT T'.V (Fin n)} (h : T.Rep p s) (h' : T'.Rep p' s') {φ : T.V → T'.V}
    (hm : Match φ s s') (hp : φ p = p') :
    ∀ w ∈ s.verts, ∀ x, T.G.Adj w x → T'.G.Adj (φ w) (φ x) := by
  induction s generalizing p p' s' with
  | leaf v i =>
    cases s' with
    | leaf v' i' =>
      intro w hw x hx
      have hw' : w = v := by simpa [verts] using hw
      rw [hw'] at hx ⊢
      rw [(h.2 x).1 hx, hp, show φ v = v' from hm]
      exact (h'.2 p').2 rfl
    | node v' l' r' => exact hm.elim
  | node v l r ihl ihr =>
    cases s' with
    | leaf v' i' => exact hm.elim
    | node v' l' r' =>
      obtain ⟨h1, -, -, -, h5, h6⟩ := h
      obtain ⟨h1', -, -, -, h5', h6'⟩ := h'
      obtain ⟨m1, m2, m3⟩ := hm
      intro w hw x hx
      rcases mem_verts_node.1 hw with hw | hw | hw
      · rw [hw] at hx ⊢
        rw [m1]
        apply (h1' _).2
        rcases (h1 x).1 hx with hx | hx | hx
        · left; rw [hx, hp]
        · right; left; rw [hx, m2.top]
        · right; right; rw [hx, m3.top]
      · exact ihl h5 h5' m2 m1 w hw x hx
      · exact ihr h6 h6' m3 m1 w hw x hx

/-- What `exists_parent` provides, as a bundle. -/
structure Rooted (T : PhyloTree n) (r : T.V) (par : T.V → T.V) (d : T.V → ℕ) : Prop where
  root : d r = 0
  lt : ∀ v, d v < Fintype.card T.V
  adj : ∀ a b, T.G.Adj a b → (d b = d a + 1 ∧ par b = a) ∨ (d a = d b + 1 ∧ par a = b)
  par_adj : ∀ b, b ≠ r → T.G.Adj (par b) b ∧ d b = d (par b) + 1

section
variable {T : PhyloTree n} {r : T.V} {par : T.V → T.V} {d : T.V → ℕ}

theorem Rooted.child (H : T.Rooted r par d) {v a : T.V} (h : T.G.Adj v a) (ha : par v ≠ a) :
    par a = v ∧ d a = d v + 1 := by
  rcases H.adj v a h with h | h
  · exact ⟨h.2, h.1⟩
  · exact absurd h.2 ha

theorem Rooted.exists_rep (H : T.Rooted r par d) (m : ℕ) : ∀ v, v ≠ r →
    Fintype.card T.V ≤ d v + m → ∃ s : VT T.V (Fin n), s.top = v ∧ T.Rep (par v) s := by
  induction m with
  | zero => intro v _ h; have := H.lt v; omega
  | succ m ih =>
    intro v hv hm
    have hpv := (H.par_adj v hv).1.symm
    by_cases hl : ∃ i, v = T.leaf i
    · obtain ⟨i, rfl⟩ := hl
      refine ⟨.leaf (T.leaf i) i, rfl, rfl, fun w => ⟨fun hw => T.leaf_nbr i hw hpv, ?_⟩⟩
      rintro rfl; exact hpv
    · push Not at hl
      have h3 := T.degree_inner v hl
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at h3
      have hmem : par v ∈ T.G.neighborFinset v := (T.G.mem_neighborFinset v _).2 hpv
      have h2 : ((T.G.neighborFinset v).erase (par v)).card = 2 := by
        rw [Finset.card_erase_of_mem hmem, h3]
      obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h2
      have hiff : ∀ w, T.G.Adj v w ↔ w = par v ∨ w = a ∨ w = b := by
        intro w
        have h4 : w ∈ (T.G.neighborFinset v).erase (par v) ↔ w = a ∨ w = b := by rw [he]; simp
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at h4
        constructor
        · intro hw
          by_cases e : w = par v
          · exact Or.inl e
          · exact Or.inr (h4.1 ⟨e, hw⟩)
        · rintro (rfl | hw)
          · exact hpv
          · exact (h4.2 hw).2
      have ha : a ∈ (T.G.neighborFinset v).erase (par v) := by rw [he]; simp
      have hb : b ∈ (T.G.neighborFinset v).erase (par v) := by rw [he]; simp
      have ha' := (Finset.mem_erase.1 ha).1.symm
      have hb' := (Finset.mem_erase.1 hb).1.symm
      obtain ⟨pa, da⟩ := H.child ((hiff a).2 (Or.inr (Or.inl rfl))) ha'
      obtain ⟨pb, db⟩ := H.child ((hiff b).2 (Or.inr (Or.inr rfl))) hb'
      have hr := H.root
      obtain ⟨l, tl, rl⟩ := ih a (by rintro rfl; omega) (by omega)
      obtain ⟨q, tq, rq⟩ := ih b (by rintro rfl; omega) (by omega)
      rw [pa] at rl
      rw [pb] at rq
      exact ⟨.node v l q, rfl, by rw [tl, tq]; exact hiff, by rw [tl]; exact ha',
        by rw [tq]; exact hb', by rw [tl, tq]; exact hab, rl, rq⟩

theorem Rep.children (H : T.Rooted r par d) {p v : T.V} {a b : VT T.V (Fin n)}
    (h : T.Rep p (.node v a b)) (hp : par v = p) :
    (par a.top = v ∧ d a.top = d v + 1) ∧ (par b.top = v ∧ d b.top = d v + 1) := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := h
  exact ⟨H.child ((h1 _).2 (Or.inr (Or.inl rfl))) (hp ▸ h2),
    H.child ((h1 _).2 (Or.inr (Or.inr rfl))) (hp ▸ h3)⟩

/-- Going up from any vertex of a hanging tree one arrives at its top. -/
theorem Rep.anc (H : T.Rooted r par d) {p : T.V} {s : VT T.V (Fin n)} (h : T.Rep p s)
    (hp : par s.top = p) :
    ∀ w ∈ s.verts, d s.top ≤ d w ∧ par^[d w - d s.top] w = s.top := by
  induction s generalizing p with
  | leaf v i =>
    intro w hw
    have hw' : w = v := by simpa [verts] using hw
    subst hw'; simp [VT.top]
  | node v a b iha ihb =>
    obtain ⟨⟨pa, da⟩, ⟨pb, db⟩⟩ := h.children H hp
    obtain ⟨-, -, -, -, h5, h6⟩ := h
    intro w hw
    change d v ≤ d w ∧ par^[d w - d v] w = v
    rcases mem_verts_node.1 hw with hw | hw | hw
    · subst hw; simp
    · obtain ⟨e1, e2⟩ := iha h5 pa w hw
      refine ⟨by omega, ?_⟩
      rw [show d w - d v = (d w - d a.top) + 1 by omega, Function.iterate_succ_apply', e2, pa]
    · obtain ⟨e1, e2⟩ := ihb h6 pb w hw
      refine ⟨by omega, ?_⟩
      rw [show d w - d v = (d w - d b.top) + 1 by omega, Function.iterate_succ_apply', e2, pb]

/-- No vertex is drawn twice. -/
theorem Rep.nodup (H : T.Rooted r par d) {p : T.V} {s : VT T.V (Fin n)} (h : T.Rep p s)
    (hp : par s.top = p) : s.verts.Nodup := by
  induction s generalizing p with
  | leaf v i => simp [verts]
  | node v a b iha ihb =>
    obtain ⟨⟨pa, da⟩, ⟨pb, db⟩⟩ := h.children H hp
    obtain ⟨-, -, -, h4, h5, h6⟩ := h
    have ha := h5.anc H pa
    have hb := h6.anc H pb
    refine List.nodup_cons.2 ⟨fun hv => ?_, List.nodup_append.2
      ⟨iha h5 pa, ihb h6 pb, fun x hx y hy hxy => ?_⟩⟩
    · rcases List.mem_append.1 hv with hv | hv
      · have := (ha v hv).1; omega
      · have := (hb v hv).1; omega
    · subst hxy
      have e1 := (ha x hx).2
      have e2 := (hb x hy).2
      rw [da] at e1
      rw [db, e1] at e2
      exact h4 e2

/-- The changes along a drawing, counted at the lower end of every edge. -/
theorem Rep.ch_eq_sum (H : T.Rooted r par d) (g : T.V → Bool) {p : T.V} {s : VT T.V (Fin n)}
    (h : T.Rep p s) (hp : par s.top = p) :
    ch g (g p) s = (s.verts.map fun w => if g w = g (par w) then 0 else 1).sum := by
  induction s generalizing p with
  | leaf v i =>
    have : par v = p := hp
    simp [ch, verts, this]
  | node v a b iha ihb =>
    obtain ⟨⟨pa, -⟩, ⟨pb, -⟩⟩ := h.children H hp
    obtain ⟨-, -, -, -, h5, h6⟩ := h
    have : par v = p := hp
    simp only [ch, verts, List.map_cons, List.sum_cons, List.map_append, List.sum_append, this,
      iha h5 pa, ihb h6 pb]

/-- Every edge has exactly one lower end. -/
theorem Rooted.changes_eq (H : T.Rooted r par d) (g : T.V → Bool) :
    T.changes g = (univ.filter fun w => w ≠ r ∧ g w ≠ g (par w)).card := by
  symm
  unfold changes
  refine Finset.card_bij (fun w _ => s(par w, w)) ?_ ?_ ?_
  · intro w hw
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hw
    refine Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 (H.par_adj w h1).1, ?_⟩
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
    exact fun e => h2 e.symm
  · intro w hw w' hw' e
    obtain ⟨-, h1, -⟩ := Finset.mem_filter.1 hw
    obtain ⟨-, h1', -⟩ := Finset.mem_filter.1 hw'
    rcases Sym2.eq_iff.1 e with e | e
    · exact e.2
    · exfalso
      have a1 := (H.par_adj w h1).2
      have a2 := (H.par_adj w' h1').2
      rw [e.1] at a1
      rw [← e.2] at a2
      omega
  · intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h1
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at h2
      have hr := H.root
      rcases H.adj a b h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · refine ⟨b, Finset.mem_filter.2 ⟨mem_univ _, by rintro rfl; omega, ?_⟩, by rw [h4]⟩
        rw [h4]; exact fun e => h2 e.symm
      · refine ⟨a, Finset.mem_filter.2 ⟨mem_univ _, by rintro rfl; omega, ?_⟩, ?_⟩
        · rw [h4]; exact h2
        · rw [h4]; exact Sym2.eq_swap

end

/-- A drawing of a tree from its leaf 0, with the facts needed about it. -/
structure Drawing (T : PhyloTree n) [NeZero n] where
  /-- the hanging tree -/
  s : VT T.V (Fin n)
  rep : T.Rep (T.leaf 0) s
  root_adj : ∀ w, T.G.Adj (T.leaf 0) w ↔ w = s.top
  nodup : s.verts.Nodup
  root_notMem : T.leaf 0 ∉ s.verts
  cover : ∀ w, w = T.leaf 0 ∨ w ∈ s.verts
  changes_eq : ∀ g, T.changes g = ch g (g (T.leaf 0)) s

/-- Everything that hangs from leaf 0 in the right way is a drawing of the tree. -/
theorem drawing_of_rep (T : PhyloTree n) [NeZero n] (s : VT T.V (Fin n))
    (hs : T.Rep (T.leaf 0) s) : ∃ D : T.Drawing, D.s = s := by
  obtain ⟨par, d, h1, h2, h3, h4⟩ := exists_parent T.connected T.acyclic (T.leaf 0)
  have H : T.Rooted (T.leaf 0) par d := ⟨h1, h2, h3, h4⟩
  have hu : T.G.Adj (T.leaf 0) s.top := hs.adj.symm
  have hu' : ∀ w, T.G.Adj (T.leaf 0) w → w = s.top := fun w hw => T.leaf_nbr 0 hw hu
  have hpu : par s.top = T.leaf 0 ∧ d s.top = 1 := by
    rcases H.adj _ _ hu with h | h
    · exact ⟨h.2, by omega⟩
    · omega
  have hps := hpu.1
  have hnd := hs.nodup H hps
  have hnot : T.leaf 0 ∉ s.verts := by
    intro h
    have := (hs.anc H hps _ h).1
    omega
  have hcov : ∀ w, w = T.leaf 0 ∨ w ∈ s.verts := by
    have key : ∀ (a b : T.V) (_ : T.G.Walk a b), (a = T.leaf 0 ∨ a ∈ s.verts) →
        (b = T.leaf 0 ∨ b ∈ s.verts) := by
      intro a b p
      induction p with
      | nil => exact id
      | cons h q ih =>
        intro ha
        apply ih
        rcases ha with ha | ha
        · right
          rw [ha] at h
          rw [hu' _ h]; exact s.top_mem
        · exact hs.closed _ ha _ h
    intro w
    obtain ⟨p⟩ := T.connected.preconnected (T.leaf 0) w
    exact key _ _ p (Or.inl rfl)
  refine ⟨⟨s, hs, fun w => ⟨hu' w, ?_⟩, hnd, hnot, hcov, fun g => ?_⟩, rfl⟩
  · rintro rfl; exact hu
  · rw [H.changes_eq, hs.ch_eq_sum H g hps, ← List.sum_toFinset _ hnd]
    have e : s.verts.toFinset = univ.filter fun w => w ≠ T.leaf 0 := by
      ext w
      simp only [List.mem_toFinset, mem_filter, mem_univ, true_and]
      constructor
      · rintro h rfl; exact hnot h
      · intro h; exact (hcov w).resolve_left h
    rw [e, ← Finset.filter_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp_all

theorem exists_drawing (T : PhyloTree n) [NeZero n] : Nonempty T.Drawing := by
  obtain ⟨par, d, h1, h2, h3, h4⟩ := exists_parent T.connected T.acyclic (T.leaf 0)
  have H : T.Rooted (T.leaf 0) par d := ⟨h1, h2, h3, h4⟩
  obtain ⟨u, hu, -⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).1 (T.degree_leaf 0)
  have hu : T.G.Adj (T.leaf 0) u := hu
  have hpu : par u = T.leaf 0 := by
    rcases H.adj _ _ hu with h | h
    · exact h.2
    · omega
  obtain ⟨s, -, hs⟩ := H.exists_rep (Fintype.card T.V) u hu.ne.symm (by omega)
  rw [hpu] at hs
  obtain ⟨D, -⟩ := T.drawing_of_rep s hs
  exact ⟨D⟩

namespace Drawing

variable [NeZero n] {T T' : PhyloTree n}

omit [NeZero n] in
theorem leaves_nodup {T : PhyloTree n} {p : T.V} {s : VT T.V (Fin n)} (h : T.Rep p s)
    (hs : s.verts.Nodup) : s.forget.leaves.Nodup := by
  induction s generalizing p with
  | leaf v i => simp [forget, RTree.leaves]
  | node v a b iha ihb =>
    have hs' := (List.nodup_cons.1 hs).2
    have hd := List.disjoint_of_nodup_append hs'
    obtain ⟨-, -, -, -, h5, h6⟩ := h
    refine List.nodup_append.2 ⟨iha h5 (List.Nodup.of_append_left hs'),
      ihb h6 (List.Nodup.of_append_right hs'), fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨w, hw⟩ := entry_iff.1 hx
    obtain ⟨w', hw'⟩ := entry_iff.1 hy
    have e : w = w' := (h5.entry_eq hw).trans (h6.entry_eq hw').symm
    exact hd hw.mem_verts (e ▸ hw'.mem_verts)

theorem full (D : T.Drawing) : RTree.Full (0 : Fin n) D.s.forget := by
  refine ⟨List.nodup_cons.2 ⟨fun h => ?_, leaves_nodup D.rep D.nodup⟩, fun i => ?_⟩
  · obtain ⟨w, hw⟩ := entry_iff.1 h
    have := D.rep.entry_eq hw
    exact D.root_notMem (this ▸ hw.mem_verts)
  · by_cases hi : i = 0
    · rw [hi]; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (entry_iff.2 ⟨T.leaf i, D.rep.entry ?_⟩)
      exact (D.cover _).resolve_left fun h => hi (T.leaf_injective h)

/-- **The two pictures have the same score**: the bottom-up computation on the drawing gives the
minimum number of changes on the graph. -/
theorem score_eq (D : T.Drawing) (f : Fin n → Bool) :
    T.score f = RTree.score 0 D.s.forget f := by
  unfold PhyloTree.score RTree.score
  apply le_antisymm
  · apply Nat.sInf_le
    obtain ⟨g, hg, e⟩ := exists_ch f D.s D.nodup (f 0)
    let g' : T.V → Bool := fun w => if w = T.leaf 0 then f 0 else g w
    have hg' : ∀ w ∈ D.s.verts, g' w = g w := by
      intro w hw
      have : w ≠ T.leaf 0 := by rintro rfl; exact D.root_notMem hw
      simp [g', this]
    refine ⟨g', fun i => ?_, ?_⟩
    · by_cases hi : i = 0
      · simp [g', hi]
      · have h1 := (D.cover (T.leaf i)).resolve_left fun h => hi (T.leaf_injective h)
        rw [hg' _ h1]
        exact hg _ _ (D.rep.entry h1)
    · rw [D.changes_eq, ch_congr D.s hg', show g' (T.leaf 0) = f 0 by simp [g'], e]
  · have hne : {c | ∃ g : T.V → Bool, (∀ i, g (T.leaf i) = f i) ∧ T.changes g = c}.Nonempty := by
      obtain ⟨g, hg, -⟩ := exists_ch f D.s D.nodup (f 0)
      refine ⟨_, fun w => if w = T.leaf 0 then f 0 else g w, fun i => ?_, rfl⟩
      by_cases hi : i = 0
      · simp [hi]
      · have h0 : T.leaf i ≠ T.leaf 0 := fun h => hi (T.leaf_injective h)
        simp only [h0, ite_false]
        exact hg _ _ (D.rep.entry ((D.cover (T.leaf i)).resolve_left h0))
    obtain ⟨g, hg, e⟩ := Nat.sInf_mem hne
    rw [← e, D.changes_eq, hg 0]
    refine up_le_ch g f D.s (fun v i hv => ?_) _
    rw [D.rep.entry_eq hv, hg i]

/-- A matching of two drawings gives a map that respects edges and labels. -/
theorem exists_hom (D : T.Drawing) (D' : T'.Drawing) (h : D.s.forget = D'.s.forget) :
    ∃ φ : T.V → T'.V, Match φ D.s D'.s ∧ φ (T.leaf 0) = T'.leaf 0 ∧
      (∀ a b, T.G.Adj a b → T'.G.Adj (φ a) (φ b)) ∧ ∀ i, φ (T.leaf i) = T'.leaf i := by
  obtain ⟨φ0, h0⟩ := exists_match D.s D'.s D.nodup h
  let φ : T.V → T'.V := fun w => if w = T.leaf 0 then T'.leaf 0 else φ0 w
  have hm : Match φ D.s D'.s := h0.congr fun w hw => by
    have : w ≠ T.leaf 0 := by rintro rfl; exact D.root_notMem hw
    simp [φ, this]
  have hr : φ (T.leaf 0) = T'.leaf 0 := by simp [φ]
  refine ⟨φ, hm, hr, fun a b hab => ?_, fun i => ?_⟩
  · rcases D.cover a with ha | ha
    · rw [ha] at hab ⊢
      rw [(D.root_adj b).1 hab, hr, hm.top]
      exact (D'.root_adj _).2 rfl
    · exact D.rep.hom D'.rep hm hr a ha b hab
  · by_cases hi : i = 0
    · rw [hi, hr]
    · have h1 := (D.cover (T.leaf i)).resolve_left fun h => hi (T.leaf_injective h)
      exact D'.rep.entry_eq (hm.entry h _ _ (D.rep.entry h1))

/-- Trees with the same drawing, up to exchanging branches, are the same. -/
theorem iso_of_same (D : T.Drawing) (D' : T'.Drawing)
    (h : RTree.Same D.s.forget D'.s.forget) : T.Iso T' := by
  obtain ⟨s2, e2, r2, -⟩ := D.rep.rearrange h
  obtain ⟨D2, rfl⟩ := T.drawing_of_rep s2 r2
  obtain ⟨φ, m1, z1, a1, l1⟩ := D2.exists_hom D' e2
  obtain ⟨ψ, m2, z2, a2, -⟩ := D'.exists_hom D2 e2.symm
  have i1 : ∀ w, ψ (φ w) = w := by
    intro w
    rcases D2.cover w with hw | hw
    · rw [hw, z1, z2]
    · exact m1.inv m2 w hw
  have i2 : ∀ w, φ (ψ w) = w := by
    intro w
    rcases D'.cover w with hw | hw
    · rw [hw, z2, z1]
    · exact m2.inv m1 w hw
  refine ⟨⟨⟨φ, ψ, i1, i2⟩, fun {a b} => ⟨fun hab => ?_, a1 a b⟩⟩, l1⟩
  have := a2 _ _ hab
  simpa only [Equiv.coe_fn_mk, i1] using this

end Drawing

end PhyloTree
end Parsimony
