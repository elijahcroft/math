import LaplacianEnergy.Extra
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# A 24-vertex counterexample

Two 5-cycles, completely joined to each other (every vertex of one to every vertex of the other),
and two copies of the complete graph `K₇`. The copy number `a` is attached by a single edge, from
its vertex `0` to the vertex `0` of the 5-cycle number `a`. The two attachment points lie in
different 5-cycles, so they are adjacent.

The graph is connected, has 24 vertices and 79 edges, its independence number is 4, and its
Laplacian energy is less than `40 = 2 (24 - 4)`.
-/

open Finset

namespace LaplacianEnergy.Small

/-- Ten vertices in two 5-cycles, and fourteen in two groups of seven. -/
abbrev Vert := (Fin 2 × Fin 5) ⊕ (Fin 2 × Fin 7)

/-- When two vertices are joined. -/
def adj : Vert → Vert → Prop
  | .inl p, .inl q => p.1 ≠ q.1 ∨ q.2 = p.2 + 1 ∨ p.2 = q.2 + 1
  | .inr p, .inr q => p.1 = q.1 ∧ p.2 ≠ q.2
  | .inl p, .inr q => q.2 = 0 ∧ p = (q.1, 0)
  | .inr p, .inl q => p.2 = 0 ∧ q = (p.1, 0)

instance : DecidableRel adj := fun x y => by
  rcases x with p | p <;> rcases y with q | q <;> unfold adj <;> infer_instance

theorem adj_symm : ∀ x y : Vert, adj x y → adj y x := by decide +kernel

theorem adj_irrefl : ∀ x : Vert, ¬ adj x x := by decide +kernel

/-- The 24-vertex graph. -/
def G : SimpleGraph Vert where
  Adj := adj
  symm := ⟨fun {x y} h => adj_symm x y h⟩
  loopless := ⟨fun x h => adj_irrefl x h⟩

instance : DecidableRel G.Adj := inferInstanceAs (DecidableRel adj)

theorem card_vert : Fintype.card Vert = 24 := by decide +kernel

theorem sum_degrees : ∑ x, G.degree x = 158 := by decide +kernel

theorem card_edges : #G.edgeFinset = 79 := by
  have := G.sum_degrees_eq_twice_card_edges
  rw [sum_degrees] at this
  omega

/-! ### The graph is connected -/

/-- Every vertex is within three steps of the vertex `0` of the first 5-cycle. -/
theorem three_steps : ∀ x : Vert, x = .inl (0, 0) ∨ adj x (.inl (0, 0)) ∨
    (∃ u, adj x u ∧ adj u (.inl (0, 0))) ∨
    ∃ u u', adj x u ∧ adj u u' ∧ adj u' (.inl (0, 0)) := by decide +kernel

theorem connected : G.Connected := by
  have h : ∀ x, G.Reachable x (.inl (0, 0)) := by
    intro x
    rcases three_steps x with rfl | h | ⟨u, h1, h2⟩ | ⟨u, u', h1, h2, h3⟩
    · exact .refl _
    · exact SimpleGraph.Adj.reachable (G := G) h
    · exact (SimpleGraph.Adj.reachable (G := G) h1).trans (SimpleGraph.Adj.reachable (G := G) h2)
    · exact ((SimpleGraph.Adj.reachable (G := G) h1).trans
        (SimpleGraph.Adj.reachable (G := G) h2)).trans (SimpleGraph.Adj.reachable (G := G) h3)
  have : Nonempty Vert := ⟨.inl (0, 0)⟩
  exact ⟨fun x y => (h x).trans (h y).symm⟩

/-! ### The independence number is 4 -/

/-- Among any three of the ten cycle vertices, two are joined. -/
theorem no_three : ∀ a b c : Fin 2 × Fin 5, a ≠ b → a ≠ c → b ≠ c →
    adj (.inl a) (.inl b) ∨ adj (.inl a) (.inl c) ∨ adj (.inl b) (.inl c) := by decide +kernel

theorem card_le_four {t : Finset Vert} (ht : G.IsIndepSet t) : #t ≤ 4 := by
  have hL : #t.toLeft ≤ 2 := by
    by_contra hcon
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (not_le.1 hcon)
    rw [mem_toLeft] at ha hb hc
    rcases no_three a b c hab hac hbc with h | h | h
    · exact ht ha hb (fun h' => hab (Sum.inl.inj h')) h
    · exact ht ha hc (fun h' => hac (Sum.inl.inj h')) h
    · exact ht hb hc (fun h' => hbc (Sum.inl.inj h')) h
  have hR : #t.toRight ≤ 2 := by
    have h := Finset.card_le_card_of_injOn (s := t.toRight) (t := (univ : Finset (Fin 2)))
      Prod.fst (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    · simpa using h
    · intro p hp q hq hpq
      by_contra hne
      refine ht (mem_toRight.1 (mem_coe.1 hp)) (mem_toRight.1 (mem_coe.1 hq))
        (fun h => hne (Sum.inr.inj h)) ⟨hpq, fun h2 => hne (Prod.ext hpq h2)⟩
  have := t.card_toLeft_add_card_toRight
  omega

/-- Four pairwise unjoined vertices: two in the first 5-cycle, one in each `K₇`. -/
def indep4 : Vert → Prop
  | .inl p => p.1 = 0 ∧ (p.2 = 1 ∨ p.2 = 3)
  | .inr p => p.2 = 1

instance : DecidablePred indep4 := fun x => by
  rcases x with p | p <;> unfold indep4 <;> infer_instance

theorem indep4_indep : ∀ x y : Vert, indep4 x → indep4 y → ¬ G.Adj x y := by decide +kernel

theorem indep4_card : #(univ.filter indep4) = 4 := by decide +kernel

/-- **The independence number of the 24-vertex graph is 4.** -/
theorem indepNum_eq : G.indepNum = 4 := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    exact card_le_four hs.isIndepSet
  · rw [← indep4_card]
    have h : G.IsIndepSet (univ.filter indep4 : Finset Vert) := by
      intro x hx y hy _
      exact indep4_indep x y (by simpa using hx) (by simpa using hy)
    exact h.card_le_indepNum

/-! ### The Laplacian energy is less than 40

The average degree is `2 · 79 / 24 = 79/12`. The table below holds 24 approximate eigenvectors of
the Laplacian, multiplied by `10⁵` and rounded, and `wn` holds the approximate values of
`10⁵ (eigenvalue - 79/12)`. So `L - 79/12` is the sum of the rank-one pieces
`(wn a / 10¹⁵) · vec a (vec a)ᵀ` plus a small leftover matrix, which is computed exactly. -/

/-- A numbering of the vertices, for reading the table. -/
def idx : Vert → ℕ
  | .inl p => 5 * p.1.1 + p.2.1
  | .inr p => 10 + 7 * p.1.1 + p.2.1

def vecTable : List (List ℤ) := [
  [20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412, 20412],
  [2786, 40, -358, -358, 40, -2786, -40, 358, 358, -40, 24038, 27124, 27124, 27124, 27124, 27124, 27124, -24038, -27124, -27124, -27124, -27124, -27124, -27124],
  [20287, 24674, 25327, 25327, 24674, 20287, 24674, 25327, 25327, 24674, -12947, -17890, -17890, -17890, -17890, -17890, -17890, -12947, -17890, -17890, -17890, -17890, -17890, -17890],
  [0, 60119, 37156, -37156, -60119, 0, -1924, -1189, 1189, 1924, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -1924, -1189, 1189, 1924, 0, -60119, -37156, 37156, 60119, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-37962, -14122, 35086, 35086, -14122, 37962, 14122, -35086, -35086, 14122, -24144, 4378, 4378, 4378, 4378, 4378, 4378, 24144, -4378, -4378, -4378, -4378, -4378, -4378],
  [38941, 15339, -33727, -33727, 15339, 38941, 15339, -33727, -33727, 15339, 24832, -4499, -4499, -4499, -4499, -4499, -4499, 24832, -4499, -4499, -4499, -4499, -4499, -4499],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 47504, -64843, 41667, -30302, 9781, -3807, 0, -11887, -10768, 6728, 15224, 11298, -10595],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33566, -8757, -26326, 24602, -66952, 43867, 0, -3399, -5821, 26373, 2372, -984, -18542],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55138, 33698, -12852, -1968, -21898, -52117, 0, 17738, -17663, -36566, 13688, 16323, 6480],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -747, -38228, -7980, 78813, 9772, -41631, 0, -13536, 13260, 1629, 5033, -6856, 470],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -20885, 29452, 63222, 2757, -42100, -32447, 0, -21375, 10843, 27502, 2583, 3224, -22776],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29570, -3342, 4811, -14195, -10512, -6333, 0, 5805, 68605, -6317, -44114, -41361, 17382],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10923, -10565, 9537, 6565, 1758, 3629, 0, 66971, 17025, -22116, 4654, -711, -65822],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12911, -4832, 6902, 2543, -17482, 25781, 0, -36009, 38767, -64533, 34829, 24550, 2396],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17445, 20873, -38202, -17992, 30921, -13045, 0, -36259, 31326, 28264, 27869, -1430, -49769],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2892, 2418, 7556, -3478, -5680, 2076, 0, 9776, -9870, -2016, 62603, -74598, 14105],
  [10218, -16340, 21085, 21085, -16340, -10218, 16340, -21085, -21085, 16340, 55354, -8250, -8250, -8250, -8250, -8250, -8250, -55354, 8250, 8250, 8250, 8250, 8250, 8250],
  [7017, -23198, 16651, 16651, -23198, 7017, -23198, 16651, 16651, -23198, 54171, -8015, -8015, -8015, -8015, -8015, -8015, 54171, -8015, -8015, -8015, -8015, -8015, -8015],
  [0, 27698, -44817, 44817, -27698, 0, -24795, 40119, -40119, 24795, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 24795, -40119, 40119, -24795, 0, 27698, -44817, 44817, -27698, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-31667, 40994, 7831, 7831, 40994, 31667, -40994, -7831, -7831, -40994, 21712, -2651, -2651, -2651, -2651, -2651, -2651, -21712, 2651, 2651, 2651, 2651, 2651, 2651],
  [51050, -26478, 5211, 5211, -26478, 51050, -26478, 5211, 5211, -26478, -29405, 3481, 3481, 3481, 3481, 3481, 3481, -29405, 3481, 3481, 3481, 3481, 3481, 3481],
  [49436, 18790, 27621, 27621, 18790, -49436, -18790, -27621, -27621, -18790, -17429, 1840, 1840, 1840, 1840, 1840, 1840, 17429, -1840, -1840, -1840, -1840, -1840, -1840]]

def wnList : List ℤ := [-658333, -646955, -630705, -20137, -20137, -6781, -6437, 41667, 41667, 41667, 41667, 41667, 41667, 41667, 41667, 41667, 41667, 112631, 117493, 203470, 203470, 260770, 286316, 388669]

def vec (a : Fin 24) (x : Vert) : ℤ := (vecTable.getD a.1 []).getD (idx x) 0

def wn (a : Fin 24) : ℤ := wnList.getD a.1 0

/-- The leftover, multiplied by `12 · 10¹⁵`. -/
def leftover (x y : Vert) : ℤ :=
  1000000000000000 * (12 * G.lapMatrix ℤ x y - if x = y then 79 else 0)
    - 12 * ∑ a, wn a * (vec a x * vec a y)

/-- The total cost of the pieces and of the leftover is below `40`, after multiplying everything
by `12 · 10¹⁵`. -/
theorem weight_int : 12 * (∑ a, |wn a| * ∑ x, vec a x ^ 2) + ∑ x, ∑ y, |leftover x y|
    < 480000000000000000 := by decide +kernel

/-- **The Laplacian energy of the 24-vertex graph is less than 40.** -/
theorem energy_lt : laplacianEnergy G < 40 := by
  have hc : 2 * (#G.edgeFinset : ℝ) / (Fintype.card Vert : ℝ) = 79 / 12 := by
    rw [card_edges, card_vert]; norm_num
  unfold laplacianEnergy
  rw [hc]
  refine lt_of_le_of_lt (sum_abs_eigenvalues_sub_le_add (lap_isHermitian G) (79 / 12)
    (fun a => (wn a : ℝ) / 1000000000000000) (fun a x => (vec a x : ℝ))
    (fun x y => (leftover x y : ℝ) / 12000000000000000) ?_) ?_
  · intro x y
    have h2 : ∑ a, (wn a : ℝ) / 1000000000000000 * ((vec a x : ℝ) * (vec a y : ℝ))
        = (∑ a, (wn a : ℝ) * ((vec a x : ℝ) * (vec a y : ℝ))) / 1000000000000000 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [h2, lapMatrix_intCast]
    simp only [leftover]
    push_cast
    split_ifs <;> ring
  · have h := (Int.cast_lt (R := ℝ)).2 weight_int
    push_cast at h
    have h2 : ∑ a, |(wn a : ℝ) / 1000000000000000| * ∑ x, (vec a x : ℝ) ^ 2
        = (∑ a, |(wn a : ℝ)| * ∑ x, (vec a x : ℝ) ^ 2) / 1000000000000000 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000000000)]; ring
    have h3 : ∑ x, ∑ y, |(leftover x y : ℝ) / 12000000000000000|
        = (∑ x, ∑ y, |(leftover x y : ℝ)|) / 12000000000000000 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12000000000000000)]
    rw [h2, h3]
    linarith

/-- **The 24-vertex counterexample**: the graph is connected, has 24 vertices and 79 edges and
independence number 4, and `LE(G) < 40 = 2(n - α(G))`. -/
theorem counterexample : G.Connected ∧ Fintype.card Vert = 24 ∧ #G.edgeFinset = 79 ∧
    G.indepNum = 4 ∧ laplacianEnergy G < 40 ∧
    laplacianEnergy G < 2 * ((Fintype.card Vert : ℝ) - (G.indepNum : ℝ)) := by
  refine ⟨connected, card_vert, card_edges, indepNum_eq, energy_lt, ?_⟩
  rw [card_vert, indepNum_eq]
  have := energy_lt
  norm_num
  linarith

end LaplacianEnergy.Small

#print axioms LaplacianEnergy.Small.counterexample
