import Herd.Moments

/-!
# Chains of contacts

`Reach B G i j`: there is a chain of contacts from `i` to `j` inside the set `B`.
`anc B G j`: the members from whom there is such a chain to `j` ("possible infectors of `j`").
-/

set_option linter.unusedSectionVars false

namespace Herd
open Finset Relation

section
variable {V : Type} [Fintype V] [DecidableEq V]

def Reach (B : Finset V) (G : V → Finset V) : V → V → Prop :=
  ReflTransGen fun a b => a ∈ B ∧ b ∈ B ∧ b ∈ G a

open Classical in
noncomputable def anc (B : Finset V) (G : V → Finset V) (j : V) : Finset V := {i | Reach B G i j}

theorem mem_anc {B : Finset V} {G : V → Finset V} {i j : V} : i ∈ anc B G j ↔ Reach B G i j := by
  simp [anc]

theorem self_mem_anc (B : Finset V) (G : V → Finset V) (j : V) : j ∈ anc B G j :=
  mem_anc.2 ReflTransGen.refl

theorem reach_univ {G : V → Finset V} {i j : V} :
    Reach univ G i j ↔ ReflTransGen (fun a b => b ∈ G a) i j := by simp [Reach]

theorem anc_subset {B : Finset V} (G : V → Finset V) {j : V} (hj : j ∈ B) : anc B G j ⊆ B := by
  intro i hi
  rcases ReflTransGen.cases_head (mem_anc.1 hi) with h | ⟨_, h, _⟩
  · exact h ▸ hj
  · exact h.1

theorem anc_mono {B K : Finset V} (h : B ⊆ K) (G : V → Finset V) (j : V) :
    anc B G j ⊆ anc K G j := fun _ hi =>
  mem_anc.2 (ReflTransGen.mono (fun _ _ hab => ⟨h hab.1, h hab.2.1, hab.2.2⟩) _ _ (mem_anc.1 hi))

theorem anc_congr {B : Finset V} {G G' : V → Finset V} (h : ∀ i ∈ B, G i = G' i) (j : V) :
    anc B G j = anc B G' j := by
  have : (fun a b => a ∈ B ∧ b ∈ B ∧ b ∈ G a) = fun a b => a ∈ B ∧ b ∈ B ∧ b ∈ G' a := by
    funext a b
    apply propext
    constructor <;> rintro ⟨h1, h2, h3⟩
    · exact ⟨h1, h2, h a h1 ▸ h3⟩
    · exact ⟨h1, h2, (h a h1).symm ▸ h3⟩
  ext i
  rw [mem_anc, mem_anc, Reach, Reach, this]

/-- Chains that end in a set `C` which contains with every member of `B` also all his contactors in `K`
stay in `C`. -/
theorem reach_restrict {C K : Finset V} {G : V → Finset V}
    (hC : ∀ a b, a ∈ K → b ∈ G a → b ∈ C → a ∈ C) {i j : V} (hj : j ∈ C) (h : Reach K G i j) :
    i ∈ C ∧ Reach C G i j := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨hj, ReflTransGen.refl⟩
  | head hab _ ih =>
    have ha := hC _ _ hab.1 hab.2.2 ih.1
    exact ⟨ha, ReflTransGen.head ⟨ha, ih.1, hab.2.2⟩ ih.2⟩

theorem anc_of_closed {C K : Finset V} (hCK : C ⊆ K) {G : V → Finset V}
    (hC : ∀ a b, a ∈ K → b ∈ G a → b ∈ C → a ∈ C) {j : V} (hj : j ∈ C) : anc C G j = anc K G j :=
  Finset.Subset.antisymm (anc_mono hCK G j) fun _ hi =>
    mem_anc.2 (reach_restrict hC hj (mem_anc.1 hi)).2

/-- The possible infectors of `j` inside `K` are exactly the set `B` if and only if everyone in `B` has a
chain to `j` inside `B`, and nobody in `K` outside `B` contacts `B`. -/
theorem anc_eq_iff {B K : Finset V} (hBK : B ⊆ K) {G : V → Finset V} {j : V} (hj : j ∈ B) :
    anc K G j = B ↔ anc B G j = B ∧ ∀ i ∈ K \ B, Disjoint (G i) B := by
  constructor
  · intro h
    have hC : ∀ a b, a ∈ K → b ∈ G a → b ∈ B → a ∈ B := by
      intro a b ha hab hb
      rw [← h] at hb ⊢
      have hbK : b ∈ K := hBK (h ▸ hb)
      exact mem_anc.2 (ReflTransGen.head ⟨ha, hbK, hab⟩ (mem_anc.1 hb))
    refine ⟨(anc_of_closed hBK hC hj).trans h, fun i hi => ?_⟩
    rw [Finset.mem_sdiff] at hi
    exact Finset.disjoint_left.2 fun b hb hbB => hi.2 (hC i b hi.1 hb hbB)
  · rintro ⟨h, hd⟩
    rw [← anc_of_closed hBK _ hj, h]
    intro a b ha hab hb
    by_contra haB
    exact Finset.disjoint_left.1 (hd a (Finset.mem_sdiff.2 ⟨ha, haB⟩)) hab hb

/-- If everyone contacts `j` then everyone is a possible infector of `j`. -/
theorem anc_eq_univ {G : V → Finset V} {j : V} (h : ∀ i, i ≠ j → j ∈ G i) : anc univ G j = univ := by
  refine Finset.eq_univ_iff_forall.2 fun i => mem_anc.2 ?_
  by_cases hij : i = j
  · exact hij ▸ ReflTransGen.refl
  · exact ReflTransGen.single ⟨mem_univ _, mem_univ _, h i hij⟩

/-! ### The outcome of an epidemic -/

theorem mem_infected {G : V → Finset V} {A : Finset V} {j : V} :
    j ∈ infected G A ↔ ∃ i ∈ A, ReflTransGen (fun a b => b ∈ G a) i j := by simp [infected]

/-- `j` escapes if and only if none of his possible infectors was infected from outside. -/
theorem escapes_iff {G : V → Finset V} {A : Finset V} {j : V} :
    j ∈ (infected G A)ᶜ ↔ Disjoint A (anc univ G j) := by
  rw [Finset.mem_compl, mem_infected, Finset.disjoint_left]
  simp only [mem_anc, reach_univ]
  push Not
  rfl

/-- The outcome depends only on the contacts of those who get infected. -/
theorem infected_congr {G G' : V → Finset V} {A : Finset V}
    (h : ∀ i ∈ infected G A, G i = G' i) : infected G' A = infected G A := by
  ext j
  constructor
  · rw [mem_infected]
    rintro ⟨i, hi, hij⟩
    induction hij with
    | refl => exact mem_infected.2 ⟨i, hi, ReflTransGen.refl⟩
    | tail _ hbc ih =>
      obtain ⟨i', hi', hb⟩ := mem_infected.1 ih
      exact mem_infected.2 ⟨i', hi', hb.tail ((h _ ih).symm ▸ hbc)⟩
  · intro hj
    obtain ⟨i, hi, hij⟩ := mem_infected.1 hj
    refine mem_infected.2 ⟨i, hi, ?_⟩
    clear hj
    induction hij with
    | refl => exact ReflTransGen.refl
    | tail hab hbc ih =>
      exact ih.tail (h _ (mem_infected.2 ⟨i, hi, hab⟩) ▸ hbc)

/-- Someone who contacts an escaped member has escaped himself. -/
theorem escaped_closed {G : V → Finset V} {A : Finset V} (a b : V) (hab : b ∈ G a)
    (hb : b ∈ (infected G A)ᶜ) : a ∈ (infected G A)ᶜ := by
  rw [Finset.mem_compl] at *
  intro ha
  obtain ⟨i, hi, h⟩ := mem_infected.1 ha
  exact hb (mem_infected.2 ⟨i, hi, h.tail hab⟩)

/-- All possible infectors of an escaped member have escaped. -/
theorem anc_escaped {G : V → Finset V} {A : Finset V} {j : V} (hj : j ∈ (infected G A)ᶜ) :
    anc (infected G A)ᶜ G j = anc univ G j :=
  anc_of_closed (Finset.subset_univ _) (fun a b _ => escaped_closed a b) hj

/-- Counting the pairs (i, j) with a chain from `i` to `j` in two ways. -/
theorem sum_infected_eq (G : V → Finset V) :
    ∑ i, (#(infected G {i}) : ℝ) = ∑ j, (#(anc univ G j) : ℝ) := by
  classical
  have h1 : ∀ i, (#(infected G {i}) : ℝ) = ∑ j, if Reach univ G i j then (1 : ℝ) else 0 := by
    intro i
    rw [Finset.sum_boole]
    congr 2
    ext j
    simp [mem_infected, reach_univ]
  have h2 : ∀ j, (#(anc univ G j) : ℝ) = ∑ i, if Reach univ G i j then (1 : ℝ) else 0 := by
    intro j
    rw [Finset.sum_boole]
    congr 2
  simp only [h1, h2]
  exact Finset.sum_comm

end

end Herd
