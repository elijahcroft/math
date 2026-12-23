import Repairman.Core

/-!
# The weighted sum of the moves on three strips of the line

The clients of the left side (`lft`), those of the right side, and the client `x`.
`Tot` is the sum studied in the proof: the moves of the left clients in front of the right ones
seen before them, and the move of `x` in front of everybody.
-/

namespace Repairman

variable {ι : Type*} (y p : ι → ℝ) (lft : ι → Prop) [DecidablePred lft]

/-- The complete weighted sum: `b, C` are the clients between, `x` the skipped client, `S` the rest. -/
noncomputable def Tot (b x : ι) (C S : List ι) (z : ℝ) : ℝ :=
  D y p lft (x :: S) z [] [b] C
    + (v y p (x :: (b :: C ++ S)) z - v y p (b :: C ++ x :: S) z) / p x

variable {p} (hp : ∀ c, 0 < p c ∧ p c ≤ 1)
include hp

/-! ### Clients who live at the starting point -/

omit hp in
lemma v_home (L Q : List ι) (o : ℝ) (hL : ∀ c ∈ L, y c = o) :
    v y p (L ++ Q) o = v y p Q o := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    have h1 := hL c (by simp)
    have h2 := ih (fun d hd => hL d (by simp [hd]))
    simp only [List.cons_append, v_cons, h1, h2, sub_self, abs_zero]; ring

/-! ### Upper strip: everybody of the left side, `x` and the start are at `o` -/

lemma D_upper (T : List ι) (o : ℝ) (L A Q : List ι) (hL : ∀ c ∈ L, y c = o)
    (hQ : ∀ c ∈ Q, lft c → y c = o) : D y p lft T o L A Q ≤ 0 := by
  induction Q generalizing L A with
  | nil => simp [D]
  | cons c Q ih =>
    have hQ' : ∀ d ∈ Q, lft d → y d = o := fun d hd => hQ d (by simp [hd])
    simp only [D]
    split_ifs with hc
    · have hco := hQ c (by simp) hc
      have hL' : ∀ d ∈ L ++ [c], y d = o := by
        intro d hd
        rcases List.mem_append.1 hd with h | h
        · exact hL d h
        · rw [List.mem_singleton.1 h]; exact hco
      have h1 := ih (L ++ [c]) A hL' hQ'
      have h2 : v y p (L ++ c :: (A ++ (Q ++ T))) o = v y p (A ++ (Q ++ T)) o := by
        have := v_home (p := p) y (L ++ [c]) (A ++ (Q ++ T)) o hL'
        simpa using this
      have h3 := mul_nonneg (hp c).1.le (gain_nonneg y hp c (Q ++ T) A o)
      rw [h2, v_home y L _ o hL, v_insert]
      have h4 : (v y p (A ++ (Q ++ T)) o - (v y p (A ++ (Q ++ T)) o
          + p c * gain y p c (Q ++ T) A o)) / W p A ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (W_nonneg hp A)
      linarith
    · exact ih L (A ++ [c]) hL hQ'

lemma Tot_upper (b x : ι) (C S : List ι) (o : ℝ) (hx : y x = o) (hC : ∀ c ∈ C, lft c → y c = o) :
    Tot y p lft b x C S o ≤ -gain y p x S (b :: C) o := by
  have h1 := D_upper y lft hp (x :: S) o [] [b] C (by simp) hC
  have hpx := (hp x).1
  have h2 : v y p (x :: (b :: C ++ S)) o = v y p (b :: C ++ S) o :=
    v_home (p := p) y [x] _ o (by simpa using hx)
  have h3 : (v y p (x :: (b :: C ++ S)) o - v y p (b :: C ++ x :: S) o) / p x
      = -gain y p x S (b :: C) o := by
    rw [h2, v_insert]; field_simp; ring
  unfold Tot
  linarith

/-! ### Middle strip: the left side and the start at `o`, the right side and `x` at `f` -/

/-- Probability that no client of the right side in the list is active. -/
noncomputable def offR (p : ι → ℝ) (lft : ι → Prop) [DecidablePred lft] : List ι → ℝ
  | [] => 1
  | c :: Q => if lft c then offR p lft Q else (1 - p c) * offR p lft Q

lemma offR_nonneg (Q : List ι) : 0 ≤ offR p lft Q := by
  induction Q with
  | nil => simp [offR]
  | cons c Q ih =>
    simp only [offR]
    split_ifs
    · exact ih
    · exact mul_nonneg (by linarith [(hp c).2]) ih

omit hp in
lemma far_block (o f : ℝ) (hof : o ≤ f) (A Q : List ι) (hA : ∀ c ∈ A, y c = f) :
    v y p (A ++ Q) o = v y p Q o + W p A * (f - o)
      + (1 - off p A) * (W p Q * (f - o) + v y p Q f - v y p Q o) := by
  induction A with
  | nil => simp
  | cons c A ih =>
    have h1 := hA c (by simp)
    have h2 := ih (fun d hd => hA d (by simp [hd]))
    have h3 := v_home (p := p) y A Q f (fun d hd => hA d (by simp [hd]))
    have h4 : |o - f| = f - o := by rw [abs_of_nonpos (by linarith)]; ring
    simp only [List.cons_append, v_cons, h1, h2, h3, h4, W_append, W_cons, off_cons]; ring

/-- What the block of right clients seen so far has to satisfy. -/
def Blk (p : ι → ℝ) (A : List ι) : Prop :=
  0 < W p A ∧ 1 - off p A ≤ W p A ∧ W p A * off p A ≤ 1 - off p A

omit hp in
lemma Blk_single {b : ι} (hb : 0 < p b) : Blk p [b] := by
  refine ⟨by simpa using hb, by simp, ?_⟩
  simp only [W_cons, W_nil, off_cons, off_nil]
  nlinarith [mul_pos hb hb]

lemma Blk_snoc {A : List ι} (hA : Blk p A) (c : ι) : Blk p (A ++ [c]) := by
  obtain ⟨h1, h2, h3⟩ := hA
  have hc := hp c
  have h0 := off_mem hp A
  have ha : 0 ≤ p c * (1 - off p A) := mul_nonneg hc.1.le (by linarith)
  have hb : 0 ≤ p c * off p A := mul_nonneg hc.1.le h0.1
  have hd : 0 ≤ p c * (p c * off p A) := mul_nonneg hc.1.le hb
  refine ⟨?_, ?_, ?_⟩ <;> simp only [W_append, W_cons, W_nil, off_append, off_cons, off_nil]
  · linarith
  · nlinarith
  · have := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ 1 - p c)
    nlinarith

lemma D_middle (T : List ι) (o f : ℝ) (hof : o ≤ f) (L A Q : List ι) (hL : ∀ c ∈ L, y c = o)
    (hA : ∀ c ∈ A, y c = f) (hB : Blk p A)
    (hQ : ∀ c ∈ Q, (lft c → y c = o) ∧ (¬ lft c → y c = f)) :
    D y p lft T o L A Q ≤
      off p A * (offR p lft Q * (W p T * (f - o) + v y p T f - v y p T o)
        - (W p (Q ++ T) * (f - o) + v y p (Q ++ T) f - v y p (Q ++ T) o)) := by
  induction Q generalizing L A with
  | nil => simp [D, offR]
  | cons c Q ih =>
    have hQ' : ∀ d ∈ Q, (lft d → y d = o) ∧ (¬ lft d → y d = f) :=
      fun d hd => hQ d (by simp [hd])
    have hof' : |f - o| = f - o := abs_of_nonneg (by linarith)
    have hfo' : |o - f| = f - o := by rw [abs_of_nonpos (by linarith)]; ring
    simp only [D, offR]
    split_ifs with hc
    · have hco := (hQ c (by simp)).1 hc
      have hL' : ∀ d ∈ L ++ [c], y d = o := by
        intro d hd
        rcases List.mem_append.1 hd with h | h
        · exact hL d h
        · rw [List.mem_singleton.1 h]; exact hco
      have h1 := ih (L ++ [c]) A hL' hA hB hQ'
      have h2 : v y p (L ++ c :: (A ++ (Q ++ T))) o = v y p (A ++ (Q ++ T)) o := by
        have := v_home (p := p) y (L ++ [c]) (A ++ (Q ++ T)) o hL'
        simpa using this
      rw [h2, v_home y L _ o hL, far_block y o f hof A _ hA, far_block y o f hof A _ hA]
      have h5 := v_lip y hp (Q ++ T) f o
      rw [hof'] at h5
      obtain ⟨hk, _, hk2⟩ := hB
      -- the exact change of the cost
      have h6 : (v y p (Q ++ T) o + W p A * (f - o)
            + (1 - off p A) * (W p (Q ++ T) * (f - o) + v y p (Q ++ T) f - v y p (Q ++ T) o)
          - (v y p (c :: (Q ++ T)) o + W p A * (f - o)
            + (1 - off p A) * (W p (c :: (Q ++ T)) * (f - o) + v y p (c :: (Q ++ T)) f
              - v y p (c :: (Q ++ T)) o))) / W p A
          = -((1 - off p A) / W p A) *
            (p c * (2 * (f - o) + (W p (Q ++ T) * (f - o) + v y p (Q ++ T) o
              - v y p (Q ++ T) f))) := by
        simp only [v_cons, hco, hof', sub_self, abs_zero, W_cons]; ring
      have h7 : off p A ≤ (1 - off p A) / W p A := by
        rw [le_div_iff₀ hk]; linarith
      have h8 : 0 ≤ p c * (2 * (f - o) + (W p (Q ++ T) * (f - o) + v y p (Q ++ T) o
              - v y p (Q ++ T) f)) := mul_nonneg (hp c).1.le (by linarith)
      have h9 := mul_le_mul_of_nonneg_right h7 h8
      rw [h6]
      have h10 : W p (c :: Q ++ T) * (f - o) + v y p (c :: Q ++ T) f - v y p (c :: Q ++ T) o
          = (W p (Q ++ T) * (f - o) + v y p (Q ++ T) f - v y p (Q ++ T) o)
            + p c * (2 * (f - o) + (W p (Q ++ T) * (f - o) + v y p (Q ++ T) o
              - v y p (Q ++ T) f)) := by
        simp only [List.cons_append, v_cons, hco, hof', sub_self, abs_zero, W_cons]; ring
      rw [h10]
      linarith
    · have hcf := (hQ c (by simp)).2 hc
      have hA' : ∀ d ∈ A ++ [c], y d = f := by
        intro d hd
        rcases List.mem_append.1 hd with h | h
        · exact hA d h
        · rw [List.mem_singleton.1 h]; exact hcf
      have h1 := ih L (A ++ [c]) hL hA' (Blk_snoc hp hB c) hQ'
      have h10 : W p (c :: Q ++ T) * (f - o) + v y p (c :: Q ++ T) f - v y p (c :: Q ++ T) o
          = (1 - p c) * (W p (Q ++ T) * (f - o) + v y p (Q ++ T) f - v y p (Q ++ T) o) := by
        simp only [List.cons_append, v_cons, hcf, hfo', sub_self, abs_zero, W_cons]; ring
      rw [h10]
      refine h1.trans (le_of_eq ?_)
      simp only [off_append, off_cons, off_nil]; ring

lemma gain_middle (x : ι) (S Q : List ι) (o f : ℝ) (hof : o ≤ f) (hx : y x = f)
    (hQ : ∀ c ∈ Q, (lft c → y c = o) ∧ (¬ lft c → y c = f)) :
    (f - o) + offR p lft Q * (W p S * (f - o) + v y p S f - v y p S o) ≤ gain y p x S Q o := by
  have hfo' : |o - f| = f - o := by rw [abs_of_nonpos (by linarith)]; ring
  induction Q with
  | nil => simp only [offR, gain, hx, hfo']; linarith
  | cons c Q ih =>
    have h1 := ih (fun d hd => hQ d (by simp [hd]))
    have hc1 := hp c
    simp only [offR, gain]
    split_ifs with hc
    · rw [(hQ c (by simp)).1 hc]; simp only [sub_self, abs_zero]; linarith
    · rw [(hQ c (by simp)).2 hc, hfo']
      have h2 := mul_nonneg hc1.1.le (gain_nonneg y hp x S Q f)
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - p c)
      linarith

lemma Tot_middle (b x : ι) (C S : List ι) (o f : ℝ) (hof : o ≤ f) (hx : y x = f) (hb : y b = f)
    (hbl : ¬ lft b) (hC : ∀ c ∈ C, (lft c → y c = o) ∧ (¬ lft c → y c = f)) :
    Tot y p lft b x C S o ≤ -(p x * gain y p x S (b :: C) f) := by
  have hfo' : |o - f| = f - o := by rw [abs_of_nonpos (by linarith)]; ring
  have hof' : |f - o| = f - o := abs_of_nonneg (by linarith)
  have hpx := hp x
  have h1 := D_middle y lft hp (x :: S) o f hof [] [b] C (by simp) (by simpa using hb)
    (Blk_single (hp b).1) hC
  have hbC : ∀ c ∈ b :: C, (lft c → y c = o) ∧ (¬ lft c → y c = f) := by
    intro c hc
    rcases List.mem_cons.1 hc with rfl | h
    · exact ⟨fun h => absurd h hbl, fun _ => hb⟩
    · exact hC c h
  have h2 := gain_middle y lft hp x S (b :: C) o f hof hx hbC
  have h3 : (v y p (x :: (b :: C ++ S)) o - v y p (b :: C ++ x :: S) o) / p x
      = (f - o) + (W p (b :: C ++ S) * (f - o) + v y p (b :: C ++ S) f - v y p (b :: C ++ S) o)
        - gain y p x S (b :: C) o := by
    rw [v_insert, v_cons, hx, hfo', div_eq_iff hpx.1.ne']; ring
  have h4 : off p [b] * (offR p lft C * (W p (x :: S) * (f - o) + v y p (x :: S) f
        - v y p (x :: S) o)
      - (W p (C ++ x :: S) * (f - o) + v y p (C ++ x :: S) f - v y p (C ++ x :: S) o))
      = offR p lft (b :: C) * ((1 - p x) * (W p S * (f - o) + v y p S f - v y p S o))
      - (W p (b :: C ++ x :: S) * (f - o) + v y p (b :: C ++ x :: S) f
          - v y p (b :: C ++ x :: S) o) := by
    simp only [offR, ite_eq_right hbl, List.cons_append, v_cons, hb, hx, hfo', sub_self, abs_zero,
      W_cons, off_cons, off_nil]; ring
  have h5 : W p (b :: C ++ x :: S) * (f - o) + v y p (b :: C ++ x :: S) f
        - v y p (b :: C ++ x :: S) o
      = (W p (b :: C ++ S) * (f - o) + v y p (b :: C ++ S) f - v y p (b :: C ++ S) o)
        + p x * ((f - o) + gain y p x S (b :: C) f - gain y p x S (b :: C) o) := by
    rw [v_insert, v_insert]; simp only [W_append, W_cons]; ring
  rw [h4, h5] at h1
  have h6 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - p x)
  unfold Tot
  rw [h3]
  linarith

/-! ### Lower strip: the right side, `x` and the start at `o`, the left side below -/

/-- `h Q s`: how much the bound of `v_lip` is missed between `s` and the start `o`. -/
noncomputable def slack (y p : ι → ℝ) (o : ℝ) (Q : List ι) (s : ℝ) : ℝ :=
  v y p Q o - v y p Q s + W p Q * |s - o|

lemma slack_nonneg (o : ℝ) (Q : List ι) (s : ℝ) : 0 ≤ slack y p o Q s := by
  have := v_lip y hp Q s o
  unfold slack; linarith

lemma slack_cons_ge (o : ℝ) (c : ι) (Q : List ι) (s : ℝ) :
    (1 - p c) * slack y p o Q s ≤ slack y p o (c :: Q) s := by
  have h1 := abs_sub_le s o (y c)
  have h2 := mul_nonneg (mul_nonneg (hp c).1.le (by linarith [W_nonneg hp Q] : 0 ≤ 1 + W p Q))
    (by linarith : 0 ≤ |s - o| + |o - y c| - |s - y c|)
  simp only [slack, v_cons, W_cons]; nlinarith

lemma slack_ge (o : ℝ) (Q S : List ι) (s : ℝ) :
    off p Q * slack y p o S s ≤ slack y p o (Q ++ S) s := by
  induction Q with
  | nil => simp
  | cons c Q ih =>
    have h1 := slack_cons_ge y hp o c (Q ++ S) s
    have h2 := mul_le_mul_of_nonneg_left ih (by linarith [(hp c).2] : 0 ≤ 1 - p c)
    simp only [off_cons, List.cons_append]; linarith

omit hp in
lemma slack_home (o : ℝ) (c : ι) (hc : y c = o) (Q : List ι) (s : ℝ) :
    slack y p o (c :: Q) s = (1 - p c) * slack y p o Q s := by
  simp only [slack, v_cons, W_cons, hc, sub_self, abs_zero]; ring

lemma gain_almost_lip (o : ℝ) (x : ι) (hx : y x = o) (S Q : List ι) (s : ℝ) :
    gain y p x S Q s ≤ |s - o| + gain y p x S Q o + off p Q * slack y p o S s := by
  induction Q generalizing s with
  | nil => simp only [gain, hx, slack, sub_self, abs_zero, off_nil]; linarith
  | cons c Q ih =>
    have h1 := hp c
    have h2 := mul_le_mul_of_nonneg_left (ih s) (by linarith : 0 ≤ 1 - p c)
    have h3 := mul_le_mul_of_nonneg_left (abs_sub_le s o (y c)) h1.1.le
    simp only [gain, off_cons]; linarith

omit hp in
/-- A block of clients who all live at `o`. -/
lemma home_block (o : ℝ) (A Q : List ι) (hA : ∀ c ∈ A, y c = o) (s : ℝ) :
    v y p (A ++ Q) s = off p A * v y p Q s + (1 - off p A) * v y p Q o
      + |s - o| * (W p A + (1 - off p A) * W p Q) := by
  induction A with
  | nil => simp
  | cons c A ih =>
    have h1 := hA c (by simp)
    have h2 := ih (fun d hd => hA d (by simp [hd]))
    have h3 := v_home (p := p) y A Q o (fun d hd => hA d (by simp [hd]))
    simp only [List.cons_append, v_cons, h1, h2, h3, W_append, W_cons, off_cons]; ring

/-- The bound kept in the induction. `r` stands for (probability that somebody of the block `A` is
active) / (expected number of active clients of `A`). -/
noncomputable def Psi (y p : ι → ℝ) (o : ℝ) (x : ι) (S : List ι) (r : ℝ) (Q : List ι) (s : ℝ) : ℝ :=
  (s - o) + gain y p x S Q s - r * slack y p o (Q ++ x :: S) s
    - (1 - r * (1 - p x)) * (off p Q * slack y p o S s)

lemma Psi_right (o : ℝ) (x : ι) (hx : y x = o) (S Q : List ι) (c : ι) (hc : y c = o) (r r' : ℝ)
    (hr : (1 - p c) * r ≤ r') (s : ℝ) (hs : s ≤ o) :
    Psi y p o x S r' Q s ≤ Psi y p o x S r (c :: Q) s := by
  have h1 := gain_almost_lip y hp o x hx S Q s
  have h2 : off p Q * ((1 - p x) * slack y p o S s) ≤ slack y p o (Q ++ x :: S) s := by
    rw [← slack_home y o x hx]; exact slack_ge y hp o Q (x :: S) s
  have hs' : |s - o| = o - s := by rw [abs_of_nonpos (by linarith)]; ring
  have h3 := mul_le_mul_of_nonneg_left h1 (hp c).1.le
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ r' - (1 - p c) * r)
  rw [hs'] at h3
  simp only [Psi, List.cons_append, slack_home y o c hc, gain, off_cons, hc, hs']
  linarith

lemma Psi_left (o : ℝ) (x : ι) (S Q A : List ι) (c : ι)
    (hA : ∀ d ∈ A, y d = o) (hB : Blk p A) (hco : y c ≤ o) (s : ℝ) (hs : s ≤ o) (hcs : y c ≤ s) :
    (v y p (c :: (A ++ (Q ++ x :: S))) s - v y p (A ++ c :: (Q ++ x :: S)) s) / W p A
      + (p c * Psi y p o x S ((1 - off p A) / W p A) Q (y c)
        + (1 - p c) * Psi y p o x S ((1 - off p A) / W p A) Q s)
      ≤ Psi y p o x S ((1 - off p A) / W p A) (c :: Q) s := by
  have hk := hB.1
  have hs' : |s - o| = o - s := by rw [abs_of_nonpos (by linarith)]; ring
  have hc' : |y c - o| = o - y c := by rw [abs_of_nonpos (by linarith)]; ring
  have hoc : |o - y c| = o - y c := abs_of_nonneg (by linarith)
  have hsc : |s - y c| = s - y c := abs_of_nonneg (by linarith)
  have hr : (1 - off p A) / W p A ≤ 1 := by rw [div_le_one hk]; exact hB.2.1
  have hr0 : 0 ≤ (1 - off p A) / W p A :=
    div_nonneg (by linarith [(off_mem hp A).2]) hk.le
  have hpx := hp x
  -- the change of the cost, exactly
  have h1 : (v y p (c :: (A ++ (Q ++ x :: S))) s - v y p (A ++ c :: (Q ++ x :: S)) s) / W p A
      = p c * (2 * (s - y c) + (1 - off p A) / W p A *
          (2 * (s - o) * (1 + W p (Q ++ x :: S)) + slack y p o (Q ++ x :: S) (y c))) := by
    rw [v_cons, home_block y o A _ hA, home_block y o A _ hA, home_block y o A _ hA]
    simp only [v_cons, slack, hs', hc', hoc, hsc]
    rw [W_append p A, W_cons]
    field_simp
    ring
  have h2 : slack y p o (c :: (Q ++ x :: S)) s = (1 - p c) * slack y p o (Q ++ x :: S) s
      - 2 * p c * (s - o) * (1 + W p (Q ++ x :: S)) := by
    simp only [slack, v_cons, W_cons, hs', hoc, hsc]; ring
  rw [h1]
  simp only [Psi, List.cons_append, h2, gain, off_cons, hsc]
  -- what remains: `slack` is not negative
  have h3 : 0 ≤ (1 - (1 - off p A) / W p A * (1 - p x)) * (p c * (off p Q * slack y p o S (y c))) := by
    refine mul_nonneg ?_ (mul_nonneg (hp c).1.le
      (mul_nonneg (off_mem hp Q).1 (slack_nonneg y hp o S _)))
    have := mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ 1 - p x)
    nlinarith
  linarith

lemma ratio_snoc {A : List ι} (hB : Blk p A) (c : ι) :
    (1 - p c) * ((1 - off p A) / W p A) ≤ (1 - off p (A ++ [c])) / W p (A ++ [c]) := by
  obtain ⟨h1, h2, h3⟩ := hB
  have hc := hp c
  have h0 := off_mem hp A
  have hW : W p (A ++ [c]) = W p A + p c := by simp
  have ho : off p (A ++ [c]) = off p A * (1 - p c) := by simp
  rw [hW, ho, ← mul_div_assoc, div_le_div_iff₀ h1 (by linarith)]
  have h4 : 0 ≤ p c * ((W p A - (1 - off p A)) + p c * (1 - off p A)) :=
    mul_nonneg hc.1.le (add_nonneg (by linarith) (mul_nonneg hc.1.le (by linarith)))
  nlinarith

lemma D_lower (o : ℝ) (x : ι) (hx : y x = o) (S : List ι) (L A Q : List ι)
    (hL : ∀ d ∈ L, y d ≤ o) (hA : ∀ d ∈ A, y d = o) (hB : Blk p A)
    (hQ : ∀ c ∈ Q, (lft c → y c ≤ o) ∧ (¬ lft c → y c = o))
    (hLQ : ∀ d ∈ L, ∀ c ∈ Q, lft c → y c ≤ y d)
    (hs : Q.Pairwise (fun c d => lft c → lft d → y d ≤ y c)) :
    D y p lft (x :: S) o L A Q ≤ avg y p L (Psi y p o x S ((1 - off p A) / W p A) Q) o := by
  induction Q generalizing L A with
  | nil =>
    simp only [D]
    rw [← avg_zero y p L o]
    have key : ∀ s, s ≤ o → 0 ≤ Psi y p o x S ((1 - off p A) / W p A) [] s := by
      intro s hs
      have hs' : |s - o| = o - s := by rw [abs_of_nonpos (by linarith)]; ring
      simp only [Psi, gain, List.nil_append, slack_home y o x hx, hx, off_nil]
      simp only [slack, hs']
      apply le_of_eq; ring
    exact avg_mono y hp L _ _ o (key o le_rfl) (fun c hc => key _ (hL c hc))
  | cons c Q ih =>
    have hQ' : ∀ d ∈ Q, (lft d → y d ≤ o) ∧ (¬ lft d → y d = o) :=
      fun d hd => hQ d (by simp [hd])
    have hs' := (List.pairwise_cons.1 hs)
    simp only [D]
    split_ifs with hc
    · have hco := (hQ c (by simp)).1 hc
      have h1 := ih (L ++ [c]) A
        (by
          intro d hd
          rcases List.mem_append.1 hd with h | h
          · exact hL d h
          · rw [List.mem_singleton.1 h]; exact hco) hA hB hQ'
        (by
          intro d hd e he hle
          rcases List.mem_append.1 hd with h | h
          · exact hLQ d h e (by simp [he]) hle
          · rw [List.mem_singleton.1 h]; exact hs'.1 e he hc hle) hs'.2
      rw [avg_append_singleton] at h1
      rw [v_append_sub y p L _ _ (by simp only [W_append, W_cons]; ring), ← avg_div]
      refine (add_le_add_right h1 _).trans ?_
      rw [← avg_add]
      refine avg_mono y hp L _ _ o ?_ ?_
      · exact Psi_left y hp o x S Q A c hA hB hco o le_rfl hco
      · intro d hd
        exact Psi_left y hp o x S Q A c hA hB hco (y d) (hL d hd) (hLQ d hd c (by simp) hc)
    · have hco := (hQ c (by simp)).2 hc
      have h1 := ih L (A ++ [c]) hL
        (by
          intro d hd
          rcases List.mem_append.1 hd with h | h
          · exact hA d h
          · rw [List.mem_singleton.1 h]; exact hco) (Blk_snoc hp hB c) hQ'
        (fun d hd e he => hLQ d hd e (by simp [he])) hs'.2
      refine h1.trans ?_
      have hr := ratio_snoc hp hB c
      exact avg_mono y hp L _ _ o (Psi_right y hp o x hx S Q c hco _ _ hr o le_rfl)
        (fun d hd => Psi_right y hp o x hx S Q c hco _ _ hr _ (hL d hd))

lemma Tot_lower (b x : ι) (C S : List ι) (o : ℝ) (hx : y x = o) (hb : y b = o)
    (hC : ∀ c ∈ C, (lft c → y c ≤ o) ∧ (¬ lft c → y c = o))
    (hs : C.Pairwise (fun c d => lft c → lft d → y d ≤ y c)) :
    Tot y p lft b x C S o ≤ 0 := by
  have hpx := (hp x).1
  have h1 := D_lower y lft hp o x hx S [] [b] C (by simp) (by simpa using hb)
    (Blk_single (hp b).1) hC (by simp) hs
  have h2 : v y p (x :: (b :: C ++ S)) o = v y p (b :: C ++ S) o :=
    v_home (p := p) y [x] _ o (by simpa using hx)
  have h3 : (v y p (x :: (b :: C ++ S)) o - v y p (b :: C ++ x :: S) o) / p x
      = -gain y p x S (b :: C) o := by
    rw [h2, v_insert]; field_simp; ring
  have h4 : gain y p x S (b :: C) o = gain y p x S C o := by
    simp only [gain, hb, sub_self, abs_zero]; ring
  have h5 : avg y p [] (Psi y p o x S ((1 - off p [b]) / W p [b]) C) o = gain y p x S C o := by
    simp only [avg, Psi, slack, sub_self, abs_zero]; ring
  unfold Tot
  rw [h3, h4]
  linarith

end Repairman
