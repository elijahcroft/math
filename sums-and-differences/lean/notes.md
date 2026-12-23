# Working notes: sums against differences in Lean (23 December 2026)
Plan (general k >= 4):
- Labels.lean: steps (sign, index) as vectors; perm_of_vecs (no cancellation => same multiset); seven_bad; two_relations = Lemma 1 (two non-parallel relations).
- Count.lean: Lemma 2, simpler: multiply by the minor Delta instead of rounding down; gives |V| <= (300R+1)^(K-2).
- Ball.lean: graph = ball of radius R about z = (1,1,1,-2,0,...), v ~ w iff v+w = 2e_i and v != w (parity condition not needed).
- Main.lean: u = (600m)^(m-1), k = m+1, R = 2mu.
Status log:
- Statement, Labels compile (two_relations done, no sorry).
- Count compiles.
- Ball, Main compile: main_theorem for every k >= 4, conjecture_false, indices_are_attained. Next: Examples (triangle), Audit, README, clean check.
- Examples, Audit, README done. Full check from a clean copy (removed afterwards): see check_output.txt. FINISHED.
