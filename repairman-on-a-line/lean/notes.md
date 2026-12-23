# Working notes: repairman in Lean (23 December 2026)
Plan (shorter than proof.md, no integrals over cuts):
- Lists of clients, cost v computed from the back; W = expected number of active clients.
- D = weighted sum of the moves "left client c goes in front of the block A of right clients seen so far", weight 1/W(A). (Abel summation of (E).)
- Three strips instead of cuts: the line is split at z (start) and at x; |a-b| = sum of the three parts, so v and D split exactly.
  Upper strip (>= x) and middle strip (z..x): direct. Lower strip: induction with the function Psi (Strips.lean).
- Beginning P: handled by averaging over the position after P (avg), for every start z separately.
Status log:
- Statement, Core compile (no sorry).
- Strips, Combine compile (no sorry): exists_better = the whole analytic part for lists. Next: Orders (first improper pair), Bridge (expectedCost = v), Main, Examples, Audit.
- Orders, Bridge, Main, Examples, Audit compile. README written. Full check from a clean copy (clean/, removed afterwards): all good, check_output.txt. FINISHED.
