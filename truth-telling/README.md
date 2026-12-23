# Sharing scan capacity: honest forecasts are an equilibrium for every group of four or more

**In plain words.** Hospital departments share a fixed number of MRI scans. Each forecasts its need, and the scans are divided in proportion to the forecasts. Asking for more than you need brings a penalty. M. Zonderland showed that honest forecasts are an equilibrium for 4, 5 and 6 departments, could not compute 7, tested larger groups by simulation and conjectured it for all of them. Here is a short proof for all N >= 4.

**Source.** M. E. Zonderland, "Curing the queue", PhD thesis, University of Twente, Proposition 6.3.4 (stated as a conjecture); the chapter corresponds to Zonderland and Timmer, European J. Operational Research 219 (2012), 630-637. The introduction of that chapter already presents the statement as a result for all groups above three, so only the proof can be new. **We have not read the journal version** (or the preprint, Twente Memorandum 1920, 2010); it may contain a proof.

**Model.** N users, needs D_i independent and uniform on (0, C), forecasts F_i, payoff C F_i / (F_1 + ... + F_N) - max(F_i - D_i, 0).

**Proof.** Let the others be honest, and let S be the sum of their needs. By Theorem 6.3.1 of the thesis the expected payoff of user 1 increases for F_1 < D_1, and for F_1 > D_1 its derivative is C E[S/(F_1 + S)^2] - 1.
1. S/(F_1 + S)^2 < 1/S, so the derivative is below C E[1/S] - 1 = E[1/S_k] - 1, where S_k is a sum of k = N - 1 independent uniform (0,1) numbers.
2. S_{k+1} >= S_k, so E[1/S_k] does not increase with k.
3. E[1/S_3] = (9/2) ln 3 - 6 ln 2 = 0.785 < 1 (integrate 1/s against the density of S_3).

So for N >= 4 the derivative is negative for every F_1 > D_1: the honest forecast F_1 = D_1 is the only best answer. QED

**Extension.** With reward x and penalty y instead of 1 and 1, honesty is an equilibrium for all needs exactly when y/x >= E[1/S_{N-1}] (1.386, 0.785, 0.557, 0.434, 0.356 for N = 3 to 7).

**How much it matters:** little; it closes a gap that the thesis left to simulation. Found by Claude Fable, followed step by step by Claude Opus 5.6. Not peer reviewed.
