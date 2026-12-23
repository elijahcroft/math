# How much faster do k random walkers find something?

**In plain words.** One person wanders at random through a network until they stand on a target. Now send k people from the same place, independently. Can they be more than k times faster? From the worst place, no. This was an open problem from 2009, and the proof is short.

## 1. The answer to an open problem
*Source.* K. Efremenko, O. Reingold, "How well do random walks parallelize?", APPROX-RANDOM 2009, Open Problem 3.4: "Prove or disprove that for any graph G, h_max ≤ k h^k_max." Here h_max is the largest expected time for one walk to hit a target (over all starts and targets), and h^k_max the same for the first of k independent walks from one start. The authors proved it with 4k in place of k.

**Theorem.** For every finite irreducible chain (weighted and directed graphs included) and every k ≥ 1, h_max ≤ k h^k_max. More precisely
h^k_max ≥ 1 / (1 - (1 - 1/h_max)^k), with equality on complete graphs.

**Proof.** Take a start u and a target v with the largest expected time M = h_max. Let T be the hitting time, S(t) = P(T > t) and R_t = S(t) + S(t+1) + ..., so R_0 = M.
1. R_t = S(t) · E[T - t | T > t] ≤ M S(t), because wherever the walk is at time t, the expected remaining time is at most M.
2. The first of k independent walks needs on average the sum of S(t)^k. By step 1 this is at least M^{-(k-1)} times the sum of (R_t - R_{t+1}) R_t^{k-1}, and that sum is at least the integral of r^{k-1} from 0 to M, which is M^k/k. So the average is at least M/k.

For the sharp form put c = 1/(M^k - (M-1)^k) and V(R) = c R^k. The function x^k + c(R-x)^k is convex in x, equals V(R) at x = R/M, and does not fall after that point, since M^k - (M-1)^k ≥ (M-1)^{k-1}. With step 1 this gives S(t)^k ≥ V(R_t) - V(R_{t+1}). Add up over t: at least V(M).

**The idea is not new, its use here seems to be.** Step 1 says that T is "new better than used in expectation". For such life times the bound "the first of k fails on average no earlier than 1/k of the mean" is classical in reliability theory (Barlow and Proschan's book of 1975 is the place to look). An expert may call the result an exercise.

*A related question answered.* D. Ivašković, A. Kosowski, D. Pająk, T. Sauerwald (STACS 2017) ask whether the speed-up between two given places is at most k. Yes if the start is a farthest one for that target; no in general: on a path with 4 edges, starting next to the target, two walks are 2.80 times faster.

## 2. Two walkers on a circle
The same STACS paper: "simulations indicate that the speed-up may be very close to 2" for two walks visiting every point of a cycle. **It tends to exactly 2.** Reverse the first walk and join the second to it: this is one walk of double length. So for one walk with cover time τ, two walks from the same place need the time τ/2, rounded up. This holds on every network that looks the same from every point. Exact values for circles of 3, 4, 5 points: one walk 3, 6, 10; two walks 5/3, 10/3, 26/5. The trick is elementary and may be folklore.

## 3. The worst starting places (half an answer)
Open Problem 6.1 of the 2009 paper asks whether the slowest start for visiting a whole graph is always "everybody at one place". **With weighted edges, no:** a circle of 5 points with one edge of weight 5 and the others 1, two walkers. From the two ends of the heavy edge they need 634499/64974 = 9.76543 steps on average; from the worst common place 1108586056507/113584254784 = 9.76003. For ordinary graphs it is open: it holds for two walkers on all connected graphs with 3 to 8 points (rounded arithmetic).

**Checks.** `check.py` (written from the definitions, exact fractions): 98 random directed weighted chains for part 1, the circles of part 2, both numbers of part 3. The finder's own programs are in `second-programs/`.

**Newness.** Web searches found no earlier proof or answer. The register of deposited papers has hardly been searched yet. Not peer reviewed.
