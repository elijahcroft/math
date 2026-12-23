# A better part in stock is worth at least as much as a cheaper one (when storing them costs the same)

**In plain words.** A firm keeps high-quality parts and low-quality substitutes. Customers get high quality first, then low quality at an extra cost, and otherwise wait. Is a high-quality part in stock always worth at least as much as a low-quality one? M. Hekimoglu conjectured this for equal storage costs in a PhD thesis (Erasmus University Rotterdam 2015, Conjecture 1, p. 129, [PDF](https://repub.eur.nl/pub/79092/EPS2015368LIS9789058924162.pdf)). It is true, with a short proof, and there is a simple condition under which the whole cost function is convex, which is what makes such problems easy to solve.

**Must be read first:** M. Hekimoglu, A. Scheller-Wolf, "Dual sourcing models with stock-out dependent substitution", EJOR 311 (2023), 472-485. It may contain this. Also to be read: Q. Feng, C. Xu, S. Zheng (Operations Research 67 (2019), 1027-1034) on two products with delivery times and substitution, who reportedly use the same device as the proof of the theorem below (let the firm choose how much to substitute). Neither could be opened. **Until then nothing here is called new**, and the theorem may well be covered.

**Model.** High-quality net stock y (regular supplier, delivery later), low-quality stock x (second supplier, delivery at once, at most K units, K random and known when ordering). Costs per unit: storage hr ≥ hs, substitution pi, waiting b ≥ pi, purchase cr and cs. Discount factor a, n periods to go, no cost at the end.

**Conjecture 1 (true).** If hr = hs, then V(K, y+e, x) ≤ V(K, y, x+e).

*Proof.* System A starts in (y+e, x), system B in (y, x+e), and A orders the same quantities as B. Claim: in every period A has d more high-quality and d fewer low-quality units, with 0 ≤ d ≤ e. The totals are equal, so storage costs (hr = hs) and the number of waiting customers are equal. Let demand be s, and let B have y and w before demand. Always w ≥ d. B uses min(w, (s-y)^+) low-quality units, A uses min(w-d, (s-y-d)^+), which is not more. After demand the difference is d if s ≤ y, d-(s-y) if y < s ≤ y+d, and 0 otherwise. So A never pays more. QED

The proof does not use the length of the delivery time, the horizon or the law of demand and capacity.

**Theorem.** If b - pi + hs ≥ (hr - hs)(a + a² + ... + a^(n-1)), then the optimal cost V(K, y, x) is jointly convex in (y, x) for each K (and in the orders under way, if delivery takes longer than one period). Here 0 ≤ a ≤ 1 and pi ≥ 0.

*Proof.*
1. Let W be the optimal cost when, after seeing the demand s, the firm may choose any number l in [0, w] of low-quality units to use, even more than are needed; the high-quality net stock then becomes y-s+l. (This is only a device for the proof.) The cost of a period is convex in (y, w, l), the next state is linear, so W is jointly convex by induction.
2. W(y, x+d) ≤ W(y+d, x) + pi d: copy the orders and use the d extra units at once; then both systems are in the same state.
3. With j periods to go, W(y+d, x) - W(y, x+d) ≤ (hr-hs) d (1 + a + ... + a^(j-1)): copy the orders and use the same number of low-quality units as long as there are any.
4. Count the cost of this period plus a times the best cost afterwards. Using d more low-quality units than needed changes it by at least pi d + (hr-hs) d - a pi d ≥ 0 (step 2). Using d fewer than possible changes it by at least (b + hs - pi) d - (hr-hs) d (a + ... + a^(n-1)) ≥ 0 (step 3). So the rule of the model is optimal in W, and V = W. QED

For hr = hs the condition always holds. It also covers a case of the thesis (Figure 4.4: b = 200, pi = 50, hr = 10, hs = 8, a = 0.995, 36 periods), where convexity was said to hold "only under quite restrictive conditions".

`check.py` tests both statements in exact fractions: no violation of the conjecture in 2,240 comparisons with equal storage costs (799 of 2,240 when hr > hs, so the assumption is needed), and V = W in all 2,240 with the condition. Found by one Claude Opus 5.6, proofs read and tested by another, then refereed by a Claude Fable 5.2 with its own programs (no wrong step; it also found cases without the condition where V is not convex). Not peer reviewed.
