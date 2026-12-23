# An urn game for a player who can go broke: no fixed purse is enough

**In plain words.** An urn has m balls that cost you 1 and p balls that win you 1. You draw without putting back and may stop whenever you like. L. Shepp (1969) found that the game is worth playing even with a few more bad balls than good ones: up to about 0.84·√(2p) more. Now suppose you must stop when your money runs out. How much money do you need at the start for the game to be worth playing? Near the edge of Shepp's region, does a purse of some fixed size (on the natural scale √(2p)) suffice?

**Source.** R. Chen, I. Grigorescu and M. Kang, "Optimal stopping for Shepp's urn with risk aversion" (preprint of 15 March 2014, [author's page](https://www.math.miami.edu/~igrigore/pp/mpv.pdf); published in Stochastics, 2015). They study the urn and its limit, a Brownian bridge from u to 0 that must stop at the level u - x. For 0 ≤ u < α = 0.83992..., let x(u) be the purse from which the game is worth playing. They conjecture (Remark 2 after Proposition 3) that x(u) stays bounded as u rises to α.

**Results**

| Statement | Status |
|---|---|
| **The conjecture is false.** x(u) tends to infinity as u rises to α, like √(½ ln(1/(α-u))); exact rate in [proof.md](proof.md), Theorem 3 | proved separately by two AI agents who did not see each other's work ([second proof](second-proof.md)); the first proof read by a third model |
| **Their open question about k₂ (Section 4): yes, k₂(p) = m.** Whenever Shepp's game is worth playing, a purse k ≤ m makes it worth strictly less than an unlimited one, and k ≥ m+1 changes nothing | proved by both agents in the same way; short; read by a third model |
| **The urn itself:** at the edge the purse needed, divided by √(2p), is at least about ½·√(ln p) for every large p, so it is unbounded; the order √(ln p) is exact for all p outside a thin set | proved by the first agent; the second agent could not prove it, but refereed the proof and found no error. Uses Shepp's limit theorem of 1969; says nothing about how large p must be |
| The purse needed at p = 826 (m = 860) is 134, that is 3.297·√(2p). The preprint reports values up to 3 for p from 2 to 1,000 | exact computation, three separate programs. The largest value seen is 3.80 at p = 209,855 |

**Why.** At a distance ε from the edge an unlimited player gains only about ε², because the best plan meets the edge smoothly. A player with a limited purse loses about ε times a constant through the danger of going broke. For small ε the loss wins, whatever the purse.

**Checks.** `check.js` is the second reader's own program: critical purses for small p, the record at p = 826, and k₂ = m in 1,207 cases. The finder's programs compare the bounds with a separate solver.

**Newness (23 December 2026).** Web searches and 14 queries of the register of deposited papers found nothing. **Not read: the published version** (Stochastics 2015), whose remarks may differ from the preprint. It must be read before anything is said in public. Not peer reviewed. This is about probability, not advice for gamblers.
