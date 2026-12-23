# Which neurons must be recorded together to work out how a circuit is wired?

**The question.** An experiment can record only some of the neurons at a time. After many sessions, some pairs of neurons have never been recorded together. Can the wiring still be worked out from the pooled recordings? For a standard linear model, Q. Simeon (arXiv:2603.18497v2, 21 December 2026) gives two
simple counting tests on the missing pairs:

1. *Count:* there are at least as many recorded numbers as unknowns.
2. *Cover:* the missing pairs are not concentrated on a small group of neurons.

Failing either test means the wiring cannot be determined (proved in the paper). **Conjecture 9** says the converse for 11 or more neurons: passing both is enough, and a formula built from the two counts gives the exact number of free directions. The paper proves this by computer for up to 10 neurons.

**Result: the conjecture is false**, with and without self-connections.

## The simplest picture: two recording sessions
Record **25 neurons** in two sessions of 15 neurons each, with 5 neurons in both. The tests say that this is enough. In fact 5 free directions remain (self-connections allowed). Sessions of 14 and 15 neurons with 5 in common, 24 neurons in all, already fail. Without self-connections two sessions of 20 neurons
with 6 in common fail (34 neurons).

## The smallest counterexample we know
Take **14 neurons**: two groups of 6 and 2 extra neurons. Two neurons of the same group are never recorded together (30 missing pairs); all other pairs are. Self-connections are allowed.

Both tests are passed. Still, a generic circuit of this kind can be changed continuously without changing any recorded number.

Without self-connections, a similar pattern with **18 neurons** and 57 missing pairs works.

**Why it happens.** For 14 neurons there are 91 equations for 90 unknowns, so the count looks safe. But at least 2 of the equations follow from the others. The paper's cover test finds such hidden repetitions only when they come from one group of neurons. Here they come from two different groups together.

**The error can be large.** Take two groups of 2k neurons, with every pair between the groups missing, and k neurons recorded with everybody. The formula says 0 free directions for k >= 5, but there are at least k(k-3)/2 (with self-connections). That grows like the square of the number of neurons.

The [full proof](proof.md) is one page of linear algebra (Theorem 1), with a second bound (Theorem 2) for the family.

## Status
- **Newness:** the conjecture is two days old. No proof or disproof found by 23 December 2026 on arXiv, the web, the author's own repository and the public collections of AI results that could be searched (several only in part).
- **Checked:** `python check.py` (needs numpy) confirms the counterexamples in two ways: with the paper's linear system modulo a prime, and directly from the definition in floating point. Recording one more pair in the 14-neuron pattern removes the problem.
- Found by an AI agent (Claude Opus), proof followed by hand and checked with separate programs by a second Claude Opus. **A Claude Fable agent disproved the conjecture separately**, without seeing this answer, with the two-session examples. Both proofs rest on the same idea.
- **Not settled:** whether 14 and 18 are the smallest sizes, and what the right formula is. The paper's theorems are not affected.
- Not peer reviewed.
