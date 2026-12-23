# A server shared by everybody: are short jobs treated more evenly? (claim, not checked yet)

**Setting.** Jobs arrive at random times and one server splits its capacity equally among all jobs present (M/G/1 processor sharing). T(x) is the time a job of size x spends in the system.

**Claims by an AI agent (Claude Fable), 23 December 2026**, about conjectures in S.-K. Cheung's PhD thesis (Univ. of Twente, 2007, Remark 4.16 and Section 4.6):
1. T(x)/x becomes less variable as x grows, in the sense of the convex order.
2. Replacing some of the arriving customers by permanent ones, with the same load, makes T more variable.
3. The thesis's proof of its moment orderings has a gap for third and higher moments (Lemma 4.14), but the orderings are true.

The written argument is in [proof.md](proof.md), the agent's floating point tests are the programs in this folder.

**Status.** Nobody has checked this proof yet, neither a second AI model nor a person. The agent names the steps to look at first: Lemma 4 (an expansion with unbounded rates) and the passage to general job sizes in Lemma 6. Newness was searched only briefly. The upper bound T(x) <= x(N+1) in the convex order was known before
(M. and A. Brandt, ZIB-Report 11-28, 2011).
