# 4. Numbered networks: differences can need more values than sums

**The question.** Give every point of a network its own whole number. On each connection write the *sum* of its two numbers and count how many different sums appear. Then do the same with *differences*. You may choose the best numbering for each. Can differences ever need more values than sums?

**What was believed.** J. Haslegrave (2023) conjectured no: "Every graph G satisfies dif(G) ≤ sum(G)." It was known for networks without odd loops.

**What breaks it.** A network with 86 points and 139 connections, saved in [graph86.json](../sums-and-differences/programs/graph86.json). **4** different sums are enough, but 4 different differences are not. The same happens for every larger number: for each k from 4 on there is a network that needs only k sums but at least k+1 differences.

**Why it works.** The points are placed on a grid so that only k sums can appear. One small piece with 7 points then forces the differences to repeat themselves so often that k of them cannot tell all the points apart once the network is large.

**See it yourself.** `python check_4_numbered_networks.py` (under a second). It checks the 86-point network and its 4 sums, and the final count of the proof for a larger network. It does *not* repeat the long search showing that 4 differences are never enough for the 86 points.

**Why it matters.** J. Harrington and co-authors first proposed an exact formula linking the two counts. When it turned out to be wrong, they proposed instead that the number of differences lies between half the number of sums and the number of sums. Haslegrave disproved the lower half and conjectured the upper half again. The upper half fails too.

**How sure are we?**
- **The general statement is checked completely by computer** in the proof language Lean 4.
- Also a one-page proof on paper.
- The 86-point example rests on a complete search by two separate programs, not on Lean.
- Earlier disproof: none found.
- Not peer reviewed.

**Paper.** PDF with the full proof, and all programs: [doi.org/10.5281/zenodo.25587615](https://doi.org/10.5281/zenodo.25587615)

**Source.** J. Haslegrave, "Sum index, difference index and exclusive sum number of graphs" (2023), Conjecture 5.3 in [arXiv:2104.06959](https://arxiv.org/abs/2104.06959). **Full details:** [sums-and-differences](../sums-and-differences)
