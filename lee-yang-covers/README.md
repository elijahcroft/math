# First Lee-Yang zeros under covers: two partial results

**Background.** The Ising model describes tiny magnets on the vertices of a graph. Its first Lee-Yang zero t_G measures how close the system is to a phase transition. A cover H of a graph G looks like G near every vertex but may be larger, like unrolling a ring into a ring of twice the length.

**Conjecture 1** (Y. Watanabe, arXiv:2612.02542, December 2026). t_H <= t_G for every finite cover, with equality only for trivial covers (separate copies of G). The paper proves it for graphs with few cycles and some other families, and says that the wheel with 6 spokes is not covered.

**Conjecture 12.1** of the same paper is a sharper statement for two-sheeted covers.

## Results ([full proof](proof.md))
- **Theorem A / Corollary 7.** Conjecture 1 is true for every graph with a vertex v such that, after removing v, every connected piece has at most one cycle. This includes all wheels; those with 6 or more spokes are not in the paper (but see Badalov below). It holds for all couplings, all covers and all directions of the field.
- **Theorem B.** Conjecture 12.1 is true for every connected two-sheeted cover of a graph without two disjoint cycles that the cover unrolls.

Both use lemmas from the paper, which is a preprint. We compared the statements with the paper but did not prove them again. In general the two conjectures stay open. The method cannot give all of Conjecture 1: its key inequality fails for some other graphs, where the conjecture itself still held in our tests.

## Status
- **Newness: unclear, others are close.** The paper itself has the case where only trees remain after removing v, small graphs (so wheels with up to 5 spokes) and all two-sheeted covers for Conjecture 1. Found in the register of deposited papers on 23 December 2026, abstracts only:
  - Elias Badalov, "First Lee-Yang zeros in finite covers of wheel graphs", 4 December 2026, [DOI 10.6084/m9.figshare.35214406](https://doi.org/10.6084/m9.figshare.35214406): a strict comparison "for the stated finite covers of wheel graphs". Which wheels and covers is not said there. **So the case of wheels is not claimed as new here.**
  - Tony Newton, "Exact Lee-Yang Zero Counts in Double Covers", 13 December 2026, [DOI 10.5281/zenodo.25167431](https://doi.org/10.5281/zenodo.25167431): the same class of two-sheeted covers as Theorem B, with another conclusion (how many zeros the cover has). It must be read next to Theorem B.
  - Related: X. Cao and W. Xiao ([10.5281/zenodo.25270016](https://doi.org/10.5281/zenodo.25270016), random covers), Z. He ([10.5281/zenodo.25065617](https://doi.org/10.5281/zenodo.25065617), Remark 12.4), and S. Schubr and E. Badalov on three-sheeted covers of K_{3,4}.
  - For Theorem A beyond wheels (one-cycle pieces after removing a vertex) nothing earlier was seen.
  Others have posted further special cases: the cube, the Wagner graph and some small triangle-free graphs ([physics-commons issue 2077](https://github.com/OpenRSI-Foundation/physics-commons/issues/2077)) and K_{3,4} (Kazeshima/solved-problems). Several Zenodo papers on the topic were seen only as search summaries.
- **Checked:** the proof idea is from one AI agent (Claude Opus). A second one (Claude Fable) wrote out the proof, filled three gaps and tested it numerically on about 5,400 covers. A third pass (Claude Opus) followed the written proof. `python check.py` (needs numpy) is a small separate test in floating point.
- Not peer reviewed.
