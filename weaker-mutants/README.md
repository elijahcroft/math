# Quiet places are not always the better start

**In plain words.** A mutant appears somewhere in a network of individuals. At each step one individual has a child, fitter ones more often, and the child replaces a neighbour. Some places are "hot": whoever sits there is replaced often. Others are "cold". Compare two ways to pick the place of the first mutant:
- **random start:** every place is equally likely;
- **temperature start:** hot places are more likely, in proportion to how often they are replaced (this is where new mutants really appear when mutations happen at birth).

Hot places are dangerous, so a random start should give the mutant the better chance to take over. For fitter mutants (r > 1) that is a theorem for every network: T. Correia, 16 December 2026 ([DOI 10.5281/zenodo.25288342](https://doi.org/10.5281/zenodo.25288342)). For equal fitness it was known (Allen and co-authors 2015). **What about weaker mutants (r < 1)?**

**Result: the rule fails.**
- **For every fitness below 1 there is a network where the temperature start is better**, even one whose connections are the same in both directions.
- **Four places are enough** for very weak mutants, and three are never enough, for any fitness.
- For one fixed network with unequal temperatures the rule does hold as long as the fitness is close enough to 1. How close depends on the network.

**Smallest example** (fitness 1/10000). Places a, a', b, c. Children of a and of a' always go to b. Children of b go to c with chance 1/100 and otherwise replace their parent. Children of c go to a and to a' with chance 1/300 each and otherwise replace their parent. The average chance of taking over is 1.0965e-11 from a random start and 1.0987e-11 from a temperature start. In this network the rule fails exactly for fitness below 0.00032.

**Example with half the normal fitness** (r = 1/2): a one-way ring with 9 places, one of them doubled. Random start 0.00207006, temperature start 0.00207088.

**How big is the effect?** Small in every example we have (0.2 percent in the first, 0.04 percent in the second). The point is that the rule cannot be proved for all fitnesses, because it is false.

## Checks
- **Main results checked by computer in full** ([lean](lean), Lean 4 with Mathlib), starting from one step of the process: for every fitness below 1 there is a network where the temperature start is strictly better; the four-place example for every fitness up to 3/10000, and the opposite from 33/100000 on; for equal fitness the random start is never worse. A second AI model read the statements and repeated the whole check from a clean copy. Not in Lean: the examples with 5 and 9 places, networks whose connections are the same in both directions, and "three places are never enough".
- Two agents worked separately. One found the counterexample; the other found no failure in 595 networks and guessed "true". The smallest networks fail only for very weak mutants, which random tests miss.
- `check.py`, a second reader's own program: the same exact fractions for 4 and 5 places; the 9-place ring in floating point; three places never fail in 93,601 random exact cases; the two-way example with 71 places by simulation (5.35 with standard error 0.31, where any positive value means failure for very weak mutants).
- The reader went through the proofs line by line and found no error. The proof for three places relies on a computer check of about 19,800 coefficients that only the finder has run.
- `programs`: the finder's.

Found by Claude Opus 5.6, checked by another Claude Opus 5.6. Proofs: [proofs.md](proofs.md).

**Newness (23 December 2026).** Nothing on r < 1 found in the register of deposited papers or in web searches. The field is moving fast: at least six papers on this process were deposited in December 2026 (Correia; Q. Peng and P. Wu; S. Kang). Of these only the abstracts were read, so Correia's full text may already say something about r < 1. It must be read first. Not peer reviewed.
