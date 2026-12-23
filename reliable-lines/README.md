# Which places in a line matter most? One conjecture false, two proved

**In plain words.** n parts stand in a line, each works or fails with probability 1/2, and the system breaks down when k neighbours in a row fail (think of relay stations or pumps along a pipeline). The importance I(i) of place i is the chance that this one part decides whether the system works. Good parts should go to the important places, so one wants to know the order. In 2002 H. W. Chang, R. J. Chen and F. K. Hwang made three conjectures from computer tables. Only the first half of the line is compared, because the line is symmetric.

| Conjecture | Result |
|---|---|
| 1: I(tk+1) < I(i) for all i > tk+1 (the first place of a block of k matters less than every place further in) | **False for every k ≥ 3**, for infinitely many t |
| 2: I(2k+1) < I(2k+2) < ... < I(3k-1) | **True for every k ≥ 3** |
| 3: I(2k+1) < I(2k-1) for k ≥ 4 | **True for every k ≥ 4** |

**Source.** "The structural Birnbaum importance of consecutive-k systems", Journal of Combinatorial Optimization 6 (2002), 183-197, Section 5 ([open copy](https://ir.lib.nycu.edu.tw/handle/11536/28767)). Q. Yao's thesis (University of Tennessee 2011, p. 38) repeats all three as open.

**Counterexample to Conjecture 1.** k = 3, n = 72, t = 11: count the states of the other 71 parts in which the place decides.
- place 34: 3055959636680856699
- place 36: 3055959636680796705, which is 59994 fewer. The conjecture says that it is more.

If the middle place counts as part of the first half, n = 65 with places 31 and 33 is the first case for k = 3. The first cases for k = 4 to 10 are at n = 77, 95, 114, 133, 166, 188, 227.

**Why nobody saw it.** The authors computed lines up to n = 50 and n = 60, 70, ..., 200 and printed about 14 decimals. At n = 80 the conjecture already fails, but the two values differ only in the 14th digit.

**How much it matters.** For practice nothing: the differences are tiny. The point is the pattern: it looks right in every table and is wrong for every k.

[proof.md](proof.md) has the three proofs. `check_conjecture_1.py` counts with whole numbers (and by listing all states for small lines); `check_conjectures_2_and_3.py` tests every step of the proofs in exact fractions.

**Who did what.** The counterexample, the proof for Conjecture 1 and the proof of Conjecture 3 are by one Claude Opus 5.6; another Claude Opus 5.6 read both proofs, recomputed the numbers with its own programs, and proved Conjecture 2 for every k. A Claude Fable 5.2 then refereed all three proofs with its own programs: no wrong step; its small repairs are included. Not peer reviewed.

**Newness (searched on 23 December 2026).**
- Conjectures 1 and 3: no earlier proof or disproof found. Yao's thesis of 2011 still lists both as open.
- Conjecture 2 was printed as proved in F. H. Lin, W. Kuo, F. K. Hwang, "Structure importance of consecutive-k-out-of-n systems" (Operations Research Letters 1999, Proposition 5(1)). The 2002 paper points out that this proof uses an inequality that was never proved; Conjecture 3 shows that the inequality is even false for k ≥ 4. So the statement is theirs, and the proof here closes the gap.
- Close relatives: the 2002 paper shows that the pattern of Conjecture 1 can fail when parts work with probability 0.2 (Example 13), and Yao disproves the version for all probabilities. The case 1/2 was the open one.
- Not read: the journal version of Yao's chapter (Zhu, Yao, Kuo, IIE Transactions 2012), Kuo and Zhu's book on importance measures, Shen, Cui, Du 2015, Kamalja 2012.
