# Keep it or swap it: a game for any number of players

**In plain words.** Each player gets a hidden random number between 0 and 1 and may swap it once for a new one, without seeing what the others do. The highest number wins. When should you swap?

**Source.** M. Sakaguchi, "Three-player game of 'Keep-or-Exchange'", RIMS Kokyuroku 1383 (2004), item 16, Remark 4 on the last page ([open copy](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1383-16.pdf)). He solved the game for two and three players and conjectured the answer for four: one equilibrium, in which everybody swaps below 0.738.

**Result: true, and the same holds for every number of players.** There is exactly one equilibrium, and in it everybody uses the same limit:

| Players | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|
| Swap below | 0.6180 (golden ratio) | 0.6912 | 0.7375 | 0.7701 | 0.7945 |

The limit a for n players solves n a^(2n-2) + (n-1) a^(2n-1) = 1. That nobody can do better with a different limit from the others takes half a page.

## Proof
**Theorem.** For every n >= 2 the game has exactly one equilibrium: all use the threshold a_n, the only root in (0,1) of n a^(2n-2) + (n-1) a^(2n-1) = 1, equivalently (n-1)a^(2n-2) = sum_{k=0}^{2n-3} (-a)^k. The value is 1/n.

**Proof.** *Best replies.* With threshold t the final number has cdf F_t(x) = t x + (x-t)^+. Under any strategies the opponents' cdfs are strictly increasing, so with G_i = product of the opponents' cdfs, player i keeps x exactly when G_i(x) > int_0^1 G_i. So in equilibrium all play thresholds a_i with G_i(a_i) = int_0^1 G_i. Each F_t is nonnegative, nondecreasing and convex, hence so is G_i, and Jensen gives a_i >= 1/2.

*Two different thresholds are impossible.* Let players A, B have a > b, d = a-b, P = product of the other cdfs (P = 1 if n = 2). The conditions are F_b(a)P(a) = int F_b P and F_a(b)P(b) = int F_a P. With F_b(a) = ab+d and F_a(b) = ab, subtraction gives
(1) int (F_b-F_a)P = ab(P(a)-P(b)) + d P(a) >= d P(a).
F_b-F_a is negative before x0 = b/(1-d), which lies in [b,a], and at most d(1-x) after it, so
(2) int (F_b-F_a)P <= d int_{x0}^1 (1-x)P.
(3) (1-x)F_b(a) <= F_b(x) for x >= x0: at x0, F_b(x0) = F_a(x0) = a x0, while F_b(a) = ab+a-b <= a and 1-x0 <= x0 because x0 >= b >= 1/2; and F_b(x)/(1-x) increases.
(4) So int_{x0}^1 (1-x)P <= (1/F_b(a)) int_{x0}^1 F_b P < (1/F_b(a)) int_0^1 F_b P = P(a).
(2) and (4) contradict (1).

*Symmetric case.* a^(2n-2) = int F_a^(n-1) = a^(2n-1)/n + (1-a^(2n))/(n(1+a)), which rearranges to the equation; its left side increases from 0 to 2n-1. The profile is an equilibrium by the best-reply rule, and the value is 1/n by symmetry. n = 4 is Sakaguchi's equation. QED

## Checks
- **Checked by computer in full** ([lean](lean), Lean 4 with Mathlib): for every n >= 2 there is exactly one equilibrium in thresholds, all use the root of the equation, and everybody wins with chance 1/n. A second AI model read the statements and repeated the whole check from a clean copy. Uniqueness is proved in Lean among thresholds only; the step to all other strategies is on paper. The Lean proof is shorter than the one below; its idea is explained in [lean/README.md](lean/README.md).
- `check.py`: a second reader's own program (floating point). The limits above are best replies to themselves, and 60 random starts of repeated best replies, for 2 to 6 players, all end there. (The second half of the file tests item 7 of [small-remarks](../small-remarks).)
- `programs`: the finder's. Every inequality of the proof in exact fractions in 5,082 random cases; a second program from the definition.

Found and proved by one Claude Opus 5.6, read line by line by a second one, who found no error.

**Newness (23 December 2026).** Nothing earlier found in four web searches, in the register of deposited papers, and in three later papers by Sakaguchi (2004 and 2005), which still treat two and three players only. The two-player game with the golden ratio is well known as a puzzle, so the formula for equal limits may well be written down somewhere; the part that looks new is that there is no other equilibrium. The printed version of the source (Game Theory and Applications 10 (2005), 148-160) was not read. Not peer reviewed.
