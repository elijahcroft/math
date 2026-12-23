# Where should a new type start? Two groups of sites

**In plain words.** A population lives on s + n sites in two groups. Offspring stay in the own group with chance p (first group) or q (second group) and otherwise move to the other one. One mutant appears. In which group does it have the better chance of taking over completely? Answer: in the first exactly when s(1-p) > n(1-q), and this does not depend on how fit the mutant is.

**Source.** B. Voorhees, R. Bergerud, "Simple graph models of information spread in finite populations", R. Soc. Open Sci. 2 (2015) 150028 ([open copy](https://pmc.ncbi.nlm.nih.gov/articles/PMC4453248/)), condition (6.7) and conjectures 6.2 and 6.3.

**Whose result is this? For fitter mutants (r > 1) it is not ours.** T. Correia (16 December 2026, [10.5281/zenodo.25288342](https://doi.org/10.5281/zenodo.25288342)) announces for every connected weighted graph and r > 1 that starting at a random site is never worse than starting at a site drawn in proportion to its "temperature", with equality only when all temperatures agree. For two groups this says (s(1-p) - n(1-q))(x_s - x_n) >= 0, which is the statement. For r = 1 the inequality is credited to Allen and co-authors (2015). We found the same general inequality with the same method a week later and claim nothing for it; Correia's text was read only as an abstract.
What may be left on our side: mutants that are *less* fit (r < 1), and the comparison from every state of the process (one more mutant here or there), not only from a single mutant.

## Proof
Birth-death process: a site is chosen in proportion to fitness (mutants r, residents 1) and its offspring replaces a neighbour. Inside the first group each edge has weight p/(s-1), from the first to the second (1-p)/n, back (1-q)/s, inside the second q/(n-1).

### 1c. Condition (6.7) decides, for every r
**Theorem.** Let 0 <= p,q < 1 and r > 0; x_s, x_n = fixation probability of one mutant in V_s, V_n. Then x_s - x_n has the sign of s(1-p) - n(1-q) (that is (6.7)).
Moreover f(i+1,j) - f(i,j+1) has that sign for all 0 <= i < s, 0 <= j < n, where f(i,j) is the fixation probability from i mutants in V_s and j in V_n.
(If q = 1 > p then x_n = 0 < x_s; likewise with the roles exchanged.)

*Notation.* P = p/(s-1), Q = q/(n-1), al = (1-p)/n, be = (1-q)/s (the terms with P, Q vanish if s = 1, n = 1). So (s-1)P + n al = 1, (n-1)Q + s be = 1, and s(1-p)-n(1-q) = sn(al-be).
U(i,j) = (s-i)(Pi+be j) + (n-j)(Qj+al i), total rate of gaining a mutant divided by r; D(i,j) = i(P(s-i)+be(n-j)) + j(Q(n-j)+al(s-i)), total rate of losing one.

1. *U - D = (al-be)(in-js)* (direct expansion). If al = be then U = D everywhere, the number of mutants is a Moran walk, and f depends on i+j only: equality case.
2. By symmetry let al > be > 0. For A = (i+1,j), B = (i,l), l = j+1, put E = U_A - U_B = i(al+be-2P) - j(al+be-2Q), Y = in - ls. From step 1,
   **U_A D_B - U_B D_A = (al-be) K, K = (s+n)U_B - E Y.**
3. *K > 0.* K is affine in (al,be) (P and Q are affine in them) on the polygon 0 <= be <= al <= 1/n, be <= 1/s, so vertices suffice. For s,n >= 2 write x = i/(s-1), w = 1-(l-1)/(n-1), d = x+w-1, N = s+n. Then
   0 <= x,w <= 1, d <= min(x,w), d <= xw, i = x(s-1), n-l = w(n-1), and Y = snd - xn - sw. Hence d <= 0 implies Y <= 0, and d > 0 implies Y <= d(sn-s-n) = d((s-1)(n-1)-1).
   - (0,0): E = -2d and K = N[x(1+(1-x)(s-1)) + w(1+(1-w)(n-1))] + 2dY. If d <= 0 both parts are >= 0, and not both 0 (the bracket is 0 only for x = w = 0, then 2dY = 2sn). If d > 0: 2d(xn+sw) <= 2dN <= N(x+w), so K >= 2snd^2 > 0.
   - (1/n,0): E = [i+(l-1)(n+1)/(n-1)]/n >= 0, U_B = (n-l)(l/(n-1)+i/n). If Y <= 0, K >= 0, with equality impossible (U_B = 0 forces l = n, then E > 0 > Y). If Y > 0 then l < n and Y < i(n-l) (as s >= i+1), and
     N i >= i^2, N n l > i(l-1)(n+1) give N U_B > E i(n-l) >= E Y (if E = 0 trivially).
   - (1/n,1/n), s <= n: E = (2(s-1)/n) d. If d <= 0, use the symmetry below. If d > 0: nU_B > xw(n-1)(s-1) >= d(n-1)(s-1), while nEY <= 2(s-1)d^2((s-1)(n-1)-1) and N(n-1) >= 2s(n-1) > 2(s-1)(n-1). So K > 0.
     *Symmetry for al = be.* Count residents instead of mutants: put i' = s-1-i, j' = n-1-j. Then U = D (step 1) and D(i,j) = U(s-i,n-j) give
     U_{A'} = U_B and U_{B'} = U_A, while Y' = -Y-N and d' = -d. So K' = U_{B'}(Y'+N) - U_{A'}Y' = -U_A Y + U_B(Y+N) = K, and the case d < 0 becomes the case d > 0.
     For d = 0 we have E = 0 and K = N U_B > 0, since B is neither empty nor full.
     (Corrected by the second reader. The finder had written "if d <= 0, K >= N U_B", which has the wrong sign: there E and Y are both <= 0.)
   - (1/n,1/s), s >= n: sn K/N = ni(s-i-1) + sl(n-l+1) > 0.
   - (1/s,1/s), s > n: as in the third case with s and n exchanged, using N > 2n.
   - s = 1 leaves only the vertices (1/n,0),(1/n,1/n), where i = 0; n = 1 leaves only (1,1/s),(1/s,1/s), where l = 1. The same formulas apply (E = 0 where x or w is undefined).
4. Let th_X = rU_X/(rU_X+D_X), the probability that the next change from X is a gain. By 2 and 3, th_A > th_B. f is strictly increasing in the set of mutants: give every edge x->y neutral arrows at rate min(1,r)w_xy
   and extra arrows at rate |r-1|w_xy used by the fitter type only; inclusion of mutant sets is preserved, and firing neutral arrows first along a spanning tree out of a vertex v of the difference gives a positive gap.
5. Let D(i,j) = f(i+1,j) - f(i,j+1). First-step analysis from A and B gives **D = C D + b** with entries of C >= 0: from (i,j) the coefficients are
   th_B*up_i(A)/U_A at (i+1,j), th_B*up_j(B)/U_B at (i,j+1), (1-th_B)*down_j(A)/D_A at (i,j-1), (1-th_B)*down_i(B)/D_B at (i-1,j);
   and b = (th_A-th_B)(mean f after a gain from A - mean f after a loss from A) > 0 by step 4.
6. *Path from the isothermal case.* Join the parameters to a point with al = be by a segment al(t) > be(t) for t > 0 (lower al to be if s >= 2; if s = 1 raise be to al = 1/n). All stays admissible, and C, b, D are continuous in t.
   At t = 0, th = r/(1+r) everywhere, so for the one-step operator J and any function h, D[Jh] = C D[h]. With h(i,j) = i, D[h] = 1 and J^k h tends to a harmonic function, which depends on i+j only, so C^k 1 -> 0.
   Hence I - C is invertible with nonnegative inverse >= I for small t, and D(t) >= b(t) > 0 for small t > 0.
   If some entry of D(t) were <= 0 later, take the first such t: D(t) >= 0 with a zero entry, but D = CD + b >= b > 0. Contradiction. So D > 0 at t = 1. QED

*Checks.* item1_exact.py (exact, all 2^N subsets, no lumping, N <= 5, r = 1/5,1,3/2,7): 132 parameter sets, all signs right. item1_check.js (node, BigInt, separate): 2814 sets with s,n <= 5, 25755 state pairs, f-order and U_A D_B - U_B D_A both have the right sign.
updown.py: identity of step 2 and K > 0 exact, 59816 cases; vertices also for all s,n <= 30 (750666 cases). item1_rest.py: isothermal case exactly Moran; recursion D = CD+b residual 1e-14.
Not true: that x_s >= Moran >= x_n for every r (fails often in fix_scan.py).

*Second reader's check* (`two-groups-programs/second_check.py`, own program, exact fractions): K > 0 at all corners for s, n <= 22 (221,375 cases) and the symmetry; signs of all 58,895 comparisons for 6,256 parameter sets with s, n <= 5 and r from 1/50 to 30, all right.

For r < 1 the general inequality held in all 7,628 random graphs with 3 or 4 sites (exact) and in 1,500 with up to 6 (floating point). **It is false nevertheless:** for every r < 1 some graph violates it, see [weaker-mutants](../weaker-mutants). For two groups it stays true, as proved above.

## The two conjectures
### 1a. Conjecture 6.2
Printed: h(s,s) = s(s-1)(2-p-q)/((1-q)(s-1+p)), h(n,n) = n(n-1)(2-p-q)/((1-p)(n-1+q)),
h(s,n) = [(n-1)(2n-1)-(n-1)^2 p-n(n-2)q]/((1-p)(**s**-1+q)), h(n,s) = [(s-1)(2s-1)-(s-1)^2 q-s(s-2)p]/((1-q)(**n**-1+p)).

*Truth (s,n >= 2, p,q < 1).* Fix a target t in V_n; let a, b be the expected times from V_s and from the other vertices of V_n. Then
a = 1 + p a + (1-p)(n-1)/n b and b = 1 + (1-q) a + q(n-2)/(n-1) b. The first gives a = 1/(1-p) + (n-1)b/n. Substituting,
b (n-1+q)/(n(n-1)) = (2-p-q)/(1-p), which is the printed h(n,n); and
a = [n-1+q+(n-1)^2(2-p-q)]/((1-p)(n-1+q)) = [(n-1)(2n-1)-(n-1)^2 p-n(n-2)q]/((1-p)(**n**-1+q)).
Swapping the blocks gives h(s,s) and h(n,s) with denominator (1-q)(**s**-1+p). The numerators are positive, so the printed h(s,n), h(n,s) are right exactly when s = n.

*Counterexample to the printed text, by hand:* K_{2,3} (s=2, n=3, p=q=0): h(s,n) = 2*3-1 = 5, printed 10; h(n,s) = 2*2-1 = 3, printed 3/2.
*Program:* item1_formulas.py, exact, full matrix, 400 cases 2 <= s,n <= 5: h(s,s), h(n,n) 0 mismatches; printed h(s,n), h(n,s) wrong in all 300 cases with s != n; corrected ones 0 mismatches.
Side remark: (6.9) follows correctly, but its example for (3,4) should read q >= (1+5p)/(5+p), not (1+p)/(5+p).

### 1b. Conjecture 6.3
Let T = [[p,1-p],[1-q,q]]; its eigenvalues are 1 and p+q-1. W maps block indicators by T, so e^W does by e^T, and
e^T = e/(2-p-q) * [[1-q+(1-p)E, (1-p)(1-E)],[(1-q)(1-E), 1-p+(1-q)E]], E = e^{p+q-2}.
Hence the sum of all entries of e^W in block (s,s) is s(e^T)_{11}, and so on: these are exactly the four formulas (6.11).
So **(6.11) is true for block sums.** The paper calls V_ss, V_nn "the diagonal elements"; a single diagonal entry is
(1/s)(e^T)_{11} + (1-1/s)e^{-p/(s-1)}. Example (2,2), p=q=0: true entry (1+cosh 1)/2 = 1.2715, printed formula 2cosh 1 = 3.0862.
The equality line quoted by the authors for (3,4) fits block sums and not single entries, so block sums are what they computed.

*Trace.* W has eigenvalues 1, p+q-1, -p/(s-1) (s-1 times), -q/(n-1) (n-1 times), so Tr e^W = e + e^{p+q-1} + (s-1)e^{-p/(s-1)} + (n-1)e^{-q/(n-1)} = (6.12).
*Minimum.* For s,n >= 2 this is strictly convex in (p,q) (the last two terms already are). The gradient vanishes iff p+q-1 = -p/(s-1) = -q/(n-1), i.e.
p = (s-1)t, q = (n-1)t, t = 1/(n+s-1). This point is interior, so it is the unique minimum on [0,1]^2: (6.14) holds.
*Program:* item1_rest.py (floating point, errors below 1e-14).

Found by Claude Opus 5.6; the proof was read line by line by another Claude Opus 5.6. The part on the two conjectures was only looked through. Not peer reviewed.
