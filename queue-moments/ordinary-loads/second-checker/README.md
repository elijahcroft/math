# Referee report and second checking program for the two-server waiting-time counterexample

Written by Claude Fable, 23 December 2026, as a referee of the page one folder up. It read `cert2.py` and the other programs there only after its own program worked, and copied nothing from them.
Names: "the note" is that page. What this report calls Theorem D is the section "Why any approximate solution gives a proof", its Theorem E is Theorem F there, and its Theorem F is Theorem G there. Its Theorems A, B, C are in the main folder.
The saved certificates are packed in `certs.tar.xz`; unpack it here before running `recheck.py`.

Labels: **[proved]** argument checked on paper; **[exact]** decided by my program in integer arithmetic;
**[numerical]** floating point or simulation; **[not checked]**.

## Verdict

* **Job 1 (referee): no error found** in the certificate principle (Lemma 2, Theorem D, tail form, v-independence of R,
  edges, v = 0, the empty state, the passage to an interval of kappa, the weights r^(-2x)). A few remarks, none of which
  affects a result, are listed in section 1.
* **Job 2 (second program): the main claim is confirmed and extended.** My program proves in exact integer arithmetic
  that E[W_F] > E[W_D*] for F = {3: 3/8, 5: 9/16, 9: 1/16}, D* = {0: 1/64, 4: 27/32, 8: 9/64}, two servers, at **every
  load from 39.8% to 99.9%** (the note claims 40.5% to 98.6%). For 5 moments it proves the four pairs of Theorem F on
  0.1%-7.5%, 7%-12%, 11.5%-48% and 56%-95%. The stretch **48% to 56% for 5 moments is not confirmed by my program**
  (it did not fail there for a mathematical reason: my certificates were not sharp enough; see section 2.4).
* **Job 3 (three servers, four moments): only numerical.** Simulation says the conjecture also fails for 3 and 4 servers
  at ordinary loads (the same F against the same D*: +0.1% to +0.3% at loads 50% to 90%, 5 to 22 standard errors), while it
  holds for this pair at low load, as the light-traffic constant predicts. Nothing is proved for 3 servers.

## 1. Job 1: what I checked in the argument, and remarks

Checked and found correct **[proved]**:

1. **State space.** d = V_(1) - V_(2) stays in [0, B]: a job of size s sends (v, d) to (v+s, d-s) if s <= d and to
   (v+d, s-d) if s > d; both keep 0 <= d <= B. At s = d the two rules agree.
2. **Lemma 2.** L e^(theta w) = e^(theta w)(-2 theta + lambda(E e^(theta S) - 1)) while v > 0, w = d <= B on {v = 0}, a geometric
   number of attempts to empty. Gives a regenerative process with finite mean cycle and E_pi e^(theta w) < infinity. Fine.
3. **Theorem D.** E_pi[Lh] = 0 needs only: h continuous, piecewise polynomial along the flow lines, polynomial growth.
   The three kinds of points must be treated separately and are: v > 0 (derivative in v), v = 0 < d (derivative in d,
   no "+v"), and the empty state (no derivative). The empty state and the line v = 0 carry positive probability, so they
   cannot be dropped; cert2.py does include both (`edge`, `empty`). Times at which v or d is an integer have measure zero,
   except motion along an edge d = integer, where the v-derivative is that of the common edge polynomial. Fine.
4. **Form of h for v >= M.** I redid the algebra: the terms of R containing v are v(-2A + lambda A m_1 + 1) plus
   v(beta(d') - beta(d)), d' = |d - s|; they vanish exactly when A = 1/(2 - lambda m_1) and beta is even of period 1
   (sizes are integers). For v >= M all points reached by a jump also have v >= M, so R(v, d) = R(M, d). cert2.py asserts
   this exactly (`tail not v-independent`); my program asserts it too, in a different way (section 2.1).
5. **Interval of kappa.** With h~ = (2 kappa - m_1) h and C = (2 kappa - m_1) c one gets
   R~ = kappa(2 kappa - m_1) R = -kappa dh~ + sum w_s h~(after) - h~ + kappa((2 kappa - m_1) v - C) and
   (2 kappa - m_1) E[W] = C + E[R~]/kappa; the tail coefficient becomes kappa. Correct. cert2.py then uses
   min over kappa of (C_F - C_D) > (max(sup R~_D, 0) - min(inf R~_F, 0))/kappa_min, which is a valid sufficient condition.
6. **Weights.** 2v + d <= U (single server with the same input), U stationary has the law of sup_t X_t, Ville's inequality
   for the supermartingale r^(X_t) gives P(U >= y) <= r^(-y) when lambda(E r^S - 1) <= log r, and
   log r >= 2(r-1)/(r+1) for r >= 1. Hence P(v >= x) <= r^(-2x). cert2.py takes r for the largest lambda of the interval
   (correct: the condition is monotone in lambda) and bounds E[R^+] by (max over the near cells) + sum over far cells of
   (max R^+ on the cell) r^(-2i), which is valid.

Remarks (no error, but worth a sentence in the note):

* (a) The weights need lambda m_1 < 1 (load below 50%). cert2.py does not test this, but it cannot go wrong: for
  lambda m_1 >= 1 no r > 1 satisfies the rational condition (E r^S - 1 >= m_1 (r-1) > 2(r-1)/(r+1)), so r = 1 and no
  weight is used. The note could say so.
* (b) "beta even and of period 1" is sufficient, not necessary: for D* = {0, 4, 8} period 4 would do. The true linear
  term of the solution need not be 1-periodic in that case, so the tail form may be a poor fit for sizes with a common
  factor. This costs sharpness only.
* (c) The approach to the tail form is slow in v (in my runs the misfit at v = M falls by a factor of about 10 per 20-30
  units of v at 40-50% load), which is why large M is needed near 50% load, where the weights no longer help. This is
  the practical limit of the method, and the reason my program did not close 48%-56% for 5 moments.
* (d) For n = 5 the competing distributions F have an atom at 0. That is inside the class of the conjecture (the
  conjecture's own D* has an atom at 0 for even n), but remark (a) of section 1 of the note only discusses n = 4.
* (e) Theorem F is labelled "checked by one program only". With this report the rows listed in section 2.3 have a second,
  separately written exact check.

I did **not** audit verify.py / verify2.js beyond reading the head of verify.py, nor sections 2-4 of the note
(Theorems A, B, C, Lemma 1), except that I re-read step 5 of Theorem A (lower bound) and found it correct.

## 2. Job 2: my program

### 2.1 Method (what is the same and what is different)

Same principle (Theorem D with the kappa-normalisation). Everything else is my own:

* `solve.py` **[numerical, not trusted]** finds h~: tensor polynomials of degree P = 6 (or 4) on unit cells, equispaced
  nodes; collocation along the flow at Gauss points on every d-node line; the block system (a layer refers to the
  B + 1 layers above it) is solved by block elimination from the top layer down; the empty-state equation is imposed
  exactly, beta by least squares on the tail residual. (A first version that marched downward from the tail was unstable
  and is kept as `solve_old_unstable.py` for the record.)
* `gen.py` solves at 5 Chebyshev points of the kappa-interval and interpolates every nodal value by a polynomial of
  degree 4 in t (kappa = (k0n + dn t)/2^e, -1 <= t <= 1), rounded to multiples of 2^-44.
* `check.py` **[exact]** reads two certificates and uses only Python integers and Fractions:
  1. builds R~ on each cell and on each of its two triangles symbolically (Lagrange -> monomials, composition with
     (xi + eta, 1 - eta), derivative), as a polynomial in (xi, eta, t);
  2. bounds it in space by its Bernstein coefficients **on the triangle** (degree 2P; own conversion formula
     x^a y^b = sum (i)_a (j)_b (n-a-b)!/n! B_ij);
  3. bounds each Bernstein coefficient, a polynomial of degree 5 in t, by its **Chebyshev expansion**:
     a_0 -+ sum |a_m| (instead of Bernstein in kappa);
  4. treats the line v = 0 (univariate, derivative in d) and the empty state separately;
  5. checks v-independence in the tail by comparing the residual polynomials of the cells [M, M+1] and [M+1, M+2]:
     equal polynomials mean R(v, d) = R(v+1, d) on an interval, and for fixed d the tail residual is one polynomial in v,
     hence constant;
  6. proves min_t (C_F(t) - C_D(t)) + (inf R~_F - sup R~_D)/kappa > 0 by exact bisection in t;
  7. optionally uses the weights: E[R~] >= a_0 + sum_i min(0, a_i - a_(i-1)) r^(-2i), a_i = inf over i <= v <= i+1
     (Abel summation; a different formula from cert2.py), after checking lambda_max m_1 < 1 and the rational
     Lundberg condition exactly.
* `test_direct.py` **[exact]**: R~ evaluated straight from its definition (Fractions, tail formula written out again) at
  random rational points and t equals the value of the Bernstein form exactly: 80 interior points, the line v = 0 and
  the empty state, 0 mismatches.

### 2.2 First pair: F = {3, 5, 9} (3/8, 9/16, 1/16) against D* = {0, 4, 8} (1/64, 27/32, 9/64)  **[exact]**

Common moments 9/2, 45/2, 126, 792 (checked exactly in `pairs.py`).

**E[W_F] > E[W_D*] for every load in [0.398000, 0.999000]** (exact end points 98304/246995 and 786432/787219;
13 pieces, P = 6, M = 70 or 90, about 45 s each; `results.jsonl`, certificates in `certs/`):

| requested loads | M | weights r | min of C_F - C_D at mid (for scale) |
|---|---|---|---|
| 39.8%-40% | 70 | 2176/2000 | 3.4e-5 |
| 40%-40.5% | 70 | 2166/2000 | 1.2e-4 |
| 40.5%-42.5% | 70 | 2128/2000 | 4.2e-4 |
| 42.5%-45% | 70 | 2083/2000 | 9.7e-4 |
| 45%-50% | 90 | none | 1.8e-3 |
| 50%-60% | 70 | none | 3.3e-3 |
| 60%-70%, 70%-80%, 80%-90% | 70 | none | 4.5e-3, 4.7e-3, 3.8e-3 |
| 90%-95%, 95%-98.6% | 70 | none | 2.2e-3, 1.0e-3 |
| 98.6%-99.5%, 99.5%-99.9% | 70 | none | 3.1e-4, 9.9e-5 |

All 13 saved certificate pairs were verified a second time from the files alone (`recheck.py`, `run_recheck.txt`: 13 PROVED,
consecutive pieces overlap, exact end points 98304/246995 and 786432/787219). The first target (50% to 60%) is one piece. The sign changes at about 39.76% load [numerical]; below it
D* is larger, and my program proves D* > F on [37%, 39%] (control below).

Enclosures at single loads **[exact]** (`table.py`, M = 80), all inside the intervals of Theorem E of the note:

| load | E[W_F] | E[W_D*] |
|---|---|---|
| 50% | [0.876125, 0.876158] | [0.875612, 0.875613] |
| 60% | [1.457869, 1.457874] | [1.456511, 1.456512] |
| 70% | [2.461591, 2.461592] | [2.459106, 2.459107] |
| 80% | [4.511303, 4.511304] | [4.507426, 4.507428] |
| 90% | [10.731251, 10.731253] | [10.725750, 10.725752] |

### 2.3 Pairs for 5 moments (Theorem F)  **[exact]**

Here the first distribution is the lower principal representation D_* (conjectured to give the smallest wait) and the
program proves E[W_{D_*}] > E[W_F]. Common moments checked exactly in `pairs.py`.

| D_* | F | note claims | my program proves | pieces, P, M |
|---|---|---|---|---|
| {1: 40/259, 4: 30/37, 8: 9/259} | {0: 9/185, 3: 144/259, 5: 72/185, 10: 8/1295} | 0.1%-7.5% | **0.1%-7.5%** | 11, P 6, M 24, weights |
| {1: 8/63, 6: 11/14, 10: 11/126} | {0: 11/196, 4: 55/168, 7: 88/147, 12: 1/56} | 7%-12% | **7%-12%** | 3, P 6, M 26, weights |
| {1: 88/367, 8: 132/367, 11: 147/367} | {0: 196/1835, 3: 77/367, 10: 1232/1835, 15: 22/1835} | 11.5%-57% | **11.5%-48%** | 15 with P 4 (M 29-50) + 5 with P 6 (M 75, 130), weights; see 2.6 |
| {2: 27540/53209, 4: 21546/45023, 15: 2261/585299} | {0: 646/12279, 3: 11305/12279, 9: 323/12279, 21: 5/12279} | 56%-95% | **56%-95%** | 8 with P 4 + 1 with P 6, M 70 |

So for 5 moments my program confirms every load from 0.1% to 48% and from 56% to 95%.

### 2.4 What my program did not prove

* **5 moments, loads 48% to 56%** (third pair). Result of the attempts: see the last lines of `results.jsonl` and
  section 2.6. The pieces failed because the bounds on R~ were too wide (tail misfit with M = 130 and no useful weights
  near 50%), not because the inequality looked false: the mid-point value of C_first - C_second stays positive (about
  4e-3). The note used M = 160 to 280 there; I did not go that far (time and the memory limit).
* **4 moments, the three other pairs of Theorem F** (0.1%-6%, 5.5%-8.6%, 25%-42%): not run.
* Loads below 0.1%: not run (the note uses Theorem A there).

### 2.5 Controls  **[exact]** (`controls.py`, `run_controls.txt`)

| claim | truth | program |
|---|---|---|
| D* > F on [50%, 52%] | false | refused |
| F > D* on [37%, 39%] | false | refused |
| D* > F on [37%, 39%] | true | proved |
| F > D* on [39%, 40.5%] (sign changes inside) | false on part | refused |
| D* > F on [39%, 40.5%] | false on part | refused |
| {4: 1/2, 5: 1/2} > D* on [60%, 62%] (same mean, tiny variance) | false | refused |
| D* > {4, 5} on [60%, 62%] | true | proved |
| C of D* raised by 0.01 in the certificate | - | verdict unchanged; enclosure of E[W_D*] still contains the old one |
| C of F lowered by 0.01, claim D* > F | false | refused |
| one nodal value of F moved by 0.01; beta of F moved by 0.01 | - | bounds widen, nothing proved in either direction |

Also: a plain simulation for 2 servers at 50% load (3e8 arrivals, `sim3.js`) gives 0.87642 +- 0.00025 and
0.87583 +- 0.00026, difference 0.00060 +- 0.00010 [numerical]; the proved values are 0.87614 and 0.87561.

### 2.6 The attempts on the 48%-56% stretch (5 moments, third pair)

P = 6, M = 130 (`run_5c_ext.txt`, `run_5c_ext2.txt`): [43%, 45.5%] and [45.5%, 48%] PROVED (weights r close to 1);
[48%, 49.9%] (weights), [49.9%, 53%] and [53%, 56%] (no weights) NOT PROVED. In the three failures the residual of the
second distribution F = {0, 3, 10, 15} is bounded only by about -0.1..+0.06 (in units of R~), against a needed
3e-3 times kappa (about 0.02); the floating-point mid-point difference C_first - C_second is +3.9e-3, +3.5e-3, +3.0e-3,
so nothing suggests that the inequality is false there. It is simply not confirmed by me.

## 3. Job 3: three servers, four moments  **[numerical only]**

No certificate program exists for 3 servers (the state has three coordinates). I ran a plain simulation (`sim3.js`:
Kiefer-Wolfowitz workload vector, both size laws driven by the same arrival times and the same uniforms, 3e8 arrivals,
40 batches, first batch dropped; `run_sim.txt`). Pair F = {3, 5, 9}, D* = {0, 4, 8} unless stated.

| servers | load | E[W_F] - E[W_D*] | relative | standard errors |
|---|---|---|---|---|
| 3 | 20% | -0.000102 +- 0.000012 | -0.33% | -8.6 |
| 3 | 35% | -0.000082 +- 0.000031 | -0.05% | -2.6 |
| 3 | 50% | +0.00041 +- 0.00007 | +0.10% | +5.5 |
| 3 | 70% | +0.00296 +- 0.00025 | +0.21% | +12.0 |
| 3 | 70% (second run) | +0.00249 +- 0.00031 | +0.18% | +8.1 |
| 3 | 80% | +0.00425 +- 0.00072 | +0.15% | +5.9 |
| 3 | 90% | +0.0067 +- 0.0022 | +0.10% | +3.1 |
| 4 | 70% | +0.00173 +- 0.00016 | +0.18% | +11.1 |
| 3 | 70%, pair F = {7, 9, 26}, D* = {0, 8, 18} of the note | +0.00641 +- 0.00029 | +0.27% | +22.0 |

Reading: for 3 servers and 4 moments the conjecture (D* gives the largest wait) holds for this pair at low load, in
line with the light-traffic constant (J_3(F)/J_3(D*) - 1 = -0.97%, exact, `jk.py`), and **appears to fail from about
40-50% load upwards**, by the same order of magnitude as for 2 servers. The same for 4 servers at 70%. This is a
simulation result, not a proof; the 2-server run of the same program reproduces the proved 2-server values. I did not
search over other F, and did not try to turn this into a certificate.

## 4. Not checked

* verify.py and verify2.js of the note (single-load programs), and sections 2-4 of the note.
* That the conjecture is stated in the sources as the note says (I did not open the thesis or the technical report).
* Novelty: no search was made by me.
* My certificates for pair "4s" were produced before a small change in solve.py (the empty-state equation is now
  imposed exactly). This does not matter for the proof, which is what check.py decides on the saved certificates
  (`certs/`, re-checked by `recheck.py`), but a fresh run of gen.py gives slightly different certificates.

## 5. Files (all in this folder)

| file | purpose |
|---|---|
| `check.py` | the exact checker (integers and Fractions only) |
| `solve.py`, `gen.py` | floating-point search for certificates (not trusted) |
| `cover.py`, `auto.py` | drivers: one piece / adaptive sequence of pieces; verdicts in `results.jsonl`, `cov_*.jsonl` |
| `pairs.py` | the pairs, exact check of the common moments |
| `controls.py`, `test_direct.py`, `recheck.py`, `table.py`, `summary.py` | controls, self-test, re-verification of saved certificates, single loads, merged intervals |
| `sim3.js`, `jk.py` | simulation for k servers [numerical]; exact light-traffic constants |
| `certs/` | saved certificates of the first pair |
| `run_*.txt` | raw output |

To repeat the first target: `python cover.py 4s 6 70 1/2 3/5` (about 50 s, prints PROVED).
To re-verify the saved certificates without any floating point: `python recheck.py`.
