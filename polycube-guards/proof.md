<!-- written by one Claude Opus 5.6, 23 December 2026; only Section 1 (Theorem 1) has been read by a second model -->
# Proof part: guard cubes in polyhypercubes, every dimension

Notation. P is a face-connected set of m unit cubes of Z^d ("polycube"), m >= 2. n := 2d-1. "x touches y" means the closed
cubes x, y intersect (all coordinates of x-y are in {-1,0,1}); x touches itself. N[x] = x together with the cubes of P sharing a
face with x. T is always a spanning tree of the face-adjacency graph of P, rooted at r; T_v is the subtree at v; the *height* of v is
the height of T_v (a leaf has height 0). ±e, ±u, ... are unit vectors.

F_d(m) is the number in Pinciu's Conjecture 1. Its jumps (smallest m with F_d(m) = g) are
g = 1: 2; g = 2: 6; 3 <= g <= 2d: 3g+1; g = 2d+1: 3g+2 = 6d+5; 2d+2 <= g <= 4d-1: 3g+3; g = 4d: 3g+4 = 12d+4; period (g, m) -> (g+2d-1, m+6d-1).

## 0. Coverage facts

(R) If B is a box of cubes contained in P, x in P touches B, and c is a cube of B, then x covers all of c.
    (Take q in x ∩ B; B is convex, so every segment from q to a point of c lies in B, inside P.)
(F1) If x touches b, then x covers all of N[b]. (B = b ∪ c.)
(F2) x covers every cube at tree distance <= 2; on a path x,y,b,c it covers c unless b-y = y-x. (Then x does not touch b.)

Let γ(P) be the least number of cubes of P such that every cube of P is covered through rule (R) by one of them.
The true guard number is <= γ(P). All upper bounds below are bounds for γ. Rule (R) is monotone: adding cubes to P never destroys coverage.

**(A0)** γ(P) <= floor(m/3) for m >= 3 (this is Pinciu's Theorem 4a), and γ = 1 for m <= 5.
Proof. A tree on <= 5 vertices has a vertex within distance 2 of all others. For m >= 6 root T at a leaf, let c be a deepest vertex, b its parent,
h the parent of b. h covers T_h, |T_h| >= 3, and P\T_h is connected (or empty). With m' = m-|T_h|: if m' = 0 or m' >= 3 use induction;
if m' is 1 or 2 then γ <= 2 <= floor(m/3). ∎

**Definition.** X(g,e) = set of polycubes with |P| <= 3g+e and γ(P) >= g. By (A0) X(g,e) is empty for e <= -1, g >= 2.
**(M)** If X(g,e) is empty, so is X(g+1,e): cut T_h as above; P\T_h is in X(g,e).

**Cut rule (C).** Let P be in X(g,e), S = T_w with w != r covered by K cubes of P, and x := |S|-3K. Then P\S is in X(g-K, e-x).

**Lemma S.** If |P| = 6 and γ(P) = 2 then P is a *pair*: a path c1 b1 k1 k2 b2 c2 with b1,k1,k2,b2 in a straight line, and c1 not on that line, c2 not on that line.
We call k1,k2 its cores.
Proof. Root T at a leaf, h as in (A0). If |T_h| >= 4 at most 2 cubes remain, all within distance 2 of h, so γ = 1. Hence T_h is a path h b1 c1.
The rest is a tree on 3 vertices containing the parent z of h; if z is its middle, h covers everything. So it is a path z y l.
h covers all except possibly l; by (F2) y-z = z-h and l is not straight on (else rule R). z covers all except possibly c1; so b1-h = h-z and c1 is off the line. ∎

**Lemma P.** Let P contain a pair Q and a cube y that touches some cube of Q. Then y and one cube of Q cover Q. If in addition one extra leaf
hangs on k2 or b2 and y touches k2, then y and one cube of Q cover that leaf too.
Proof. By symmetry y touches k2, b2 or c2. Let e = k1-k2, so b1 = k2+2e, b2 = k2-e.
 - y touches k2, e-coordinate of y-k2 is <= 0: y touches b2 as well, so y covers N[k2] and N[b2]: k1,k2,b2,c2. The cube b1 covers b1,c1.
 - y touches k2, e-coordinate = 1: y touches b1, so y covers k1,k2,b2,b1,c1. The cube b2 covers c2.
 - y touches b2: covers k2,b2,c2; b1 covers k1,b1,c1.   - y touches c2: covers c2,b2; k1 covers k2,k1,b1,c1 (distance <= 2).
 An extra leaf on k2 lies in N[k2]; an extra leaf on b2 is covered by y in the first case and by b2 in the second. ∎
(Tested exhaustively by lemma_test.js in dimensions 2 to 5: 49776 placements, no failure.)

**Lemma K.** Let P be in X(g,e), e in {1,2}, g >= 2, S = T_w covered by K cubes, x = |S|-3K > e. Then
 (a) w != r;  (b) no K-set covering S contains a cube touching the parent v of w;  (c) if x >= e+2, no K-set covering S contains a cube touching w.
Proof. (a) If w = r then 3g+e >= |P| = 3K+x, so K < g. (b),(c) By (C) P' = P\S is in X(g-K, e-x), e-x <= -1, P' nonempty. This forces g-K = 1 (for g-K <= 0
the size bound is negative) and |P'| <= 3+e-x, that is <= 2, and <= 1 if x >= e+2. A cube touching v covers N[v], which contains P' if |P'| <= 2; a cube
touching w covers N[w], which contains v. So γ(P) <= K = g-1, a contradiction. ∎

## 1. Theorem 1: m = 3g needs at most g-1 guards when g >= 3

**(A1)** X(g,0) is empty for g >= 3, in every dimension d >= 2.
Proof. By (M) take g = 3, |P| = 9 (smaller P are excluded by A0). Cut T_h: |T_h| >= 3 and P\T_h is in X(2, 3-|T_h|), so |T_h| = 3 and, by Lemma S, P\T_h is a pair Q.
h shares a face with a cube of Q, so by Lemma P the cube h and one cube of Q cover Q, and h covers T_h. So γ(P) <= 2. ∎

**Theorem 1.** For every d >= 2 the upper bound of Conjecture 1 holds for all 2 <= m <= 6d+3; the value there is floor((m-1)/3) for m >= 9.
Proof. If γ(P) = g > F_d(m) then g <= 2d+1 and m < 3g+1 for 3 <= g <= 2d, or g = 2d+1 and m <= 6d+3 = 3g. Both contradict A1 (g = 2: m < 6, A0). ∎

## 2. Theorem 2: d >= 3 and m <= 12d+2

From here d >= 3, so n >= 5.

**Hubs.** z != r of height 3 with p >= 2 children h_i = z+e_i of height 2, each with T_{h_i} a path h_i b_i c_i (a *leg* in direction e_i).
The cubes h_1..h_p cover T_z: all of T_z off the legs is within distance 1 of some neighbour y = z+s of z, and h_i touches y unless e_i = -s, which fails for at most one i.
If T_z is only z and its p legs, |T_z| - 3p = 1. A leg is *straight* if b_i = z+2e_i, otherwise *bent*: b_i = z+e_i+f with f ⟂ e_i; then z touches b_i and covers the leg.
**(H)** If T_z cannot be covered by p-1 cubes then at most one leg is bent, and if (e,f) is a bent leg the others have directions in {-e,-f}; so p <= 3 if there is a bent leg.
 (Two bent legs: use z for both. One bent leg and a direction e_i not in {-e,-f}: h_i touches z+e+f, hence covers the bent leg.)
**(H')** Let w = z+u be the parent of z. h_i touches w unless e_i = -u. h_i touches w+s (s != u) unless e_i is -u or -s. So for p >= 3 some h_i touches w+s, for every s != u.

**Claim B.** X(2d+1, 1) is empty.   **Claim B'.** The members of X(2d,1) are exactly the hubs with all 2d legs (6d+1 cubes), all legs straight.
**Claim C.** X(2d+2, 2) is empty.

**Theorem 2.** For d >= 3 the upper bound of Conjecture 1 holds for all 2 <= m <= 12d+2. (Suppose γ(P) = g > F_d(m). By the table of jumps:
g <= 2d gives m <= 3g, contradiction to A0/A1; g = 2d+1 gives m <= 3g+1, contradiction to B; 2d+2 <= g <= 4d-1 gives m <= 3g+2, contradiction to C with (M);
g >= 4d and m <= 12d+2 <= 3g+2, same.)

### Vertices of height 2, 3, 4 when no hub is involved
Let P be in X(g,e) with (g,e) one of (2d+1,1), (2d,1), (2d+2,2).

*Step 1.* Height 2. w = h covers T_h. If h = r then γ = 1. Otherwise P\T_h is in X(g-1, e-x), x = |T_h|-3 >= 0, which is empty for x >= 1:
for e = 1 by A1, for (2d+2,2) by A1 and B. So T_h is a path of 3 cubes for every h of height 2.

*Step 2.* Height 3 with exactly one child h = z+e of height 2. No single cube covers T_z (if z = r, γ = 1; else |T_z| >= 4 and x >= 1, same contradiction).
h covers T_z except possibly leaves l of the child y = z-e; z covers T_z except possibly c. Hence y has a leaf l off the line, b = h+e, and c is off the line:
T_z contains a pair with cores h, z, and {h,z} covers T_z. With E := |T_z|-6 extra cubes, P\T_z is in X(g-2, e-E) (z = r is impossible since γ <= 2). So E = 0 if e = 1, and E <= 1 if e = 2
(A1; g-2 >= 3). An extra cube is a leaf on z or on y. We call such a T_z a *pair child*, z its core. ±e are both used, so the parent w = z+u has u ⟂ e, and w touches both h and y.

*Step 3.* Height 4, w with t >= 1 pair children z_i = w+s_i, ℓ legs h'_j = w+v_j, no hub children, and q further cubes (small children of height <= 1 with their leaves, and the extras).
|T_w| = 1+6t+3ℓ+q.
 (3a) Some guard of another piece touches a core z_i: this happens if two s_i, s_j are not opposite, or some v_j != -s_i. Then T_w falls to a contradiction:
   take the h'_j, the cores of the other pairs, that touching cube, and one cube for the pair i (Lemma P): K = 2t+ℓ-1 cubes, x = 4+q >= e+2, and one of them touches w.
   They cover T_w except possibly leaves of one small child w+s that none of them touches (all the used cubes w+v touch w+s unless s = -v). In that case add w, which covers everything within distance 2:
   x = 1+q >= 3 > e because q >= 2, and w touches the parent of w. Lemma K gives a contradiction in both cases (also if w = r).
 (3b) Otherwise one of: III_a: t = 1, ℓ = 0, guards {h_1, w}, K = 2 (w touches y_1, so it covers N[y_1], and everything within distance 2);
   III_b: t = 2, s_2 = -s_1, ℓ = 0, K = 4 (both cores of both pairs); III_c: t = 1 and one leg in direction -s_1, K = 3 (both cores and h').
   In III_b, III_c a small child w+s has s ⟂ s_1 and is touched by z_1. So x = 1+q in all cases.

**Proof of B.** g = 2d+1, e = 1. The tree has height >= 3 (else γ <= 1). If a vertex z of height 3 has p >= 2 children of height 2: the h_i cover T_z, x = 1+q.
z = r gives γ <= p <= 2d < g. Else p <= n and P\T_z is in X(g-p, -q) with g-p >= 2, so q = 0 and g-p = 2, p = n, and P\T_z is a pair (Lemma S). Some h_i touches w (H'),
so by Lemma P γ(P) <= p+1 = 2d. Contradiction. So every vertex of height 3 has one child of height 2; r has height >= 4 by Step 2; a vertex w of height 4 is of type III.
w = r gives γ <= 4 < g. Else P\T_w is in X(g-K, -q), g-K >= 2d-3 >= 3: empty. ∎

**Proof of B'.** g = 2d, e = 1. p >= 2: z = r gives p = 2d and, by size, q = 0. z != r: P\T_z in X(2d-p, -q), so q = 0 or 2d-p = 1; 2d-p >= 3 is impossible.
2d-p = 2: a pair, and Lemma P gives γ <= p+1 < g. 2d-p = 1: p = n, |P\T_z| <= 3-q, and N[w] is covered by some h_i; so P\T_z must be a path w,v1,v2 of 3 cubes, q = 0,
which makes P the hub z with 2d legs. If all height-3 vertices have one child of height 2: type III; w = r gives γ <= 4 < 2d; else P\T_w in X(2d-K,-q) forces 2d-K = 2, i.e. d = 3, K = 4, III_b,
and P\T_w is a pair containing the parent v = w+t0, t0 ⟂ s_1; z_1 touches v, Lemma P saves a cube: contradiction. The legs are straight by (H), as p = 2d >= 6. ∎

**Proof of C.** g = 2d+2 = n+3, e = 2, P in X(g,2).

*C1. Hubs.* Let z have height 3 and p >= 2 children of height 2; x = 1+q for the cubes h_i.
 z = r: γ <= 2d < g. So p <= n. q >= 2: Lemma K(b) with (H') (some h_i touches w). q = 1: P\T_z in X(g-p,0), so g-p <= 2, p >= n+1: impossible. So q = 0.
 If p-1 cubes cover T_z as in (H) then x = 4; the covers used there contain z or some h_i, which touch z: contradiction by Lemma K(c) for S = T_z. So the conclusions of (H) hold.
 p = 2 is impossible: P\T_z is in X(2d,1), a hub with centre z* and 2d straight legs h*_f = z*+f, b*_f, c*_f (Claim B'). Some h_i touches w. w = z* is impossible (no free side).
 w = b*_f or c*_f: N[w] is covered, the leg f needs no guard of its own (h*_f is within distance 2 of the other h*). w = h*_f: z = z*+f+s with s ⟂ f; the leg directions of z are != -s; choose e_i != -f.
 h_i = z*+f+s+e_i touches b* := z*+2e_i because f+s-e_i has entries in {-1,0,1} for e_i not in {-f,-s}; so h_i covers the leg e_i of z*. In all cases γ(P) <= 2+2d-1 < g.
 So every hub has 3 <= p <= n, and by (H') some h_i touches w+s for each s != u.

*C2. Height 4, w with a >= 1 hub children* z_j = w-u_j, t pair children, ℓ legs, q further cubes. Take all hub legs' h's, the h'_j, and two cubes per pair; if everything is covered x = 1+a+q.
 (i) a pair child z' = w+s' with s' != u_j for some j: a cube h_i of that hub touches z', Lemma P saves one cube; x >= 5, touching w. If a small child is uncovered add w: q >= 2, x >= 4. Lemma K.
 (ii) So a pair child sits opposite the only hub: a = 1, t = 1, z' = w+u. A leg at w has direction != ±u and touches z': saves one, x >= 5, contradiction. So ℓ = 0, K = p+2, x = 2+q.
   z' touches v = w+t0 (t0 ⟂ u) and every small child. q >= 1: Lemma K(b). q = 0: P\T_w in X(g-p-2, 0), g-p-2 in {1,2}. (w = r: γ <= n+2 < g.) If it is 2, P\T_w is a pair touched by z': saves one. If it is 1,
   |P\T_w| <= 3 and v covers it (N[v] is covered and otherwise it is a path starting at v); use v as its guard: v touches z', so the pair needs only one more cube: γ <= p+2 <= n+2 < g.
 (iii) a >= 2, t = 0: small children are covered (H'), x >= 3, and some h_i touches v (t0 differs from -u_j; it equals at most one u_j). Lemma K(b).
 (iv) a = 1, t = 0, everything covered by the p+ℓ cubes. x = 2+q.
   q >= 1: if t0 != u, or ℓ >= 1, some guard touches v (h_i, resp. h'_j ⟂ u): Lemma K(b). If t0 = u and ℓ = 0: q >= 2 Lemma K(c); q = 1: |P\T_w| = 2 needs K = g-1 = n+2 > p. (w = r: Lemma K(a).)
   q = 0: if p+ℓ >= n+2 then w and z both have a leg in some direction e != ±u [directions of legs of z are != u, those of w != -u, there are 2d = n+1 directions in all].
     If the leg e of z is straight, h' = w+e touches z+2e and covers it: one cube saved, x >= 5, Lemma K. If it is bent, (e,f): h' = w+e touches z+e+f unless f = -u; and if f = -u then by (H) and p >= 3 the other
     directions of z are -e and u, impossible. So p+ℓ <= n+1; in particular w != r. P\T_w is in X(g-p-ℓ, 0), so p+ℓ = n+1 and it is a pair; ℓ >= 1 as p <= n; a guard touches v as above; Lemma P: γ <= n+2 < g.
 (v) a = 1, t = 0, something not covered: by (H') and since any h'_j touches w+u, this means ℓ = 0 and y = w+u is a small child with a leaf off the line. Add w: K = p+1, x = q-1, q >= 2.
   (w = r: γ <= n+1.) w touches v. q >= 4: Lemma K. q = 3: P\T_w in X(g-p-1,0), g-p-1 >= 2, so it is a pair, touched by w: saves one. q = 2 remains:
   **type IV(p):** w, hub z = w-u with p legs, y = w+u with one leaf l off the line; guards {h_i} ∪ {w}, K = p+1, x = 1; parent v = w+t0, t0 ⟂ u.
 Without hubs: III_a, III_b, III_c with x = 1+q; (w = r impossible, γ <= 4.) P\T_w in X(g-K, 2-x), g-K >= n-1 >= 4, so x = 1, q = 0 by A1.
 So every w of height 4 is of type III_a, III_b, III_c (core z = w-u) or IV(p), with x = 1. Here t0 ⟂ u, except that t0 = u is possible for III_a.
 **(G)** For v = w+t0 and every s != t0, -t0 some cube of the K_w chosen guards touches v+s; and some guard touches v. [IV, III_a: w itself, as w-(v+s) = -t0-s. III_b, III_c: w-u and w+u are guards (cores/h'),
  and -t0±u-s has a coordinate ±2 for both signs only if s = t0.]

*C3. Height 5, v* with a child w = v-t0 of height 4. Children of v: height-4 children, hubs, pair children, legs, q small cubes. x = 1+A+q if all covered, A = number of children with x = 1 (height 4, hub, pair child with one extra).
 Small children v+s, s != t0, are covered by (G).
 (i) A pair child v+s with s != t0: touched by a guard of w, saves one cube, x >= 5 (or, adding v for an uncovered small child, x >= 4, v touches its parent). Lemma K.
 (ii) x >= 3: x >= 4 Lemma K(c); x = 3: v = r impossible. Let v' = v+t1 be the parent. If t1 != t0 a guard of w touches v'. If t1 = t0: another child v+s (s ⟂ t0) that is a leg, hub or height-4 child has a guard touching v+t0
   (leg: v+s; hub: (H'); height 4: (G)). If there is none, K = K_w <= n+1, but x = 3 = e+1 with |P\T_v| <= 2 needs K = g-1 = n+2. Contradiction.
 (iii) So, if all is covered, x = 2: the children are w, legs, and possibly one pair child at v+t0 (no extra). P\T_v (if v != r) is in X(g-K,0), so K >= n+1.
   Suppose v != r. If some guard touches v': then P\T_v is not a pair (Lemma P), so K = g-1 and P\T_v is a path v',v1',v2': a leg at v. If no guard touches v': t1 = t0, no other children, K = K_w >= n+1, so w is IV(n),
   whose hub z has a leg in direction t0, and z+t0 = v-u touches v+t0: contradiction. So in all cases P consists of v, T_w, legs at v and at most one pair child at v+t0, with 
   K* := K_w + #legs + 2#pairs >= g; by size K* = g. It remains to save one cube.
   - pair child at v+t0: any leg v+s has s ⟂ t0 and touches it: saves one. No leg: K_w = n+1, IV(n), z+t0 = v-u touches v+t0: saves one.
   - no pair child, w = IV(p): ℓ* = n+3-(p+1), i.e. p+ℓ* = 2d+1. If v has a leg in direction u: v+u touches y = v-t0+u, covers y and l; w is covered by some h_i; so w is not needed: saves one.
     Otherwise the legs of v have directions outside {-t0,u}, those of z outside {u}; 2d+1 legs in 2d-1 directions, so at least two directions are shared. For a shared e != -u (and e != -t0) with the leg of z straight,
     v+e touches z+2e (difference t0+u-e) and covers that leg: saves one. If z has a bent leg (e,f) then p = 3, ℓ* = 2d-2, so all directions outside {-t0,u} are used by v. The legs -e, -f of z are straight; if neither can be used,
     {-e,-f} = {-t0,-u}, so {e,f} = {t0,u}, e != u, and the bent leg contains z+t0+u = v. Impossible.
   - no pair child, w of type III: III_a: ℓ* = n+1 > 2d-1, impossible. III_b, III_c: ℓ* >= n-1 >= 4; a leg v+s with s not in {t0, u} touches the core w-u = v-t0-u: saves one.
 (iv) Something not covered: y = v+t0 is a small child with a leaf off the line and no guard touches y. Then by the remarks in (ii) w is the only child with guards, and w is not IV(p) with a leg in direction t0. Add v: K = K_w+1, x = q-1, q >= 2, v touches v'.
   (v = r: γ <= n+2.) q >= 4: Lemma K. q = 3: P\T_v in X(g-K,0): K >= n+1, so K_w >= n, so w = IV(n) or IV(n-1). IV(n) has the leg t0, excluded. IV(n-1): K = n+1, P\T_v is a pair, touched by v: saves one.
   q = 2: if t0 ⟂ u: w = IV: v touches w+u, covers its leaf, and w is not needed, so K = K_w, x = 4, and v is one of the cubes: Lemma K(c). w = III: v touches the core w-u and saves one cube (for III_a: guards v and one cube of the pair): x = 4, Lemma K(c).
   Left: w = III_a and t0 = u: **type V:** a straight line k2 = v-2u, w = v-u, v, y = v+u, a pair with core k2 (line ⟂ u), a leaf on y off the line. K = 3 (both cores and v), x = 1, 10 cubes, parent v' = v+t1, t1 ⟂ u.
 So every vertex of height 5 is of type V, and is not r.

*C4. Height 6, v'* with a child v = v'-t1 of type V. (r has height >= 6.) The guard v touches v'+s for all s != t1 and touches v'. Repeat C3 with V in place of w (K = 3).
 (i) pair child at v'+s, s != t1: saves one, Lemma K. (ii) x >= 3: as before; if no guard touches the parent, K = 3 < n+2. (iii) x = 2: either no guard touches the parent, then K = 3 >= n+1 is false; or P = v' + V + ℓ* legs + (0 or 1) pair child at v'+t1
 with 3+ℓ*+2(pairs) = g = n+3. With a pair child ℓ* = n-2 >= 1 and a leg touches it: saves one. Without, ℓ* = n >= 5; a leg v'+s with s not in {t1,-u} touches y = v+u (difference t1+s-u) and covers y and its leaf; then the guard v is not needed
 (v is within distance 2 of v'+s, w = v-u is next to the core k2): saves one.
 (iv) uncovered small child v'+t1 with q >= 2 cubes, no other child with guards: add v': K = 4, x = q-1. q >= 4 Lemma K; q = 3: P\T in X(g-4,0), g-4 >= 4, empty; q = 2: v' touches v+u, covers y and its leaf, v is not needed: K = 3, x = 4, Lemma K(c).
 (v' = r: γ <= 4 in (iv).) Every case is contradictory, so X(2d+2,2) is empty. ∎

## 2b. One step further for every d >= 3: Claim D

**Claim D.** X(4d,3) is empty for d >= 3. Hence (with (M), and the jumps 12d+4 at g = 4d, 12d+8 at g = 4d+1):
**Theorem 2'.** For d >= 3 the upper bound of Conjecture 1 holds for all 2 <= m <= 12d+6.

Proof. g = 4d = 2n+2, e = 3. Lemma K holds word for word with e = 3. Known: X(g',2) empty for g' >= n+3, X(g',1) empty for g' >= n+2, X(g',0) empty for g' >= 3.
*Height 2:* legs only (X(g-1, 3-x), x = 0). *Height 3, p >= 2:* P\T_z in X(2n+2-p, 2-q), and 2n+2-p >= n+2, so p = n, q = 0 (z = r: p <= 2d < g); covers by p-1 cubes give X(n+3,-1), empty, so by (H) all legs are straight.
So every hub is *full*: legs in all directions except u, where w = z+u is its parent. *Pair child:* P\T_z in X(2n, 3-E): E = 0.
*Height 4, no hub child:* (3b) X(2n+2-K, 2-q), 2n+2-K >= 2n-2 >= n+3: empty. (3a) K = 2t+ℓ-1 <= 2n-1 and x >= 4: X(2n+2-K,-1), empty; with w added K <= 2n-2, x >= 3: X(>= 4, <= 0), empty; w = r: K < g.
So every w of height 4 has a full hub child z = w-u. A *saving* of one cube means x >= 1+1+3 = 5 = e+2 with a used cube touching the top cube: contradiction by Lemma K(c); if the top has to be added as a guard, x >= 4 and Lemma K(b) applies.
 At w: a leg in a direction e ⟂ u gives a saving (w+e touches z+2e). A pair child at w+s', s' != u, gives a saving (H'). Two hub children at w-u, w-u' with u' != -u share the cube w-u-u': impossible. Left:
 - T0: the hub z is the only child with guards of its own and its cubes h_i cover T_w. K = n, x = 2+q, P\T_w in X(n+2,1-q), empty by Claim B. (w = r: K = n < g.)
 - T1: hubs at w-u and w+u. K = 2n, x = 3+q. A guard touches v = w+t0 (t0 ⟂ u). q >= 1: Lemma K(b). q = 0: P\T_w in X(2,0) is a pair touched by a guard: Lemma P. (w = r: K < g.)
 - T2: a leg at w+u. K = n+1, x = 2+q, P\T_w in X(n+1,1-q): q = 0, and by Claim B' it is a hub z* with all 2d legs, containing v. v != z*. If v = b*_f or c*_f the leg f is saved. If v = h*_f, w = z*+f+s, s ⟂ f, s ⟂ u:
   for f != -u the cube z+s = z*+f+2s-u touches z*+2s and covers the leg s of z*; for f = -u any z+e with e not in {u,s} equals z*-2u+s+e, touches z*-2u and covers the leg f. So γ <= n+1+2d-1 < g.
 - T3: a pair child at w+u (core z'). K = n+2, x = 2+q; P\T_w in X(n,1-q), so q = 0.
 - T4: w+u = y is a small child with a leaf off the line; w is added: K = n+1, x = q-1 <= 2 (x >= 3: X(n+1, <= 0) empty), so q = 2 (type IV(n)) or q = 3 (type IV').
 T0, T1, T2 are contradictions; so w has type T3, IV(n) or IV', and w != r since K < g.
*Height 5:* v = w+t0, t0 ⟂ u, z = v-t0-u. The cube v-u = z+t0 is a guard (leg t0 of z). In T3 z' = v-t0+u is a guard, in T4 w = v-t0 is. For every neighbour v+s (s not in {-t0,-u}; v-u is occupied)
 one of the guards touches v+s: v-u if s != u, and z' or w if s = u. So small children of v and the parent of v are touched.
 Other children of v: leg v+s: s = t0 saves (touches z+2t0 = v+t0-u); s ⟂ t0,u saves (touches z+2s); s = u saves (T3: touches the core z'; T4: touches y, covers y and its leaves, and w is not needed, N[w] being covered by the hub).
 Pair child v+s: touched by a guard, saves. Hub child v+s (full): s = t0: v-u touches its cube v+t0-2u: saves. s = u: its leg in direction -t0 starts at v+u-t0 = w+u, which is occupied: impossible.
 s ⟂ t0,u: its cube v+s+t0 touches z+2t0 = v+t0-u: saves the leg t0 of z.
 T3 or IV' with a further height-4 child or a small child: x >= 4: Lemma K. T3 or IV' alone: x = 3, K <= n+2 < 2n, X(2n+2-K,0) empty (v = r: K < g). So w = IV(n).
 A small child: x >= 3, K = n+1: X(n+1,0) empty. A second child w2 = v+s of height 4 is again IV(n), with hub w2-u2, y2 = w2+u2, u2 ⟂ s; then K = 2n+2, x = 3 so P = T_v. The hubs contain v-u and v-u2, so u2 != u.
   If s != u, v-u touches y2 = v+s+u2, covers y2, its leaf and w2: the guard w2 is not needed. If s = u, then u2 != -t0 (else y2 = v+u-t0 = y), and v-u2 touches y = v-t0+u: the guard w is not needed. So γ <= 2n+1 < g. (More children: too many cubes.)
 So T_v = v ∪ T_w with K = n+1, x = 2, v != r, P\T_v in X(n+1,1) is a hub z* with 2d legs containing v' = v+t1, and v' is touched. If v' = b*_f or c*_f: leg f saved. v' = z* impossible. v' = h*_f: v = z*+f+s, s ⟂ f, s != t0, s != u
   (t1 = -s is not -t0, and not -u). The guards include w = v-t0 and z+e = z*+f+s-t0-u+e for all e != u.
   f not in {-t0,-u}: z+s touches z*+2s (difference f-t0-u). f = -u: compare with z*-2u: difference s-t0+e; take e = t0 if s = -t0, else e = -s. f = -t0: compare with z*-2t0: difference s-u+e; if s != -u take e = -s; if s = -u use w: difference -u.
   In each case a leg of z* is saved: γ <= n+1+2d-1 < g. ∎
 (Check: for d = 3 this is the statement "no 39-cube polycube needs 12 guards", which was also found by computer, Section 3.1.
  For d = 4 the hub case, i.e. the only case where a member of X(4d,3) could arise by gluing a full hub to a member of X(2d+1,2), was also run by machine, hubD.js: 12302 placements, none needs 16.)

## 3. d = 3 beyond 42 cubes (computer-assisted; n = 5)

Known from Sections 1, 2: X(g,0) empty for g >= 3, X(g,1) empty for g >= 7, X(g,2) empty for g >= 8; X(g,3) empty for g >= 12 (Claim D; 3.1 is an independent computer proof).
*Hidden leaves.* The programs store a polycube as solid cubes plus "hidden leaves" (an end cube known only by the cube b it hangs on), counted as covered only if a guard touches b.
By (F1) this can only over-estimate γ, so every real polycube needing g guards appears among the stored shapes needing g.
When something is attached to a hidden leaf, all possible positions of that leaf are tried.

**3.1 X(12,3) is empty, hence (M) the conjectured upper bound holds for d = 3, m <= 42.**
P in X(12,3). Height 2: P\T_h in X(11, 3-x), so x = 0. Hub z (p >= 2): z != r; P\T_z in X(12-p, 2-q), 12-p >= 7, so p = 5, q = 0 and P\T_z is one of the 23-cube polycubes needing 7
(full list: 2363). For each of them and each possible position of the hub (6674 positions left after a quick test) `glue.js` finds a cover by 11 cubes. No hub: a pair child has P\T_z in X(10,3-E), so E = 0.
Height 4: (3b) P\T_w in X(12-K, 2-q), 12-K >= 8: empty. (3a) K = 2t+ℓ-1, x = 4+q: P\T_w in X(12-K,-1-q), so 12-K <= 1, but K <= 9 (w != r) or K <= 11 (w = r, needs K >= 12). With w added:
K = 2t+ℓ <= 8, x = 1+q >= 3, X(12-K, <= 0) with 12-K >= 4: empty (w = r: K <= 10 < 12). ∎

**3.2 The case split for X(g,3), 8 <= g <= 11** (used by `glueT.js`). P in X(g,3); |P| = 3g+3 by Theorem 2.
 Height 2: P\T_h in X(g-1,3-x): x = 0, or x = 1 and g = 8 (T_h of four cubes on a 23-cube shape). Height 3 with p >= 2: P\T_z in X(g-p,2-q), g-p >= 3, so q <= 1; covers by p-1 cubes give X(g-p+1,-1-q): empty, so (H) holds.
 Height 3 with one height-2 child: covered by one cube only if x = 1, g = 8, T_z a path of four cubes; otherwise a pair with E extra cubes, P\T_z in X(g-2,3-E), E <= 2.
 Height 4 without hubs, all pairs with E = 0: (3b) q <= 1. (3a) t >= 3: two cores w+s_1, w+s_2 not opposite touch all other cores and all small children, and each other; K = t+ℓ+2 cubes cover T_w, x = 3t-5+q >= 4:
 P\T_w in X(g-K,-1), so g-K = 1 and |P\T_w| <= 2; the two cores cannot both miss the parent of w, so it is covered: contradiction (w = r: |P| = 3K+x <= 3g+3 gives K < g). t <= 2: K = 2t+ℓ-1 <= 6 < g-1 with x >= 4: empty.
 With w added K = 2t+ℓ <= 6, x = 1+q >= 3: q = 2 gives X(g-K,0), so g = 8, K = 6, a pair touched by w: Lemma P; q >= 3: x >= 4, g-K >= 2: empty.
 So every P arises by gluing one of the listed pieces (x = 1 or 2, K <= 5) to a member of X(g-K,3-x). For w = r or z = r: K <= 7 < g.

**3.3 The case split for X(13,4)**, given 3.1. Height 2: x = 0. Hub: P\T_z in X(13-p,3-q), 13-p >= 8, so q = 0; (H) holds since X(14-p, <= 0) is empty. Pair child: P\T_z in X(11,4-E): E <= 1. Height 4 without hubs:
 (3b) P\T_w in X(13-K,3-q), so q = 0. (3a) as in 3.2: t >= 3: X(13-K, <= 0) with 13-K >= 6, empty; t <= 2: K <= 6, x >= 3: X(>= 7, <= 1), empty. Roots: K <= 11 < 13.
 So every P arises by gluing a hub (2 to 5 legs), a pair child with one extra leaf, III_a, III_b or III_c to a member of X(13-K,3), K = 2..5.
