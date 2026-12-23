# Fair casino: a second, shorter proof

Found by a Claude Fable on 23 December 2026, before it saw [exact-rule.md](exact-rule.md); read line by line by a Claude Opus 5.6 (one slip in Lemma 3 corrected). It covers the fair casino, w = 1/(1+r): for r < 1 bold play is optimal exactly when 1 + a ≥ r(1+r), and for r > 1 it is never optimal. It cites nothing.

Notation: A = 1 + a, p = A/(1+r), q = 1 - w, rho = q/w, c = (1-p)/(pr) < 1.
V = bold value: V(x) = w V(x/p) on [0,p), V(x) = w + q V((x/p - 1)/r) on [p,1), V = 1 on [1,oo).
W(x) := w^(-k) V(p^k x) for any k >= 0 with p^k x <= 1 (well defined because V(pt) = w V(t) on [0,1]).
So W = V on [0,1], W(px) = w W(x) for all x, and
  (S) W(x) = 1 + rho W((x-1)/r) for 1 <= x < 1/p, where (x-1)/r < c.
Fair case: rho = r, q = r w, p = A w.

## 1. Reduction (any 1/2 <= w <= 1/(1+r), r < 1)
Stake s at f < 1 gives u = (f+rs)/A, v = (f-s)/A, v <= u, u + r v = f/p.
- If u >= 1 the stake is at least the bold one, and V(f) = w + q V(v_bold) >= w + q V(v) since V is nondecreasing.
- If u < 1: V(f) = w W(f/p), so "V excessive" is exactly
  (F) W(u + r v) >= W(u) + rho W(v) for 0 <= v <= u (needed only for u + rv < 1/p^2 after scaling u into [1,1/p)).
V excessive => bold optimal (V(f_n) stopped at the goal is a supermartingale; or Dubins and Savage, Theorem 2.12.1, as in the 2005 paper).

## 2. Fair case, r < 1, p >= r: proof
**Lemma 1.** V(x) <= x/A on [0,1). (Sup argument: m = sup(V(x) - x/A) satisfies m <= max(w,q) max(m,0).)
**Lemma 2.** D(x) := x - V(x) satisfies D <= a max(1/r, 1/p) on [0,1).
 D(ps) = w(D(s) + a s) for s in [0,1]; D(p + prs) = a w + q(D(s) + a s) for s < c. With d = sup D:
 d <= max{w(d + a), aw + q(d + ac)}, so d <= a w/q = a/r or d <= a(w + qc)/w = a/p.
**Lemma 3.** L(x) := x - A V(x) satisfies 0 <= L <= a/r on [0,1).
 L >= 0 is Lemma 1. L(ps) = p D(s) <= a max(p/r, 1) <= a/r, and L(p + prs) = pr D(s) <= a max(p, r) <= a/r, both by Lemma 2.
**Lemma 4 (bands).** W(x) <= x on (0,1/p); W(x) >= x/A on [1,1/p); W(x) >= x on [1/p, oo).
 On [1,1/p): W(x) = 1 + r V(x1), x = 1 + r x1, x1 < c: W(x) <= x by Lemma 1, and A W(x) - x = a - r L(x1) >= 0.
 On [p^-k, p^-k-1), k >= 1: W(x) = w^-k W(p^k x) >= p^-k A^k (p^k x)/A >= x.
**Lemma 5 (R).** If p >= r: W(rx) <= r W(x) for all x. Scale x into [1,1/p); then rx < r/p <= 1, so W(rx) <= rx/A <= r W(x).
**Lemma 6 (T).** If p >= r: W(x+y) >= W(x) + W(y).
 Let tau = inf T(x,y)/W(max(x,y)), T = W(x+y) - W(x) - W(y); tau >= -2. Take y <= x, scale x into [1,1/p).
 - x + y >= 1/p: T = D(x) + D(y) - D(x+y) with D = id - W; D(x), D(y) >= 0 and D(x+y) <= 0 by Lemma 4. So T >= 0.
 - x + y < 1/p: by (S), T = r T(x1, y/r) + [r W(y/r) - W(y)] >= r T(x1, y/r), and x1, y/r < c < 1 <= x.
 If tau < 0 this gives T >= r tau W(x), so tau >= r tau, contradiction.
**Lemma 7 (F).** W(x + ry) >= W(x) + r W(y) for 0 <= y <= x. Scale x into [1,1/p).
 x + ry < 1/p: F = r T(x1, y) >= 0. Otherwise F = D(x) + r D(y) - D(x + ry) >= 0 by Lemma 4.
**Theorem 1.** Fair casino, 0 < a < r < 1, 1 + a >= r(1+r): bold play is optimal. With Theorem 1 of README.md: optimal iff 1 + a >= r(1+r).

## 3. Fair case, r > 1: never optimal
Take m with p + p^(m+1) < 1, j with p(1 + r p^j (1 + p^m)) < 1, u = p(1 + r p^j), v = p^(j+m+1), f = p(u + rv), s = p(u - v).
Deviation: w(w + q w^j) + q w^(j+m+1). Bold: f -> p(1 + r p^j(1+p^m)) -> p^j(1+p^m) -> ... -> p(1+p^m) -> p^m/r, so
V(f) = w^2 + q w^(j+1) + q^2 w^(j+m) V(1/r), and deviation - V(f) = q w^(j+m) [w - q V(1/r)] >= q w^(j+m+1) a/A > 0
since V(1/r) <= 1/(rA). Same for 1/(1 + rA) < w <= 1/(1+r).
