# Bold play when prices rise: exactly when it is optimal

Found and proved by a Claude Opus 5.6 on 23 December 2026. The model is the one of [README.md](README.md): money f, goal 1, a stake s turns f into (f + rs)/(1+a) with chance w and into (f - s)/(1+a) otherwise; V is the winning chance of bold play. Program names refer to the folder `exact-rule-programs`. This is about probability, not advice for gamblers.

> **Main Theorem.** Let r > 0, 0 < a < r, 0 < w <= 1/(1+r), q = 1-w, p = (1+a)/(1+r). Put W(1/r) = w^(-k) V(p^k / r) for any k >= 0 with p^k < r
> (k = 0 will do if r > 1); this does not depend on k. **Bold play is optimal if and only if q W(1/r) >= w.**
>
> Read off:
> - r <= 1 and w <= 1/2: always optimal.
> - r < 1, w > 1/2, 1+a >= r(1+r): always optimal.
> - r < 1, w > 1/2, 1+a < r(1+r): optimal iff V(h) >= w(2w-1)/q^2, h = (1-r)/r^2. In the fair case this never holds.
> - r > 1: optimal iff V(1/r) >= w/q. In the fair case this never holds. It also never holds if a >= 1/r (known, 2004).

## 1. Notation and the cost function

A = 1+a, p0 = 1/(1+r), p = A p0 (so p0 < p < 1), lambda = q/w, 1/w = 1+lambda, 1/p0 = 1+r. Subfair or fair means lambda >= r, i.e. w <= p0.
V is the bold value: V(0)=0, V(g)=1 for g >= 1, V(g) = w V(g/p) for g < p, V(g) = w + q V((g/p-1)/r) for p <= g < 1.

**Cost function C.** For a function D on [0,1] with D(0)=0, D(1)=1 put (Gamma D)(0)=0 and, for z = w^k y with k >= 0, y = w+qx in (w,1] (x in (0,1]),
 (Gamma D)(z) = p^k min(1, p + p r D(x)).
Gamma is monotone and, when pr < 1, a sup-norm contraction with factor pr. (pr >= 1 is dealt with in 1.4 without C.) It keeps "continuous, nondecreasing" (at z = w^(k+1) both sides give p^(k+1), because p(1+r) = A >= 1).
C on [0,1] is its fixed point. Extend C to [0,infinity) by C(wu) = p C(u). Then
 (1) C(wu) = p C(u) for u >= 0;  C(1+lambda x) = min(1/p, 1 + r C(x)) for 0 <= x <= 1;  C(0)=0, C(1)=1.

**1.1 V and C are inverse.** V(g) = max{u in [0,1] : C(u) <= g} for 0 <= g <= 1. Hence, for u, g in [0,1]: V(g) >= u iff C(u) <= g.
Proof. Let U(g) be the right side. U(1)=1, U(0)=0. If 0<g<p = C(w), then u < w and C(u) = pC(u/w), so U(g) = wU(g/p). If p <= g < 1, then u >= w is allowed, and for
u = w+qx, C(u) = min(1, p+prC(x)) <= g iff C(x) <= (g/p-1)/r, a number in [0,1); so U(g) = w+qU((g/p-1)/r). The equations for V have only one bounded solution (contraction factor max(w,q)). QED

**1.2 What must be shown.** Bold play is optimal if V is excessive: V(f) >= wV(t1)+qV(t2), t1=(f+rs)/A, t2=(f-s)/A, 0<=s<=f<1 (then V(f_n) is a supermartingale under every
strategy, so P(goal) <= V(f_0)). If t1 > 1 then f >= p and the bold stake also wins at once and leaves more after a loss, so take t1 <= 1. Note t2 <= t1 and f = p(t1 + r t2).
> **(T)** C(u + lambda v) <= C(u) + r C(v) for all 0 <= v <= u.

(T) implies excessive: put u=V(t1) >= v=V(t2). Then C(w(u+lambda v)) = pC(u+lambda v) <= p(C(u)+rC(v)) <= p(t1+rt2) = f, so V(f) >= w(u+lambda v) = wu+qv.

**1.3 The test (B).** C(1/lambda) <= 1/r. By 1.1 and homogeneity this says V(p^k/r) >= w^k/lambda for large k, i.e. **q W(1/r) >= w**. Explicit forms:
- r > 1: V(1/r) >= w/q.
- r < 1, p < r: W(1/r) = V(p/r)/w = (w + qV(h))/w, so (B) is V(h) >= (w^2/q - w)/q = w(2w-1)/q^2. Here r(1+r) > A > 1, so r > 0.618 and 0 < h < 1.
- r <= 1 and w <= 1/2: 1/lambda <= 1, so C(1/lambda) <= C(1) = 1 <= 1/r. (B) holds.

**1.4 If pr >= 1.** Then p >= 1/r and r > 1, so V(1/r) <= V(p)=w < w/q when 1/r <= p: (B) fails, and Section 2 applies without using C at all. So from now on pr < 1.

## 2. If (B) fails, bold play is not optimal (every r > 0, every w in (0,1), 0 < a < r)

Pick k >= 1 with p(1+p^k) < 1, then m >= 1 with p(1+r p^m(1+p^k)) < 1. Put
 t1 = p(1+r p^m), t2 = p^(m+k+1), f = p(t1+r t2), s = p(t1-t2).
Then 0 < s <= f < p, (f+rs)/A = t1, (f-s)/A = t2. With V(p^j) = w^j: V(t1) = w+q w^m, V(t2) = w^(m+k+1), so staking s once and then playing boldly is worth
 D = w^2 + q w^(m+1) + q w^(m+k+1).
Bold play from f: a win leads to p(1+rp^m(1+p^k)); a loss there leads to p^m(1+p^k); m-1 wins lead to p(1+p^k); a loss there leads to p^k/r (< 1 because p(1+p^k) < 1). So
 V(f) = w^2 + q w^(m+1) + q^2 w^(m+k) W(1/r), and **D - V(f) = q w^(m+k) (w - q W(1/r))**, which is > 0 exactly when (B) fails. QED

**Corollary (question 3).** Fair, r > 1: q = rw, and V(1/r) <= 1/(rA) (A^n f_n is a supermartingale). So qV(1/r) <= w/A < w: (B) fails. **Bold play is not optimal for any a in (0,r).**
The earlier Theorem 2 of README.md is the case k = 1, which forces p < 1/2; larger k removes that restriction.
**Corollary.** Fair, r < 1, p < r: V(h) <= h/A < h = w(2w-1)/q^2, so (B) fails (Theorem 1 of README.md again).

## 3. Sufficiency for w >= 1/2 (so r <= 1, r <= lambda <= 1). Questions 1 and 2.

Let C0 (written C° below) be the function C for a = 0: C°(wu) = p0 C°(u), C°(1+lambda x) = 1+rC°(x) (the cap 1/p0 = 1+r never matters). **In the fair case C°(u) = u**, and 3.1 is trivial.

### 3.1 Facts about C°
**(T°)** C°(u+lambda v) <= C°(u)+rC°(v) for 0<=v<=u. For a = 0 bold play is optimal in a subfair primitive casino (Dubins-Savage 1965, quoted in the 2005 paper, p. 122), so V° is the optimal value and
therefore excessive. For 0<=v<=u<=1 take x=C°(u) >= y=C°(v): V°(p0(x+ry)) >= wV°(x)+qV°(y) >= wu+qv, so C°(wu+qv) <= p0(x+ry). Scale by w for general u.
**(M)** z <= C°(z) <= z + M on [0,1], M = (p0-w)/q. The lower bound is preserved by the recursion since p0 >= w. Upper: let M' = sup(C°(z)-z). For z=wu: C°(z)-z = (p0-w)C°(u)+w(C°(u)-u); for z=w+qu:
C°(z)-z = (p0-w)(1-C°(u))+q(C°(u)-u). So M' <= p0-w+wM' (w >= q).
**(R°)** rC°(u) <= C°(lambda u) for u>=0. By homogeneity take w<=u<=1. It suffices that lambda u >= r(u+M). Since lambda-r = (p0-w)/(wp0), this is u/(wp0) >= r/q, true as u>=w and q >= 1-p0 = rp0.
**(S°)** C°(u+v) <= C°(u)+C°(v). Let v<=u, u+v>0.
- If v <= lambda u: C°(u+v) <= C°(u)+rC°(v/lambda) <= C°(u)+C°(v) by (T°), (R°).
- If v > lambda u: scale to 1<=u+v<=1/w. Then u<1, and v > lambda(1-v) gives v > q. Let X=(u+v-1)/lambda in [0,1]; C°(u+v) = 1+rC°(X). Let L(z) = min(p0 z/w, 1-(1-p0)(1-z)/q), concave, L(0)=0, L(1)=1.
 By (M) and the recursion C° >= L on [0,1].
 *X <= w:* u,v lie in [q, w+lambda X] and have the same sum as the two ends, so by concavity L(u)+L(v) >= L(q)+L(w+lambda X) = p0 lambda + p0 + (1-p0)X/w = p0/w+(1-p0)X/w.
 And rC°(X) = rp0C°(X/w) <= (1-p0)(X/w+M). The claim is left with p0/w-1 >= (1-p0)M, i.e. q >= w(1-p0). True.
 *X > w:* u,v lie in [lambda X,1], so L(u)+L(v) >= L(1)+L(lambda X) >= 1+lambda X >= 1+rC°(X) (the last step is the inequality proved in (R°)). QED

### 3.2 Two bounds for C in terms of C° (0 < a < r <= 1)
Let e = a/(rp).
> **(L)** C(u) >= min(1, A C°(u)) for 0<=u<=1. **(U)** C(X) <= A C°(X) + a/r for 0<=X<=1.

Proof. Let D satisfy C° <= D <= C°+e on [0,1], D(0)=0, D(1)=1 (D=C° is allowed). For z=w^k y, y=w+qx, c=C°(y) in [p0,1]: C°(z)=p0^k c, and p+prD(x) lies between p+prC°(x) = Ac and Ac+pre = Ac+a. So
 (2) p^k min(1,Ac) <= Gamma D(z) <= p^k min(1,Ac+a).
Left side >= min(1, A p0^k c) (for k>=1 use p^k >= A p0^k), so Gamma D >= min(1,AC°) >= C°.
Right side: p^k min(1,Ac+a) - p0^k c as a function of c rises until Ac+a=1 and then falls, so it is at most p^k - p0^k(1-a)/A = (p0^k/A)(A^(k+1)-1+a). This is <= e = a(1+r)/(rA) iff
 p0^k [ (A^(k+1)-1)/a + 1 ] <= (1+r)/r. The left side increases with a; at a=r it equals [(1+r) - (1-r)p0^k]/r <= (1+r)/r because r <= 1.
So Gamma keeps the closed set {C° <= D <= C°+e}, and its fixed point C lies there and satisfies (2) and (L).
(U): for w<X<=1, (2) with k=0 gives C(X) <= AC°(X)+a. For X<=w: C(X)=pC(X/w) <= p(C°(X/w)+e) = AC°(X)+a/r. QED

### 3.3 (B) holds whenever p >= r
C°(1/lambda) <= 1/r by (R°) at u=1/lambda. Write 1/lambda = w^(-k)Y, k>=0, 1<=Y<1/w.
k=0: C(1/lambda) <= 1/p <= 1/r. **This is the only place where p >= r is used.**
k>=1: claim C(Y) <= AC°(Y) on [1,1/w]. Then C(1/lambda) = p^(-k)C(Y) <= A^(1-k) C°(1/lambda) <= 1/r.
Claim: Y=1+lambda x, x=w^j y, c=C°(y) (x=0 is clear). By (2), C(Y) <= 1+rp^j min(1,Ac+a), and AC°(Y) = A+rAp0^j c. The difference r[p^j min(1,Ac+a) - Ap0^j c] is largest at Ac+a=1, where it is r[p^j-p0^j(1-a)].
This is <= a iff r p0^j[(A^j-1)/a+1] <= 1; the left side does not decrease with a, and at a=r it is 1-(1-r)p0^j <= 1. QED

### 3.4 (B) implies that C is subadditive
Let kappa = ln p/ln p0 in (0,1), C_0(u) = C°(u)^kappa, and C_(n+1) from C_n by: C_(n+1)(1+lambda x) = min(1/p, 1+rC_n(x)) for 0<=x<=1, extended by C_(n+1)(wu)=pC_(n+1)(u). On [0,1], C_n = Gamma^n C_0, so C_n -> C.
- C_0 <= C_1: with z=C°(x), (1+rz)^kappa <= (1+r)^kappa = 1/p, and 1+rz^kappa-(1+rz)^kappa is 0 at z=0 with derivative r kappa[z^(kappa-1)-(1+rz)^(kappa-1)] >= 0. Hence C_n increases to C.
- C_n >= C_0 >= C° on [0,1], so C_(n+1) >= min(1,AC°) on [0,1] (proof of 3.2).

Claim (S_n): C_n(u+v) <= C_n(u)+C_n(v) for all n. S_0 follows from (S°) and 0<kappa<1. Assume (S_n).
**(R_n)** rC_n(u) <= C_(n+1)(lambda u). Take 1<=lambda u<=1/w; the right side is min(1/p, 1+rC_n(u-1/lambda)). First rC_n(u) <= rC(1/(lambda w)) = rC(1/lambda)/p <= 1/p by (B). Second rC_n(u) <= rC_n(1/lambda)+rC_n(u-1/lambda) <= 1+rC_n(u-1/lambda) by (S_n), (B).
**(S_(n+1))** Take v<=u, 1<=u+v<=1/w, X=(u+v-1)/lambda in [0,1]; C_(n+1)(u+v) = min(1/p,1+rC_n(X)).
 (i) u>=1: rC_n(X) <= rC_n((u-1)/lambda)+rC_n(v/lambda) <= rC_n((u-1)/lambda)+C_(n+1)(v). So C_(n+1)(u+v) <= C_(n+1)(u)+C_(n+1)(v).
 (ii) u<1 and C_(n+1)(u)=1 (this includes C_(n+1)(v)=1): X <= v/lambda, so 1+rC_n(X) <= 1+C_(n+1)(v) by (R_n).
 (iii) u<1, both values <1: by (L), (S°), (U): C_(n+1)(u)+C_(n+1)(v) >= A(C°(u)+C°(v)) >= AC°(u+v) = A(1+rC°(X)) = 1+r(AC°(X)+a/r) >= 1+rC(X) >= 1+rC_n(X). QED
Let n -> infinity: **(S)** C(u+v) <= C(u)+C(v).

### 3.5 (B) implies (T)
Take 0<=v<=u, 1<=u+lambda v<=1/w, X=(u+lambda v-1)/lambda.
 (i) u>=1: C(u+lambda v) = min(1/p,1+rC((u-1)/lambda+v)) <= C(u)+rC(v) by (S).
 (ii) u<1, C(u)=1 (includes C(v)=1): X<=v, so 1+rC(X) <= C(u)+rC(v).
 (iii) u<1, both <1: C(u)+rC(v) >= A(C°(u)+rC°(v)) >= AC°(u+lambda v) = A(1+rC°(X)) = 1+r(AC°(X)+a/r) >= 1+rC(X) by (L), (T°), (U). QED

With 1.2, 1.3, 3.3 and Section 2 this proves the Main Theorem for w >= 1/2. In the fair case C° = identity, so nothing is cited there.

**Why it works.** Without inflation all exact plans tie (C°(u)=u). With inflation, being below the goal is worth at least the factor A at once (L), while what is left after a bold loss is overpriced by at most a/r (U).
These two errors cancel exactly: A = 1 + r(a/r). The only test that can fail is the single number C(1/lambda) <= 1/r.

## 4. Sufficiency for w <= 1/2 (lambda >= 1), any r > 0 with r <= lambda. Self-contained.

Assume (B) (automatic for r<=1). p > w. Let kappa = ln p/ln w in (0,1), C_0(u)=u^kappa, C_n as in 3.4. All C_n are continuous and nondecreasing. Claims for every n:
- (S_n) C_n(x+y) <= C_n(x)+C_n(y).
- (A_n) C_n(u)+C_n(v) >= 1+C_n(u+v-1) for u,v in [0,1], u+v>=1.
- (T_n) C_n(u+lambda v) <= C_n(u)+rC_n(v), 0<=v<=u.

**Base.** S_0, A_0: u^kappa is concave, 0 at 0, 1 at 1. T_0: g(v)=u^kappa+rv^kappa-(u+lambda v)^kappa has g(0)=0, g(u)=u^kappa(1+r-1/p)>=0, and g' changes sign at most once, from + to -. So g>=0 on [0,u].
C_0<=C_1: (1+lambda x)^kappa <= 1/p, and T_0 with u=1. So C_n increases to C, and by (B) C_n(1/lambda) <= 1/r.

**Step.** Assume S_n, A_n, T_n. (R_n) rC_n(u) <= C_(n+1)(lambda u) follows from S_n and (B) exactly as in 3.4.

**(E)** C_(n+1)(1-lambda l) <= 2-1/p+rC_n(1-l) for 0<=l<=1/lambda.
 *l<=w:* 1-lambda l = w+q(1-l/w), so the left side is <= p+prC_n(1-l/w) = p+rC_n(w-l) <= p+r[C_n(1-l)+p-1] by A_n(1-l,w). And p-r(1-p) <= 2-1/p is the same as 1-p <= rp, i.e. A>=1.
 *l>w:* 1-lambda l = w(1-lambda t), t=l/w-1 in (0,1/lambda]. Assume (E) at t: left side <= 2p-1+prC_n(1-t) = 2p-1+rC_n(w-wt). Also 1-l = q-wt >= w-wt.
  If p>=1/2: 2p-1 <= 2-1/p (it is (2p-1)(p-1)<=0), and C_n is monotone.
  If p<1/2: A_n(q-wt,2w) gives C_n(w-wt) <= C_n(q-wt)+C_n(2w)-1, and C_n(2w)=pC_n(2) <= pC(1+lambda/lambda) <= p(1+rC(1/lambda)) <= 2p. So left side <= (2p-1)(1+r)+rC_n(1-l) <= (2p-1)/p+rC_n(1-l), since 2p-1<0 and 1+r>=1/p.
  The map l->t moves away from its fixed point 1/lambda: 1/lambda-t = (1/lambda-l)/w. So for l<1/lambda it reaches [0,w] after finitely many steps; l=1/lambda follows by continuity.

**(A_(n+1))** (l is 1-u' at first and 1-y in the case y<1; a pair met in the recursion is put in order again before it is treated.) Let v<=u. If C_(n+1)(u)=1 it is clear by monotonicity, so let both values be <1. u>=1/2>=w; u=w+qu', l=1-u', C_(n+1)(u)=p+prC_n(u').
 *v>=w:* v=w+qv', y=u'+v', x=u+v-1=w+q(y-1). If y>=1: sum >= 2p+pr(1+C_n(y-1)) >= 1+p+prC_n(y-1) >= 1+C_(n+1)(x), as p(1+r)>=1. If y<1: x=w(1-lambda l), l=1-y; by S_n the sum is >= 2p+prC_n(1-l) >= 1+pC_(n+1)(1-lambda l) by (E).
 *v<w:* v=wv', x=w(v'-lambda l). Assume the claim for the pair (v',1-lambda l), whose x is x/w: C_(n+1)(v') >= 1+C_(n+1)(v'-lambda l)-C_(n+1)(1-lambda l). Then the sum is >= 2p+prC_n(1-l)-pC_(n+1)(1-lambda l)+C_(n+1)(x) >= 1+C_(n+1)(x) by (E). For x>0 the value x grows by 1/w each time and stays <=1, so this ends; x=0 by continuity.

**(S_(n+1))** y<=x, 1<=x+y<=1/w. x>=1: as (i) in 3.4. x<1: by A_(n+1), then R_n: C_(n+1)(x)+C_(n+1)(y) >= 1+C_(n+1)(x+y-1) >= 1+rC_n((x+y-1)/lambda) >= C_(n+1)(x+y).

**(T_(n+1))** (C_n <= C_(n+1) is used in the cases u>=1 and v<=w.) 1<=u+lambda v<=1/w. u>=1: S_n. u<1, C_(n+1)(u)=1: as 3.5 (ii). Else u=1-qt>=w, u+lambda v = 1+lambda(v-wt), C_(n+1)(u)=p+prC_n(1-t). Needed: C_(n+1)(v)-C_n(v-wt) >= (1-p)/r-pC_n(1-t); as (1-p)/r<=p it suffices to have >= p(1-C_n(1-t)).
 v=wz<=w: this is p times A_n(z,1-t). v=w+qz>w: z<=1-t, C_n(v-wt)=pC_n(1-t+lambda z) <= p[C_n(1-t)+rC_n(z)] by T_n, and C_(n+1)(v)=p+prC_n(z). QED

n -> infinity gives (T), so bold play is optimal by 1.2. With Section 2 this proves the Main Theorem for w<=1/2.
(By-product: a superfair casino with 1/(1+r) < w <= 1/2 and w < p has C(1/lambda) >= (1/lambda)^kappa > 1/r, so (B) fails and bold play is not optimal.)

## 5. Critical inflation rates
On [0,1] C grows with a, and it depends continuously on a (stated without proof; it matters only for a = a\* itself), so V_a(1/r) and V_a(h) do not increase with a. Hence
- r>1, w<1/(1+r): the good rates are exactly 0<a<=a\* for one number a\*<1/r (the set could be empty; it was not in the cases computed).
- r<1, 1/2<w<1/(1+r), r>0.618: the bad rates are exactly a\*<a<r^2+r-1 (possibly none). From r^2+r-1 on bold play is optimal again.

| r | w | 1/(1+r) | a\* | bad range |
|---|---|---|---|---|
| 2 | 0.33 | 0.3333 | 0.0023076 | (a\*, 2) |
| 2 | 0.30 | 0.3333 | 0.0197598 | (a\*, 2) |
| 2 | 0.25 | 0.3333 | 0.0489030 | (a\*, 2) |
| 1.5 | 0.39 | 0.4 | 0.0148433 | (a\*, 1.5) |
| 3 | 0.24 | 0.25 | 0.0037152 | (a\*, 3) |
| 0.8 | 0.555 | 0.5556 | 0.0057534 | (a\*, 0.44) |
| 0.8 | 0.53 | 0.5556 | 0.2214879 | (a\*, 0.44) |
| 0.9 | 0.51 | 0.5263 | 0.1782580 | (a\*, 0.71) |

(a\* from exact enclosures and bisection.) For all 12 computed pairs an exact search with one changed stake finds no violation at 0.97a\* and finds one at 1.03a\*. `crit.py`.

## 6. Checks
- `exact.py` (fractions, straight from the definition of the game, no use of C): 335 parameter sets with r<1 where the theorem says "optimal", about 115,000 single-stake deviations compared exactly: none beats bold play, 85 undecided because the expansion was cut off.
  Where it says "not optimal": violations found in 73 of 90 sets (the others need longer plans than searched).
- `exact2.py` (fractions): formula of Section 2 on 21,280 parameter sets, r from 0.3 to 4; r>1: 84 sets predicted optimal, no violation; 236 predicted not optimal, violation in 235.
- `lem.js` (floating point): every inequality of Section 3 on 830 parameter sets, 4000 random points each. No failure. `near.js`: 111 strictly subfair sets just on the good side of the threshold. No failure.
- `lem2.js` (floating point): every inequality of Section 4 on 296 sets with (B), 117 of them with r>1, 55 close to the threshold. No failure.
- `rgt1b.js`: first scan for r>1. It also shows that (U) is false for r>1, which is why Section 4 is a different proof.

## 7. What is cited, what is not covered
- Cited: bold play is optimal in a fair or unfavourable casino when prices do not rise (Dubins and Savage 1965; taken from the 2005 paper, the book was not read). It is used only for an unfavourable casino with w > 1/2. For the fair casino and for w ≤ 1/2 nothing is cited. The Lean proof in [lean](lean) proves this theorem as well (for casinos with one kind of bet), so nothing has to be cited any more; `lean/README.md` lists where it is shorter than the text above.
- Not covered: favourable casinos, apart from the remark at the end of Section 4; the best plan where bold play is not optimal; a closed formula for a\*.
