# A short proof of the Nouiehed-Ross conjecture on the Feldman bandit

This is the proof that is checked in Lean (`Feldman/Core.lean`). It is a simpler version of the first written proof: no
derivatives, no "generic" weights, no limits. Ties and the values 0 and 1 for alpha and beta need no extra care.

**Notation.** phi is a nondecreasing function of the number of wins (for the conjecture: phi(t) = 1 if t >= k, else 0). Give each arm h
a weight w_h; at the start this is its prior chance. The result b (win or loss) on arm i multiplies w_h by the chance p(h,i,b)
of this result if h is special: alpha or 1-alpha for h = i, beta or 1-beta for h != i. Write w[i,b] for the new weights and
phi[win](t) = phi(t+1), phi[loss] = phi. Let

    U_0(phi, w)     = phi(0) * (sum of all w_h),
    Q_n(phi, i, w)  = sum over b of U_n(phi[b], w[i,b])        (n+1 games left, the first one on arm i, then the best play)
    U_{n+1}(phi, w) = max over i of Q_n(phi, i, w).

U_n(phi, w) is the largest possible expected reward in n games. Put s = alpha - beta. An arm M is *top* if s w_M >= s w_i for all i: the heaviest arm if
alpha > beta, the lightest if alpha < beta, any arm if alpha = beta. This is exactly the greedy rule.

For fixed j write w' for w with a number d added to the weight of j, and D F = F(w') - F(w).

**Claim I(n).** Let M != j be top among the arms other than j, and s d >= 0. Then D Q_n(phi, M, .) <= D Q_n(phi, j, .).
(In words: if j becomes more attractive, "play j first" gains at least as much as "play M first".)

**Claim O(n).** If M is top, then Q_n(phi, M, w) >= Q_n(phi, j, w) for every arm j.

**I(n) implies O(n).** Let j != M and d = w_M - w_j; then s d >= 0. In w' the arms j and M have the same weight, so
Q_n(phi, M, w') = Q_n(phi, j, w') by symmetry. By I(n), Q_n(M, w) - Q_n(j, w) >= Q_n(M, w') - Q_n(j, w') = 0.

**A consequence, B(n).** With j, M, d as in I(n):  D Q_n(M) <= D U_{n+1} <= D Q_n(j).
Proof. M is top among the others for w and for w'. So j or M is top among all arms, and by O(n) U_{n+1} = max(Q_n(j), Q_n(M)) at w and
at w'. If a, b, a', b' are numbers with b' - b <= a' - a, then b' - b <= max(a',b') - max(a,b) <= a' - a.

**Proof of I(n) by induction.**
*n = 0.* D Q_0(phi, i, .) = d * (phi(0) + (phi(1) - phi(0)) * x) with x = alpha for i = j and x = beta for i = M. The difference is
(phi(1) - phi(0)) * s d >= 0.

*From n to n+1.* After any result, the change d is multiplied by a number >= 0, so it keeps its direction.
 (a) First M, result b. Let M' be top among the arms other than j for the weights w[M,b]. By B(n), D U_{n+1}(phi[b], w[M,b]) <= D Q_n(phi[b], j, w[M,b]).
     Sum over b:  D Q_{n+1}(phi, M, .) <= D ("first M, then j, then best play").
 (b) "First M, then j" and "first j, then M" have the same value: the weights and the number of wins afterwards do not depend on the order.
 (c) First j, result b. The weights of all other arms are multiplied by the same number, so M is still top among them. By B(n),
     D Q_n(phi[b], M, w[j,b]) <= D U_{n+1}(phi[b], w[j,b]). Sum over b:  D ("first j, then M, then best play") <= D Q_{n+1}(phi, j, .).
 Together: D Q_{n+1}(M) <= D Q_{n+1}(j). QED

**Theorem.** By O(n), playing a top arm in every game reaches U_n, whichever top arm is taken when there are several, and no strategy gets more than U_n.
With phi(t) = 1 for t >= k this is the conjecture, for every k and n.

**Remark (not checked in Lean).** Only n = 0 uses that games are won or lost. The same proof works if a game on the special arm pays an amount Y with law F and a game on any other
arm pays Y with law G (finitely many amounts), as long as E_F phi(c+Y) >= E_G phi(c+Y) for all totals c that can occur: then always play the heaviest arm. If the inequality is
reversed, play the lightest.
