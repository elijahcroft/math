# Referee's own exact library for bold play under inflation (Chen-Shepp-Zame model).
# Model: fortune f in [0,1), stake 0<=s<=f, then fortune (f+r s)/A w.p. w, (f-s)/A w.p. 1-w, A=1+a.
# Goal: fortune >= 1.  Bold stake b(f)=min(f,(A-f)/r).
from fractions import Fraction as F

def bold_step(g, r, A):
    """return (win_fortune, lose_fortune) under bold stake, straight from the definition"""
    b = min(g, (A - g) / r)
    return (g + r * b) / A, (g - b) / A

def Vb(g, r, a, w, depth=80):
    """enclosure (lo,hi) of the bold value at g; exact if the bold orbit dies."""
    A = 1 + a
    sub = w * (1 + r) <= 1
    acc = F(0); c = F(1)
    for _ in range(depth):
        if g >= 1: return acc + c, acc + c
        if g <= 0: return acc, acc
        up, dn = bold_step(g, r, A)
        # at most one of the two branches is non-terminal
        if up >= 1:
            acc += c * w; c *= (1 - w); g = dn
        else:
            assert dn == 0, (up, dn)
            c *= w; g = up
    if g >= 1: return acc + c, acc + c
    if g <= 0: return acc, acc
    hi = min(F(1), g / A) if sub else F(1)
    return acc, acc + c * hi

def dev(f, s, r, a, w, depth=80):
    """enclosure of: stake s at f, bold afterwards"""
    A = 1 + a
    assert 0 <= s <= f < 1
    u = (f + r * s) / A; d = (f - s) / A
    lu, hu = Vb(u, r, a, w, depth); ld, hd = Vb(d, r, a, w, depth)
    return w * lu + (1 - w) * ld, w * hu + (1 - w) * hd
