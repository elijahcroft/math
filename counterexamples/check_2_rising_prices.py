"""Bold play when prices rise: a more careful first bet wins more often.   Run: python check_2_rising_prices.py
Exact fractions, no packages needed. Money is counted in units of the current price, so the goal is always 1."""
from fractions import Fraction as F

def bold(money, r, a, w, bets=60):
    """chance that bold play reaches the goal: a lower and an upper bound (they differ by what is open after 60 bets)"""
    low, reach = F(0), F(1)
    for _ in range(bets):
        if money >= 1: return low + reach, low + reach
        if money <= 0: return low, low
        need = (1 + a - money) / r                     # stake that reaches tomorrow's price 1+a exactly
        if need <= money:                              # enough money: win now, or go on with what is left
            low += reach * w; reach *= 1 - w; money = (money - need) / (1 + a)
        else:                                          # stake everything
            reach *= w; money = money * (1 + r) / (1 + a)
    return low, low + reach

def careful(money, stake, r, a, w):
    assert 0 < stake <= money
    win, lose = (money + r * stake) / (1 + a), (money - stake) / (1 + a)
    return w * bold(win, r, a, w)[0] + (1 - w) * bold(lose, r, a, w)[0]

cases = [("r < 1, fair casino        ", F(4, 5), F(1, 50), F(5, 9),     F(139009, 253125), F(294491, 810000)),
         ("r < 1, unfavourable casino", F(4, 5), F(1, 50), F(111, 200), F(139009, 253125), F(294491, 810000)),
         ("r > 1, fair casino        ", F(2),    F(1, 20), F(1, 3),     F(147, 500),       F(1323, 8000))]
for name, r, a, w, money, stake in cases:
    assert w <= 1 / (1 + r)                            # no bet is favourable
    c, b = careful(money, stake, r, a, w), bold(money, r, a, w)[1]
    print(f"{name}: careful first bet wins with chance at least {float(c):.6f}, bold play at most {float(b):.6f}")
    assert c > b
print("BOTH CONJECTURES BROKEN: bold play is not the best plan here.")
