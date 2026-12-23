# Blocking a board with as few tiles as possible (small)

**In plain words.** Put 3x6 tiles (turning allowed) on an 18x18 board so that no further tile fits, and use as few tiles as possible. Such arrangements are called clumsy packings.

**Source.** "Clumsy packing of polyominoes in finite space" by Miller, O'Connor and Shank ([arXiv:2203.06675](https://arxiv.org/abs/2203.06675), 2022), Question 4.1: they have a packing with 8 tiles "and we think this is an equality".

**Result: 6 tiles are enough, and 5 are not.**

```
..................
..................
.....CCCCCC..EEE..
.....CCCCCC..EEE..
.....CCCCCC..EEE..
..AAAAAA.....EEE..
..AAAAAA.....EEE..
..AAAAAA.....EEE..
..................
..................
.....DDDDDD..FFF..
.....DDDDDD..FFF..
.....DDDDDD..FFF..
..BBBBBB.....FFF..
..BBBBBB.....FFF..
..BBBBBB.....FFF..
..................
..................
```

`check_six_pieces.py` confirms that none of the 416 places for a seventh tile is free. `search.js` and `search.py` (written separately) go through all cases and find nothing with 5 tiles: `node search.js 3 6 18 5`.

Also: Conjecture 4.2 of the paper (a bound for L-shaped pieces) fails as printed, for example for the piece L(1,3), where the bound is 0 and the true value 2. This is probably a misprint: with (a+1) instead of (a+2) in the first denominator it held in all 28 cases tested (`l_pieces.py`, one program).

Found by Claude Fable 5.2, checked by Claude Opus 5.6. A later version of the paper in a student journal (PUMP Journal of Undergraduate Research 7 (2024), 51-68) opens freely; on page 57 it still gives 8 as the value the authors believe to be right. Small result.
