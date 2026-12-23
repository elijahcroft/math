# Six 3x6 pieces on an 18x18 board that leave no room for a seventh. Pieces: (left column, top row, width, height).
P = [(2,5,6,3), (2,13,6,3), (5,2,6,3), (5,10,6,3), (13,2,3,6), (13,10,3,6)]
cells = [{(x+i, y+j) for i in range(w) for j in range(h)} for x, y, w, h in P]; full = set().union(*cells)
assert len(full) == 6*18 and all(0 <= a < 18 and 0 <= b < 18 for a, b in full), 'pieces overlap or stick out'
free = [(x, y, w, h) for w, h in ((6,3), (3,6)) for x in range(19-w) for y in range(19-h) if not any((x+i, y+j) in full for i in range(w) for j in range(h))]
print('places where another piece would fit:', free, 'of', 2*13*16)
for y in range(18): print(''.join('ABCDEF'[[k for k in range(6) if (x, y) in cells[k]][0]] if (x, y) in full else '.' for x in range(18)))
