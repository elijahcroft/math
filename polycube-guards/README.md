# Guards in buildings made of cubes (partial result)

**In plain words.** A building is made of m equal cubes glued face to face. A guard occupies one cube and watches every spot that can be seen in a straight line from some point of it, without leaving the building. How many guards are always enough? V. Pinciu ("Art gallery theorems for polyhypercubes", Fall Workshop on Computational Geometry 2015, Conjecture 1) gives a formula for every dimension and proves it in the plane.

**Result: no counterexample among small buildings.**
- In every dimension d ≥ 3 the formula is enough for all buildings with at most 12d + 6 cubes. Proof by hand: [proof.md](proof.md).
- In three dimensions it is enough for all buildings with at most 55 cubes. Proof by hand together with a computer search over cases.
- Open: d = 3 from 56 cubes on, and d ≥ 4 from 12d + 7 cubes on. The question itself is **not settled**; the finder believes that the conjecture is true.

**How far this is checked.** Written by one AI agent. A second model has read only the first and shortest theorem (up to 6d + 3 cubes) and found no error. The last step for three dimensions (43 cubes never need 13 guards, 8,297,718 cases) was done by one program only, `programs/glueT.js`, with a list of cases derived by hand. That the number in the formula is really needed is a theorem of Pinciu, cited from the abstract of his 2015 paper.

**Newness.** Web searches and one query of the register of deposited papers found no proof or disproof. The full 2015 paper and a later abstract by Pinciu ("Guarding polyforms") could not be opened. A modest result on a small conjecture; not peer reviewed.
