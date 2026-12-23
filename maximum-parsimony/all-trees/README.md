# Exhaustive search: three changes, 12 to 14 species

For every tree shape T with n leaves the program goes through **all** binary trees on the same leaves (branch and bound) and lists those whose total score on A_3(T) is at most that of T. Result: only T itself, for every shape.

| species | tree shapes | trees as good as T, other than T | output |
|---|---|---|---|
| 12 | 37 | none | [12_species.txt](12_species.txt) |
| 13 | 66 | none | [13_species.txt](13_species.txt) |
| 14 | 135 | none | [14_species.txt](14_species.txt) |

**How it works.** Leaves are inserted one by one. The score of a partial tree, on the characters restricted to the leaves inserted so far, never goes down when leaves are added, so a branch is cut as soon as this score exceeds the score of T. All numbers are whole numbers.
**Programs.** `bb.js` (Node, all shapes) and `bb.py` (Python with `pars.py`, written separately, much slower). The Python program was run for two shapes with 13 and two with 14 species and visited exactly the same number of trees: [13_species_python.txt](13_species_python.txt), [14_species_python.txt](14_species_python.txt).
**Run.** `python shapes.py 14` writes the tree shapes, then `node bb.js 14 3 0 1` treats the first shape (2 to 5 minutes for each).
