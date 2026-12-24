# 3. Fair timetables: a less important task can need more turns

**The question.** Several tasks take turns in a timetable that repeats for ever. Each has an importance. You want to keep "importance times longest wait" as small as possible for the worst-off task.

**What was believed.** It sounds obvious that some best timetable gives a more important task at least as many turns as a less important one. B. Pessoa, D. Aloise and L. Cabral (2017) stated this as a conjecture and used it to speed up their method.

**What breaks it.** Ten tasks with importance

336, 335, 252, 251, **168, 167, 144**, 126, 112, 63.

In **every** best timetable, of any length, the task of importance 144 gets more turns than the task of importance 168 or the one of importance 167. Here is one of them, 96 slots long:

    1 3 2 4 5 7 1 8 2 3 6 4 1 9 2 7 5 3 1 4 2 10 6 8
    1 3 2 4 5 7 1 9 2 3 6 4 1 7 2 8 5 3 1 4 2 9 6 7
    1 3 2 4 5 10 1 8 2 3 6 4 1 7 2 9 5 3 1 4 2 7 6 8
    1 3 2 4 5 9 1 7 2 3 6 4 1 10 2 8 5 3 1 4 2 7 6 9

Count them: tasks 5 and 6 (importance 168 and 167) get 8 turns each, task 7 (importance 144) gets **9**.

**See it yourself.** `python check_3_fair_timetables.py` (about 15 seconds, whole numbers only). It goes through every possible best timetable.

**Why it matters.** The rule was used as a shortcut in an exact method, and the shortcut can throw away every best answer. We have not shown that any published benchmark result is wrong.

**How sure are we?**
- A short proof plus a complete computer search, repeated by four separately written programs with the same outcome.
- Earlier disproof: none found in two rounds of searching. The conjecture was read in the authors' 2017 report and thesis, not in the 2018 journal article.
- Not peer reviewed.

**Paper.** PDF with the full proof, and all programs: [doi.org/10.5281/zenodo.25587573](https://doi.org/10.5281/zenodo.25587573)

**Source.** B. Pessoa, D. Aloise, L. Cabral, [GERAD report G-2017-37](https://www.gerad.ca/papers/G-2017-37.pdf), Conjecture 1; journal version *Computers & Operations Research* 91 (2018), 121-131. **Full details:** [fair-sequences](../fair-sequences)
