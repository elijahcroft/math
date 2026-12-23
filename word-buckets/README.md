# A word list that catches 3 errors need not catch 4

**In plain words.** To compare DNA pieces quickly one puts them into buckets, each labelled with a word. Two words with at most r typing errors between them (letters inserted, deleted or changed) should share a bucket whose label is within r errors of both. A list B of labels that achieves this for all words of length n is called (r,r)-guaranteed. K. Chen and M. Shao (Algorithms for Molecular Biology 18 (2023) 7, [arXiv:2206.03097](https://arxiv.org/abs/2206.03097), Conjecture 1) conjectured that every (r,r)-guaranteed list is also (r+1,r+1)-guaranteed. They prove it for r = 1, and that r always implies r+2.

**Counterexample** (two letters, length 8, r = 3), 16 words:

    AAACAACC AACAAAAC AACACACC AACCACCC AACCCCAC ACAAAACC ACCCAAAC ACCCCACC
    CAAAACAA CAAACCCA CACCCCAA CCAAACAA CCAACAAA CCACACAA CCACCCCA CCCACCAA

- All 17,516 pairs of words within 3 errors of each other share a word of the list.
- Among the 27,563 pairs within 4 errors exactly one fails: **AACCAACC and CCAACCAA**.

**When it holds.** For every even r: an odd number r+1 of errors between words of equal length contains a changed letter. Leave this change out: this gives a word m within r of s and at distance 1 from t. A common word v of s and m is within r of s and within r+1 of t. So only odd r ≥ 3 can fail. For r = 3 and two letters there is no failure up to length 7 (complete search), and there are also failures with three and four letters at length 6.

`check.py` (edit distances by the usual table) and `lsb_check.py` (by walking through single errors) confirm the example. `lsb.js` is the search. Found by one Claude Opus 5.6, checked by another. **Newness (23 December 2026):** no earlier proof or disproof found, in web search, in the register of deposited papers (DataCite) and in the later papers of the group. K. Chen's thesis was not found. Not peer reviewed. For practice: a list tested for one number of errors has to be tested again for the next.
