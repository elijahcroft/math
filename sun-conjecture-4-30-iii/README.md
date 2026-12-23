# Sun's Conjecture 4.30(iii) fails at m = 1, n = 2

Elijah Croft, December 22, 2026. Found with computational help from Claude (Anthropic). Not peer reviewed.

In "Conjectures on representations involving primes" (arXiv:1211.1588; Springer Proc.
Math. Stat. 220, 2017), let p⁽¹⁾_n = p_n and p⁽ᵐ⁺¹⁾_n = p⁽ᵐ⁾ at index p_n, and
R_m(n) = (p⁽ᵐ⁾_{n+1})^(1/(n+1)) / (p⁽ᵐ⁾_n)^(1/n). Sun claims, for all m, n ≥ 1,
R_{m+1}(n) < R_m(n) < 1.

At m = 1, n = 2: R₁(2) = 5^(1/3)/3^(1/2) ≈ 0.98726, R₂(2) = 11^(1/3)/5^(1/2) ≈ 0.99459,
so R₂(2) > R₁(2). Raising to the 6th power: **11² · 3³ = 3267 > 3125 = 5² · 5³.**

This is an edge case (probably a missing "n ≥ 3"): for m = 1 it is the only failure up
to n ≈ 5.3 × 10⁷ (super-primes up to 2.4 × 10¹⁰), and m = 2, 3 have no failures up to
n = 1500 (`small430_output.txt`).

Files: `small430.py` (small cases, exact), `super.c` (long search) and their saved outputs.
No earlier report was found in the places searched, which is not a proof that there is none.
