# Dominance of Balanced over Exceeding Zagreb Graphs

Preprint and verification repository by Nathan Orlando Gowda (Universitas Padjadjaran), proving the asymptotic and large-$n$ case ($n \ge 148$) and small-$n$ census ($n \le 9$) of Conjecture 2.6 of Horoldagva and Das (*MATCH Commun. Math. Comput. Chem.* **85**, 295–301, 2021; `arXiv:2305.05878`), that $|A_n| < |B_n|$. **Partial result:** the conjecture is proved for all $n \le 9$ and all $n \ge 148$ (and $|A_n^{\mathrm{lab}}| < |B_n^{\mathrm{lab}}|$ for all $n \ge 112$); the finite intermediate range $10 \le n \le 147$ remains open.

## Verification Status Table

| Result in Paper | Status | Notes on Coverage |
|---|---|---|
| **Theorem 2.1 & Corollary 2.2** (Centered quadratic identity $n M_2 - m M_1 = \delta^\top(mI + \frac{n}{2}A)\delta$ and spectral barrier $\lambda_{\min}(A - p(J-I)) < -p(n-2)$) | PROVEN BY HAND; CHECKED IN LEAN 4 | Formalized for arbitrary symmetric zero-diagonal matrices over any (ordered) commutative ring in `lean/ZagrebIdentity.lean`. |
| **Theorem 3.1** (Spectral-entropy upper bound $|A_n^{\mathrm{lab}}| \le 2^{0.61431\binom{n}{2}+O(n\log n)}$) | PROVEN BY HAND; CHECKED BY COMPUTER (threshold arithmetic) | $\varepsilon$-net + sub-Gaussian variance proxy proved analytically; numerical threshold inequalities checked in Python. Not formalized in Lean. |
| **Theorem 4.1** (Four-tuple block-regular injection lower bound $|B_n| \ge 2^{\binom{n}{2}-O(n\log n)}$) | PROVEN BY HAND; CHECKED IN LEAN 4 (even injection & Hölder); CHECKED BY COMPUTER | Discrete fourth-power Hölder inequality and injectivity/regularity of the even four-tuple construction are formalized in Lean 4; odd-order extension and asymptotic entropy counting are proved analytically and tested in Python. |
| **Theorem 5.1** ($|A_n| < |B_n|$ and $|A_n^{\mathrm{conn}}| < |B_n^{\mathrm{conn}}|$ for all $n \ge 148$; labeled for $n \ge 112$) | PROVEN BY HAND; CHECKED BY COMPUTER ($148 \le n \le 350$) | Closed-form asymptotic bound proved for $n \ge 260$; finite range $148 \le n \le 350$ verified in Python. Range $10 \le n \le 147$ remains open. |
| **Theorem 6.1** (Two-sided binary entropy bracket $[0.3586, 0.6143]$ for $A_n$) | PROVEN BY HAND; CHECKED IN LEAN 4 (rational witness) | Three-block rational witness verified in Lean 4; Hoeffding concentration argument proved analytically. |
| **Table 2** (Exhaustive unlabeled census for $2 \le n \le 9$: $|A_n|=0$ for $n\le 8$, $|A_9|=1 < |B_9|=32$) | CHECKED BY COMPUTER; CHECKED IN LEAN 4 ($K_{1,5}\cup K_3 \in A_9$) | Full census of $288{,}266$ graphs run in Python; $K_{1,5}\cup K_3 \in A_9$ verified in Lean 4. |

## Files

- [`paper/zagreb_index_dominance.tex`](paper/zagreb_index_dominance.tex) and [`paper/zagreb_index_dominance.pdf`](paper/zagreb_index_dominance.pdf): Manuscript with self-contained proofs.
- [`lean/ZagrebIdentity.lean`](lean/ZagrebIdentity.lean): Lean 4.36.0 core verification (no external packages). Covers the centered quadratic identity, spectral barrier, fourth-power Hölder inequality, even four-tuple block-regular injection, and rational witnesses. Does **not** formalize the $\varepsilon$-net/sub-Gaussian upper bound, the odd-order block injection, or the exhaustive $n \le 9$ census.
- [`code/verify_zagreb_dominance.py`](code/verify_zagreb_dominance.py): Independent Python verification suite.

## Reproduction

```bash
lean lean/ZagrebIdentity.lean
python code/verify_zagreb_dominance.py
```

## Disclosure

AI tools were used to assist with the computations, verification code, and drafting. The author takes full responsibility for the content.
