# Super-Exponential Dominance of Balanced over Exceeding Zagreb Graphs

**Asymptotic and Effective Resolution of the Horoldagva–Das Conjecture ($|A_n| < |B_n|$)**

- **Author:** Nathan Orlando Gowda (Universitas Padjadjaran, Indonesia; ORCID `0009-0008-6953-8905`)
- **Target Conjecture:** Horoldagva & Das, *On Zagreb indices of graphs*, *MATCH Commun. Math. Comput. Chem.* **85** (2021), 295–301 (`arXiv:2305.05878`), Conjecture 2.6 ($|A_n| < |B_n|$).

## Summary of Main Results

For simple non-empty graphs of order $n$ and size $m$, partition $\mathcal{G}_n$ into
$$A_n = \left\{G : \frac{M_1(G)}{n} > \frac{M_2(G)}{m}\right\}, \quad B_n = \left\{G : \frac{M_1(G)}{n} = \frac{M_2(G)}{m}\right\}, \quad C_n = \left\{G : \frac{M_1(G)}{n} < \frac{M_2(G)}{m}\right\}.$$

1. **Exact Centered Quadratic-Form Identity & Spectral Barrier:** Every graph $G$ satisfies $n M_2(G) - m M_1(G) = \delta^\top (m I + \frac{n}{2}A)\delta$ ($\delta = d - \bar{d}\mathbf{1}$), so every $G \in A_n$ of edge density $p = m/\binom{n}{2}$ obeys $\lambda_{\min}(A - p(J-I)) < -p(n-2)$.
2. **Spectral-Entropy Upper Bound:** Conditioning on $m$ with an $\varepsilon$-net and the optimal Bernoulli$(p)$ sub-Gaussian variance proxy yields $|A_n| \le |A_n^{\mathrm{lab}}| \le 2^{0.61431 \binom{n}{2} + O(n\log n)}$ (and $2^{0.63170 \binom{n}{2} + O(n\log n)}$ using Hoeffding's lemma alone).
3. **Elementary Full-Entropy Regular-Graph Lower Bound:** An explicit four-tuple block-regular injection $(H_1, H_2, U, L) \mapsto G(H_1, H_2, U, L)$ combined with discrete fourth-power Hölder's inequality proves $|B_n| \ge 2^{\binom{n}{2} - O(n\log n)}$ for all even and odd orders $n \ge 6$ without invoking asymptotic regular-graph enumeration.
4. **Asymptotic & Effective Resolution:** Both $|A_n| < |B_n|$ and $|A_n^{\mathrm{conn}}| < |B_n^{\mathrm{conn}}|$ hold unconditionally for all $n \ge 148$ (and $|A_n^{\mathrm{lab}}| < |B_n^{\mathrm{lab}}|$ for all $n \ge 112$), with super-exponential dominance $|A_n|/|B_n| \le \exp(-0.1336\,n^2 + O(n\log n)) \to 0$.
5. **Two-Sided Entropy Bracket & Small-Order Census:** A three-block construction $K_{n_L,n_R} \cup H$ proves $|A_n| \ge 2^{0.3586 \binom{n}{2} - o(n^2)}$, pinning the binary entropy rate of $A_n$ to $[0.3586, 0.6143]$. Exhaustive enumeration over all $288{,}266$ unlabeled graphs of order $n \le 9$ confirms $|A_n| = 0$ for $n \le 8$ and $|A_9| = 1 < |B_9| = 32$ with unique graph $K_{1,5} \cup K_3$. The intermediate finite range $10 \le n \le 147$ remains open.

## Repository Contents

- `paper/zagreb_index_dominance.tex` / `paper/zagreb_index_dominance.pdf` — Full manuscript with self-contained proofs.
- `lean/ZagrebIdentity.lean` — Lean 4.36.0 formalization of the quadratic-form identity, spectral barrier, fourth-power Hölder inequality, four-tuple block-regular injection (injectivity and regularity), and rational witnesses.
- `code/verify_zagreb_dominance.py` — Independent Python verification suite (exhaustive census $2 \le n \le 9$, spectral barrier, block-regular injection, and finite-$n$ threshold certification).

## Reproduction

```bash
# Run Lean 4 formal verification
lean lean/ZagrebIdentity.lean

# Run Python verification suite (takes ~20s)
python code/verify_zagreb_dominance.py
```
