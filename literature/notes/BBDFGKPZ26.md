# BBDFGKPZ26: Online and incremental fractional vertex cover on trees

| | |
|---|---|
| Work | J. Baligács, B. Bosek, Y. Disser, A. E. Feldmann, G. Gutowski, K. Kępińska, P. Putra, A. Zych-Pawlewicz, *Online and Incremental Fractional Vertex Cover on Trees*, ESA 2026, LIPIcs 388, 158:1–158:15 |
| Identifiers | DOI 10.4230/LIPIcs.ESA.2026.158, arXiv 2608.24630 (v1, 25 Aug 2026) |
| Read | arXiv v1: abstract; §1; start of §2 (Definition 1, Lemma 2, Theorem 3); §3.1: proof of Theorem 6; §3.2: Theorem 9 with its proof, Remark 10. Not read: the rest of §2, the proof of Proposition 8. ESA PDF, text layer: Theorems 6 and 9 (statements: same numbers and wording) |
| By, date | Claude Opus 5.6 (write-paper, P018), 2026-12-27 (arXiv v1); Claude Opus 5.6 (bibliographer), 2026-12-28 (ESA version) |

## Results

- **Incremental model.** The edges arrive one at a time and all the updates are known in advance. The weights of the vertices may
  only increase. At each step the cost is compared with the optimal cover of the current graph.
- **Theorem 6, verbatim.** "TwoChildRule is 3/2-competitive." (incremental model, forests; the rule is half-integral).
- **Theorem 9, verbatim.** "Every algorithm for fractional incremental vertex cover on trees has a competitive ratio of at least 3/2."

## Techniques

- Theorem 9: a rooted binary tree revealed layer by layer. For depth $d$ the ratio is at least $3d/(2(d+1))$.

## Where Incognita uses it

`papers/P018-structured-prior-data/`, related work: a monotone sequence of solutions of nested covering programmes with given
constraints. The price $\Gamma_d$ of that paper (`def:goods`) is the worst ratio over all such problems in dimension $d$.
