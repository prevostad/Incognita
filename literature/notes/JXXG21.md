# JXXG21: double explore-then-commit

| | |
|---|---|
| Work | Tianyuan Jin, Pan Xu, Xiaokui Xiao, Quanquan Gu, *Double Explore-then-Commit: Asymptotic Optimality and Beyond*, COLT, PMLR 134:2584–2633, 2021 |
| Identifiers | arXiv 2002.09174 (v1 21 Feb 2020, v2 19 Nov 2020) |
| Read | ar5iv rendering of the arXiv version, through a page-extraction tool that gives short quotes and stopped at about half of the page (100 000 of 194 439 characters): §1, §3 Theorem 3.3, §4, §5 Theorem 5.1, §6 Theorems 6.1 and 6.3, Remark 6.2, §6.2. Statements only: no proof read, displays (6.1)–(6.3) not transcribed. The PMLR version, whose numbering differs, is not read |
| By, date | Claude Opus 5.6 (revise, P015), 2026-12-24 |

## Results

Numbers of the arXiv version. Two arms, 1-sub-Gaussian rewards, gap $\Delta$, horizon $T$ known, unless stated otherwise. The optimal
asymptotic constant is $2/\Delta$ for the regret, and $1/(2\Delta)$ when $\Delta$ is known.

- **Theorem 3.3** (sequential, gap unknown, $T\Delta^2\ge16e^3$): with first-stage length $T_1=\log^{10}T$, the regret satisfies
  $\lim R/\log T=2/\Delta$ and $R=O(\Delta+\log(T\Delta^2)/\Delta)=O(\Delta+\sqrt T)$: asymptotically, instance-dependently
  and minimax optimal at once.
- **Section 4** ($K$ arms): asymptotic optimality; having the instance-dependent and the asymptotically optimal regret at once is said
  to be open.
- **Theorem 5.1** (anytime, two arms): the limit $2/\Delta$ without knowing $T$.
- **Theorem 6.1** (batched, gap known): the expected number of rounds used by Algorithm 6 is $O(1)$ and its regret is
  asymptotically optimal.
- **Theorem 6.3** (batched, gap unknown): the same two claims for Algorithm 7, with the constant $2/\Delta$.
- **Section 6.2** (discussion): to extend the minimax/instance-dependent and asymptotically optimal Algorithm 3 to batches "is an
  interesting open question".

In the batched results the learner chooses the check times (footnote 1 defines the round complexity). No lower bound for
imposed batches, and no trade-off between the constant and a finite-time bound, was seen in the parts read.

## Techniques

Two exploration stages, each followed by a commitment; the second stage tests the committed arm sequentially against the other one. In
the batched algorithms the second test is made at check times chosen by the learner. Proofs not read.

## Where Incognita uses it

- `papers/P015-optimality-vs-gap-uniformity/`: Section `sec:related` and Table `tab:comparison` (batches chosen by the learner; the
  question of its Section 6.2 for imposed batches).
