# GCG17: misspecified linear bandits

| | |
|---|---|
| Work | A. Ghosh, S. Ray Chowdhury, A. Gopalan, *Misspecified Linear Bandits*, Proceedings of the AAAI Conference on Artificial Intelligence 31(1), 2017 |
| Identifiers | DOI 10.1609/aaai.v31i1.11052; arXiv 1704.06880 (v1, 23 Apr 2017) |
| Read | arXiv v1 PDF, text layer: abstract; list of contributions; Theorem 1 and its proof sketch; Theorem 2; §5 opening, Theorem 3 (statement, in part). Not read: the appendix, the rest |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 |

## Results

- **Theorem 1.** An algorithm whose expected regret is $\tilde O(d\sqrt T)$ on every linear instance of dimension $d$ with rewards bounded by $1$ has a regret $\Omega(T)$ on an instance
  where the expected reward of one arm is perturbed. In the proof sketch the number of arms is of order $\sqrt T$.
- **Theorem 3.** RLB tests linearity on $d+1$ arms, then plays OFUL or UCB: linear-type regret if the model is linear, UCB-type regret if the deviation is not sparse.

## Techniques

- An arm that is pulled rarely by pigeonhole, then raised.

## Where Incognita uses it

- P021: related work of `thm:structure-worst`. No proof uses it.
