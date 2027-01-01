# BCL20: model selection over black-box contextual bandit algorithms

| | |
|---|---|
| Work | A. F. Bibaut, A. Chambaz, M. J. van der Laan, *Rate-adaptive model selection over a collection of black-box contextual bandit algorithms*, arXiv 2020 |
| Identifiers | arXiv 2006.03632 (v1, 5 Jun 2020) |
| Read | arXiv PDF, text layer: abstract, §1, Algorithm 1 and the text before it, statement of Theorem 1. Not read: the proofs, the simulations |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 |

## Results

- **Algorithm 1 (EnsBFC).** At the round $t$, an independent Bernoulli draw of probability $p_t$ makes an exploration round, where a base learner drawn uniformly plays. Otherwise the master follows the base learner with the largest cumulative reward at the same internal sample size.
- **Theorem 1.** Under a high-probability regret bound for each base learner, the master has the regret rate of the best one, for suitable $p_t$.

## Where Incognita uses it

- P021: table of the techniques (independent exploration rounds that compare base learners, as in `def:compare`). No proof uses it. The guarantee is a rate, for base learners that all have a regret bound; `thm:general-insurance` assumes nothing on one of them and adds a premium to its regret.
