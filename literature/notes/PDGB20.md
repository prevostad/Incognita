# PDGB20: regret bound balancing and elimination

| | |
|---|---|
| Work | A. Pacchiano, C. Dann, C. Gentile, P. Bartlett, *Regret Bound Balancing and Elimination for Model Selection in Bandits and RL*, arXiv preprint, 2020 |
| Identifiers | arXiv 2012.13045 (v1, 24 Dec 2020) |
| Read | arXiv v1 PDF, text layer: abstract; §3; §4; §5 up to Table 1 (Theorem 5.1, Lemmas 5.2 and 5.3 with their proofs). Not read: §5.1 and after, the appendices |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 |

## Results

- **Setting.** $M$ base learners, each with a *candidate regret bound* $R_i(n)$, known or observable. A learner is well-specified if its regret is at most $R_i$ at all times, "with high probability".
- **Algorithm 1.** Play the active learner with the least $R_i(n_i)$; eliminate a learner when its average reward plus $R_i(n_i)/n_i$ is below the average reward of another one, with confidence terms.
- **Theorem 5.1.** With probability at least $1-\delta$, the regret is at most a sum over the learners of the *bound* $R_\star$ of any well-specified one, with the ratios $n_i/n_\star$ for the misspecified ones, plus a deviation term.
  The guarantee involves the candidate bound, not the true regret of the base learner.

## Where Incognita uses it

- P021: related work of `thm:insurance`, which needs no candidate bound. No proof uses it.
