# AMM21: corralling stochastic bandit algorithms

| | |
|---|---|
| Work | R. Arora, T. V. Marinov, M. Mohri, *Corralling Stochastic Bandit Algorithms*, AISTATS 2021, PMLR 130, 2116–2124 |
| Identifiers | arXiv 2006.09255 (v3, 28 Feb 2021) |
| Read | arXiv v3 PDF, text layer: abstract; §1 (contributions); §2; §3 (Theorem 3.1, statement); §4 up to Theorem 4.2 and the remark after it; §5 up to Theorem 5.3 (statements). Not read: the proofs, §4.1, §6, §7, the appendices. PMLR PDF, text layer: statements of Theorems 3.1 and 4.2; Theorems 5.2 and 5.3 found at the same numbers |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 (arXiv); Claude Opus 5.6 (bibliographer), 2027-01-02 (published version) |

## Results

- **Setting.** A master picks one of $K$ base algorithms at each round and sees the reward, not the arm. The best arm of the best algorithm has a gap $\Delta_i>0$ to the best arm of each other algorithm.
- **Theorem 3.1.** Base algorithms: successive elimination with a random parameter, all with a regret bound $\tilde O(1/\Delta)$, $\Delta>\omega(T^{-1/4})$. With probability $1/4$ over the parameter, any corralling strategy has a regret $\tilde\Omega(\sqrt T)$.
  Reason: no regret guarantee at all times, so a good algorithm in a bad phase cannot be told from a bad one.
- **Theorem 4.2 (UCB-C).** If $\mathbb E[R_i(t)]\le\sqrt{\alpha k_it\log t}$ for every base algorithm, then
  $\mathbb E[R(T)]\le O\big(\sum_{i\ne i^*}\frac{k_i\log(T)^2}{\Delta_i}+\log(T)\,\mathbb E[R_{i^*}(T)]\big)$. The index uses the bound $\bar R_i$, and $2\log T$ copies of each algorithm.
- **Theorem 5.2.** Mirror descent version for stable algorithms: no $\log T$ in front of $\mathbb E[R_{i^*}(T)]$; the step sizes use upper bounds $\bar R_i$ of the expected regrets.

## Where Incognita uses it

- P021: related work of `thm:insurance`. There the master sees the arms, so a challenger is an arm, and no bound for the base learner is needed. No proof uses it.
