# LAR24: the Pareto frontier of adaptivity for causal bandits

| | |
|---|---|
| Work | Z. Liu, I. Attias, D. M. Roy, *Causal Bandits: The Pareto Optimal Frontier of Adaptivity, a Reduction to Linear Bandits, and Limitations around Unknown Marginals*, ICML 2024, PMLR 235, 30647–30668 |
| Identifiers | arXiv 2407.00950 (v1, 1 Jul 2024) |
| Read | arXiv v1 PDF, text layer: abstract; end of §2 (Definition 2.1, §2.1, Remark 2.2); §3 whole (Definition 3.1, Theorem 3.2, Algorithm 1, Definition 3.3, Proposition 3.4, Theorem 3.5, Corollary 3.6, Theorem 3.7); first lines of §4. Not read: the proofs, the rest. PMLR PDF, text layer: Theorem 3.2, same number and statement |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 (arXiv); Claude Opus 5.6 (bibliographer), 2027-01-02 (published version) |

## Results

- **Setting.** Finitely many arms $\mathcal A$; after each pull a context $Z\in\mathcal Z$ is observed, whose law given the arm is known.
  The environment is *conditionally benign* if the law of $Y$ given $Z$ does not depend on the arm (Definition 2.1).
- **Theorem 3.2.** A pair of rates $(R_1,R_2)$ (benign environments, all environments) with $R_1\ge\sqrt{|\mathcal Z|T}$, $R_2\ge\sqrt{|\mathcal A|T}$ and
  $R_1R_2\ge|\mathcal A|T$ is realizable up to $C\log T$. Conversely, a realizable pair has $R_2>c'T$ or $R_1R_2\ge c|\mathcal A|T$.
- **Corollary 3.6.** With $R_1=\sqrt{|\mathcal Z|T}$, the price is a factor $\sqrt{|\mathcal A|/|\mathcal Z|}$ in the worst case.
- **Theorem 3.7.** Lower bound: for all $\mathcal A,\mathcal Z,T$ "there exists a conditionally benign environment". The laws of $Z$ given the arm are
  chosen by the bound, so it is not stated for each given structure.

## Techniques

- Upper bound: dynamic balancing of two base learners (Cutkosky et al. 2021), C-UCB or phased elimination, and UCB.
- Reduction of benign causal bandits to linear bandits with features the laws of $Z$ (§4).

## Where Incognita uses it

- P021: related work and comparison with `thm:insurance` and `thm:structure-worst`. No proof uses it.
