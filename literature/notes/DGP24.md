# DGP24: data-driven online model selection

| | |
|---|---|
| Work | C. Dann, C. Gentile, A. Pacchiano, *Data-Driven Online Model Selection With Regret Guarantees*, AISTATS 2024, PMLR 238:1531-1539 |
| Identifiers | arXiv 2306.02869 |
| Read | arXiv PDF, text layer: §1 to §3.3, Algorithm 1, statements of Theorems 3.1 and 3.2. Not read: the proofs, §4 and after |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 |

## Results

- **Setting.** A meta-learner over $M$ base learners for stochastic decision making. No regret bound of the base learners is given in advance. The regret coefficient of the base learner $i$ after $k$ plays is the largest ratio of its realized regret to $\sqrt k$ so far, or $d_{\min}$ if this is larger.
- **Theorem 3.1 (D3RB).** With high probability the total regret is $\tilde O\big(\bar d_T^\star M\sqrt T+(\bar d_T^\star)^2\sqrt{MT}\big)$, where $\bar d_T^\star$ is the best regret coefficient (monotone version).
- **Theorem 3.2 (ED2RB).** The same form with a sharper coefficient.

## Where Incognita uses it

- P021: related work, comparison with `thm:general-insurance`. There one base learner has a known worst case, the other one is arbitrary, and the guarantee is additive. Here all the base learners are treated alike and the best coefficient is squared. No proof uses it.
