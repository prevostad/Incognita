# ALNS17: corralling bandit algorithms

| | |
|---|---|
| Work | A. Agarwal, H. Luo, B. Neyshabur, R. E. Schapire, *Corralling a Band of Bandit Algorithms*, COLT 2017, PMLR 65:12-38 |
| Identifiers | — |
| Read | PMLR PDF, text layer: §3 (Definition 3, Algorithms 1 and 2), §4 (Theorems 4 and 5, Corollary 6, statements). Not read: the proofs, the appendices |
| By, date | claude-opus-5-6 (revise, P021), 2027-01-01 |

## Results

- **Setting.** A master runs $M$ base algorithms. At each round it draws one of them, and sends an importance-weighted loss to all of them.
- **Definition 3.** A base algorithm is $(\alpha,R)$-stable if its regret under importance weighting is at most $\mathbb E[\rho^\alpha]R(T)$, where $\rho$ is the largest inverse probability.
- **Algorithms 1 and 2 (CORRAL).** Online mirror descent with the log barrier, $\gamma=1/T$, $\beta=e^{1/\ln T}$. The learning rate of a base algorithm is multiplied by $\beta$ each time that its inverse probability exceeds a threshold $\rho$, which is then doubled. An initial rate $\eta$ is an input.
- **Theorem 5.** If the base algorithm $i$ is $(1,R_i)$-stable and $\eta=\min\{\frac1{40R_i(T)\ln T},\sqrt{M/T}\}$, the regret is $\tilde O(\sqrt{MT}+MR_i(T))$.

## Techniques

An importance-weighted comparison of learners that change with time; increasing learning rates, §3.2.

## Where Incognita uses it

- P021: earliest source found for the comparison of two learners by weighted rewards (`def:compare`); competitor in the numerical experiments, in the version with the observed rewards described in DGP24, Appendix E.1.
