# Kol21: Universal strategies for the two-alternative big data processing

| | |
|---|---|
| Work | A. V. Kolnogorov, *Universal strategies for the two-alternative big data processing*, J. Phys.: Conf. Ser. 2052 (2021) 012020 |
| Identifiers | DOI 10.1088/1742-6596/2052/1/012020 |
| Read | whole (IOP PDF, 6 pages, text layer). **The displayed formulas are lost in the extraction**: everything below comes from the running text |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-24 |

## Results

The paper has no numbered theorem; it is an exposition with numerics. Gaussian two-armed bandit, batches, minimax risk computed as the
Bayes risk of a worst-case prior by the "main theorem of the game theory" (4), which is quoted without hypotheses.

- **§1, (5).** Vogel's asymptotic minimax theorem for the Bernoulli two-armed bandit, with Bather's lower bound (quoted).
- **§3, universality of batch strategies, argued.** By the central limit theorem, batch strategies built for Gaussian incomes can be used
  for a wide class of incomes; the minimax risk then depends only on the number of data and on the variances, which can be estimated on a
  short initial stage. Simulations for Poisson incomes (figure 2). No proof of a limit.
- **§4, limiting description.** Close alternatives, invariant recursion, second-order PDE (13)–(14), as in [Kol20].
- **§5, Bernoulli against Gaussian, claimed.** It refers to [Kol20] (its [10]): for a specially chosen prior, the normalized Bayes risk of
  the Bernoulli two-armed bandit satisfies the same PDE as the Gaussian one with the worst-case prior. "Since minimax risk is not less than
  any Bayesian, this means that minimax risk corresponding to the optimal one-by-one data processing of Bernoulli two-armed bandit is not
  less than minimax risk of Gaussian two-armed bandit which describes batch data processing." Then: "it is true for exponential and
  Poissonian two-armed bandits, too" (no derivation).

The derivation in [Kol20, §6] assumes that the solution is smooth (`notes/Kol20.md`), so the claim of §5 is formal.

## Techniques

Central limit theorem for batches; variances estimated on an initial stage; a prior for the Bernoulli bandit chosen to give the Gaussian
limiting equation (§5, from [Kol20, §6]).

## Where Incognita uses it

`catalogue/attribution/P001.md`: for $K=2$, the claim that the Bernoulli minimax constant is at least the Gaussian one. The paper P001 does
not cite it (version 7).
