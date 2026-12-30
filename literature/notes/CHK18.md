# CHK18: Normal bandits of unknown means and variances

| | |
|---|---|
| Work | W. Cowan, J. Honda, M. N. Katehakis, *Normal Bandits of Unknown Means and Variances*, Journal of Machine Learning Research 18(154):1–28, 2018 (see `bibliography.json`) |
| Identifiers | JMLR PDF https://jmlr.org/papers/volume18/15-154/15-154.pdf (header "Journal of Machine Learning Research 18 (2018) 1-28 Submitted 4/15; Revised 8/15; Published 4/18"); arXiv:1504.05823 (v2, 3 Jun 2015, a longer title, read for comparison) |
| Read | JMLR PDF: page images of pp. 7–8 (§2: Proposition 3, Theorems 4–6 with (17)–(22), the proof of Theorem 5); text layer of the numbered statements (Conjecture 1, Theorem 2, Propositions 3, 7–9). arXiv v2 PDF: text layer of the numbered statements (Proposition 2, Theorems 3–5, Propositions 6–8) |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03. Earlier readings: see `index.md` |

## Results

Normal arms with unknown means $\mu_i$ and variances $\sigma_i^2$; $\Delta_i=\mu^*-\mu_i$; the policy $\pi_{\mathrm{CHK}}$ (an index policy, §1);
$\mathbb M_{BK}(\underline\mu,\underline\sigma^2)=\sum_{i:\mu_i\ne\mu^*}\frac{2\Delta_i}{\ln(1+\Delta_i^2/\sigma_i^2)}$ (Proposition 7 of the JMLR version, (45)).

**Numbering.** The JMLR version numbers the main results one higher than arXiv v2:

| Statement | JMLR (2018) | arXiv v2 (2015) |
|---|---|---|
| finite-horizon bound, for all $n\ge3N$, $\varepsilon\in(0,1)$ | Theorem 4, (17) | Theorem 3, (13) |
| asymptotic optimality, $\lim R/\ln n=\mathbb M_{BK}$ | Theorem 5, (18) | Theorem 4, (14) |
| $R\le\mathbb M_{BK}\ln n+O((\ln n)^{3/4}\ln\ln n)$, explicit | Theorem 6, (21)–(22) | Theorem 5 |
| Conjecture 1 is false | Proposition 9 | Proposition 6 |

- **Theorem 4 (JMLR, p. 7, page image), verbatim.** "For policy $\pi_{CHK}$ as defined above, under any choice of bandit
  parameters, the following bounds hold for all $n\ge3N$ and all $\varepsilon\in(0,1)$:
  $$R_{\pi_{CHK}}(n)\le\sum_{i:\mu_i\ne\mu^*}\Biggl(\frac{2\ln n}{\ln\Bigl(1+\frac{\Delta_i^2}{\sigma_i^2}\frac{(1-\varepsilon)^2}{(1+\varepsilon)}\Bigr)}+\sqrt{\frac\pi{2e}}\frac{8\sigma_*^3}{\Delta_i^3\varepsilon^3}\ln\ln n+\frac8{\varepsilon^2}+\frac{8\sigma_i^2}{\Delta_i^2\varepsilon^2}+3\Biggr)\Delta_i.\qquad(17)"$$
- **Theorem 5 (JMLR, p. 7, page image), verbatim.** "For a policy $\pi_{CHK}$ as defined above, $\pi_{CHK}$ is asymptotically optimal
  in the sense that for any choice of bandit parameters, $\lim_{n\to\infty}\frac{R_{\pi_{CHK}}(n)}{\ln n}=\mathbb M_{BK}(\underline\mu,\underline\sigma^2)$. (18)" Proof: (17), the
  infimum over $\varepsilon$, and the lower bound (7).
- **Theorem 6 (JMLR, p. 8, page image), verbatim.** "For a policy $\pi_{CHK}$ as defined above,
  $R_{\pi_{CHK}}(n)\le\mathbb M_{BK}(\underline\mu,\underline\sigma^2)\ln n+O((\ln n)^{3/4}\ln\ln n)$, and more concretely
  $R_{\pi_{CHK}}(n)\le M^0_{CHK}\ln n+M^1_{CHK}(\ln n)^{3/4}\ln\ln n+M^2_{CHK}(\ln n)^{3/4}+M^3_{CHK}(\ln n)^{1/2}+M^4_{CHK}$, (21)" with
  $M^0_{CHK}=\mathbb M_{BK}$, $M^1_{CHK}=64\sqrt{\frac\pi{2e}}\sum_{i:\mu_i\ne\mu^*}\frac{\sigma_*^3}{\Delta_i^2}$, $M^2_{CHK}=10\sum_{i:\mu_i\ne\mu^*}\frac{\Delta_i^3}{(\sigma_i^2+\Delta_i^2)(\ln(1+\Delta_i^2/\sigma_i^2))^2}$,
  $M^3_{CHK}=32\sum_{i:\mu_i\ne\mu^*}(\Delta_i+\frac{\sigma_i^2}{\Delta_i})$, $M^4_{CHK}=3\sum_{i:\mu_i\ne\mu^*}\Delta_i$ (22).

## Techniques

Two-sided probability bounds for $\delta+\sqrt U\sqrt{k^{2/p}-1}<Z$ with $Z$ normal and $U$ chi-squared (Proposition 3 of
the JMLR version, (16)), on which the finite-horizon bound rests.

## Where Incognita uses it

- `papers/P005-bounded-kurtosis/paper.tex`: `\citep[Theorem~5]{CHK18}` for the index policy attaining the
  Gaussian unknown-variance constant: with the JMLR numbering of the entry, Theorem 5 is the asymptotic
  optimality (18), as P005 uses it.
- `roadmaps/StochasticBandits/KNOWN.md`, K15 (checked 2026-12-03): its "[CHK18, Theorem 4]" (the limit) and
  "[CHK18, Theorem 5]" (the $(\ln n)^{3/4}\ln\ln n$ bound) follow arXiv v2, as K15 says. In the JMLR version, the version of
  the entry, they are Theorems 5 and 6 (the "JMLR numbering to be checked" of K15).
- `papers/P019-sequential-to-batched/`: Theorem 5 (JMLR numbering) as the node `cite:CHK18-thm5`; the policy (13) is the box of the Gaussian experiment.
