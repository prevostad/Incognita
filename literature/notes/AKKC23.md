# AKKC23: Finite-time logarithmic Bayes regret upper bounds

| | |
|---|---|
| Work | A. Atsidakou, B. Kveton, S. Katariya, C. Caramanis, S. Sanghavi, *Finite-Time Logarithmic Bayes Regret Upper Bounds*, NeurIPS 2023 (see `bibliography.json`) |
| Identifiers | arXiv:2306.09136 (v3, 22 Jan 2024, read here) |
| Read | arXiv v3 PDF: page image of p. 5 (§4 opening, §4.1: Theorem 1, Corollary 2 and the text after them); text layer of pp. 5–7 (Lemma 3, §4.2 Theorem 4, §4.3 Theorem 5, §4.4 Theorem 6, §5.1). Not read: the appendices (proofs), §5.2–§7 |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03 |

## Results

Setting (§3.1, not read in this session; as recalled in §4.1): $K$-armed Gaussian bandit, factored Gaussian
prior with variance $\sigma_0^2$ per arm and noise variance $\sigma^2$; BayesUCB; $\Delta^\varepsilon_a=\max\{\Delta_a,\varepsilon\}$ the clipped random gap.

- **Theorem 1 (§4.1, p. 5, page image), verbatim.** "For any $\varepsilon>0$ and $\delta\in(0,1)$, the $n$-round Bayes regret of
  BayesUCB in a $K$-armed Gaussian bandit is bounded as
  $$R(n)\le\mathbb E\Bigl[\sum_{a\ne A_*}\frac{8\sigma^2\log(1/\delta)}{\Delta^\varepsilon_a}-\frac{\sigma^2\Delta^\varepsilon_a}{\sigma_0^2}\Bigr]+C\,,$$
  where $C=\varepsilon n+2(\sqrt{2\log(1/\delta)}+2K)\sigma_0Kn\delta$ is a low-order term." For $\varepsilon=\delta=1/n$ the bound is $O(c_\Delta\log n)$.
- **Corollary 2 (p. 5, page image), verbatim.** "Let $\sigma_0^2\ge\frac1{8\log(1/\delta)n^2\log\log n}$. Then there exist functions
  $\xi_a:\mathbb R\to\bigl[\frac1n,\frac1{\sqrt{\log n}}\bigr]$ such that the $n$-round Bayes regret of BayesUCB in a $K$-armed Gaussian bandit is
  bounded as
  $$R(n)\le\Bigl[8\sigma^2\log(1/\delta)\log n-\frac{\sigma^2}{2\sigma_0^2\log n}\Bigr]\sum_{a\in\mathcal A}\int_{\theta_{-a}}h_a(\theta^*_a-\xi_a(\theta^*_a))\,h_{-a}(\theta_{-a})\,\mathrm d\theta_{-a}+C\,,$$
  where $C=8\sigma^2K\log(1/\delta)\sqrt{\log n}+2(\sqrt{2\log(1/\delta)}+2K)\sigma_0Kn\delta+1$ is a low-order term." Here
  $\theta^*_a=\max_{j\ne a}\theta_j$, $h_a$ and $h_{-a}$ the prior densities of $\theta_a$ and $\theta_{-a}$. For $\delta=1/n$: $O(c_h\log^2n)$.
- **Lemma 3 (p. 6), text layer.** For the prior $\mathcal N(\mu_0,\sigma_0^2I_K)$,
  $\sum_a\int h_a(\theta^*_a)h_{-a}(\theta_{-a})\,\mathrm d\theta_{-a}\le\frac1{2\sqrt{\pi\sigma_0^2}}\sum_a\sum_{a'\ne a}\exp\bigl(-\frac{(\mu_{0,a}-\mu_{0,a'})^2}{4\sigma_0^2}\bigr)$.
- **Theorem 4 (§4.2, p. 6), text layer.** The same bound for UCB1 (BayesUCB with $\sigma_0=\infty$, each action taken once),
  $R(n)\le8\sigma^2\log(1/\delta)\log n\sum_a\int h_a(\theta^*_a-\xi_a(\theta^*_a))h_{-a}(\theta_{-a})\,\mathrm d\theta_{-a}+C$, without the term in $\sigma^2/(2\sigma_0^2\log n)$.
- **Theorem 5 (§4.3, p. 6), text layer.** Bernoulli bandit (Beta priors with parameters $\alpha_a,\beta_a$):
  $R(n)\le\mathbb E\bigl[\sum_{a\ne A_*}\frac{2\log(1/\delta)}{\Delta^\varepsilon_a}-(\alpha_a+\beta_a+1)\Delta^\varepsilon_a\bigr]+C$, $C=\varepsilon n+2Kn\delta$, and a prior-dependent
  form with leading factor $2\log(1/\delta)\log n-\frac\lambda{2\log n}$, $\lambda=\min_a\alpha_a+\beta_a+1$.
- **§5.1 (p. 7).** With $\delta=1/n$ and $n\to\infty$, the second bound of Theorem 5 "matches up to constant factors the
  lower bound in Lai [1987] (claim (ii) in their Theorem 3)", $\Omega\bigl(\log^2n\sum_a\int h_a(\theta^*_a)h_{-a}(\theta_{-a})\,\mathrm d\theta_{-a}\bigr)$ (2); the
  authors argue only about Theorem 5 because Lai's results exclude Gaussian rewards; "finite-time
  logarithmic Bayes regret lower bounds, which do not exist" (as of the paper).

## Techniques

Bayes regret decomposed per action with a clipped random gap; the prior-dependent bounds come from
integrating $1/\Delta_a$ against the prior and the intermediate value theorem for $h_a$ (the functions $\xi_a$), "motivated
by Lai [1987]" (p. 5). Proofs in Appendix A (not read).

## Where Incognita uses it

`roadmaps/StochasticBandits/KNOWN.md`, K125 (checked 2026-12-03): Theorem 1, whose summand K125 left "to
be checked", is $\frac{8\sigma^2\log(1/\delta)}{\Delta^\varepsilon_a}-\frac{\sigma^2\Delta^\varepsilon_a}{\sigma_0^2}$ inside the expectation, as K125 writes it; Corollary 2,
Theorems 4–5 and the claim of §5.1 agree with K125.
