# BCB12: regret analysis of stochastic and nonstochastic bandits

| | |
|---|---|
| Work | S. Bubeck, N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1), 1–122, 2012 |
| Identifiers | DOI 10.1561/2200000024, arXiv 1204.5721 |
| Read | arXiv v2 PDF (3 November 2012), text layer (`pdftotext -layout`): §2.3 (Theorem 2.2 and its proof, pp. 13–15), first paragraph of §2.4. Everything else not read. The journal version not compared |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-27 |

## Results

- **Theorem 2.2 (distribution-dependent lower bound).** For a strategy with $\mathbb E\,T_i(n)=o(n^a)$ for every set of Bernoulli laws, every arm with
  $\Delta_i>0$ and every $a>0$: $\liminf_n\frac{\overline R_n}{\ln n}\ge\sum_{i:\Delta_i>0}\frac{\Delta_i}{\mathrm{kl}(\mu_i,\mu^*)}$. §2.4 says that it is
  extracted from Lai and Robbins (1985), whose result is more general.

## Techniques

Proof of Theorem 2.2, for two arms:

1. modified instance, with the mean of arm 2 raised to $\mu_2'>\mu_1$, and empirical log-likelihood ratio $\widehat{\mathrm{kl}}_s$ of $s$ samples of arm 2;
2. event $C_n=\{T_2(n)<f_n,\ \widehat{\mathrm{kl}}_{T_2(n)}\le(1-\varepsilon/2)\ln n\}$, with $f_n=\frac{1-\varepsilon}{\mathrm{kl}(\mu_2,\mu_2')}\ln n$; the change of
   measure costs $n^{1-\varepsilon/2}$, and Markov's inequality under the modified instance gives $\mathbb P(C_n)=o(1)$;
3. $\mathbb P(T_2(n)<f_n)=o(1)$ by "the maximal version of the strong law of large numbers": if $\frac1n\sum_{t\le n}X_t\to\mu>0$ almost surely, then
   $\frac1n\max_{s\le n}\sum_{t\le s}X_t\to\mu$ almost surely. The text refers to [Bubeck, 2010, Lemma 10.5] (thesis, not read).

So the proof gives the lower bound in probability (step 3), for Bernoulli laws and without prior data. The same scheme, for general models, is
[BK96, Proposition 1], with the maximal law in its Remark 7(b).

## Where Incognita uses it

`catalogue/attribution/P016.md`: lem:lln, lem:change, prop:general. Not cited by P016 (version 1).
