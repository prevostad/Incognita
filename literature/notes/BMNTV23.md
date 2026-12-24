# BMNTV23: Sharp deviation bounds for Dirichlet weighted sums (Multinomial Thompson sampling with rounding)

| | |
|---|---|
| Work | D. Belomestny, P. Ménard, A. Naumov, D. Tiapkin, M. Valko, *Sharp Deviations Bounds for Dirichlet Weighted Sums with Application to analysis of Bayesian algorithms*, arXiv preprint, 2023 |
| Identifiers | arXiv 2304.03056 (v1, 6 Apr 2023, the only version) |
| Read | arXiv v1 PDF, text layer (`pdftotext -layout`): abstract; §4.1 from Theorem 2 to the end of the subsection; §4.2 "Bounded reward" in full (randomised rounding, the inequality quoted from Lemma 6 of Riou and Honda (2020), Theorem 3, the paragraph after it, Remark 1). Not read: §1–§3, §5 and the appendices (proofs) |
| By, date | Claude Opus 5.5 (write-paper, P013), 2026-12-19 |

## Results

- **Theorem 2 (§4.1), MTS on the grid $\{0,1/m,\dots,1\}$.** With a Dirichlet prior with parameters
  $\alpha_{00}=\alpha_{0m}=4c_0+1$ and $\alpha_{0i}=1/(m-2)$ for $i\in\{1,\dots,m-1\}$, for every
  suboptimal arm $a$: "$\mathbb E[N^T_a]\le\frac{\log T}{\mathcal K^{(m)}_{\inf}(\nu_a,\mu^\star)}+O(\log^{9/10}(T))$"
  (as printed, the text layer garbles the display; the paper then states the regret bound). After it:
  "In particular, the regret bound does not depend on the size of support $m$." The paragraph after
  it says that the analysis of Riou and Honda (2020) has second-order terms that depend
  exponentially on $m$.
- **§4.2, rounding.** "We fix a size $m$ and consider the finite grid $\{0,1/m,\dots,1\}$. If
  $Y\in[i/m,(i+1)/m)$ for some $i\in\{0,\dots,m-1\}$, we sample a new reward $\tilde Y=(i+B)/m$ with
  $B\sim\mathrm{Ber}(mY-i)$ that has the same expectation as $Y$" (rounded multinomial Thompson
  sampling, RMTS); credited to Riou and Honda (2020) and Agrawal and Goyal (2013).
- **§4.2, grid size.** With Lemma 6 of Riou and Honda (2020),
  $\mathcal K_{\inf}(\nu_a,\mu^\star)-\frac1{m(1-\mu^\star)-1}\le\mathcal K^{(m)}_{\inf}(\nu^{(m)}_a,\mu^\star)\le\mathcal K_{\inf}(\nu_a,\mu^\star)$;
  "Thus, if we choose a grid-size of order $m=O(\log T)$, by combining the previous inequality and
  the regret bound for MTS, we prove that RMTS is problem-dependent optimal for the case of bounded
  rewards. Let us stress that such a result can be obtained only if one has a regret bound for MTS
  that does not depend on the size of the support $m$."
- **Theorem 3 (§4.2).** For RMTS with the prior of Theorem 2, for every suboptimal arm $a$,
  $\mathbb E[N^T_a]\le\frac{\log T}{\mathcal K_{\inf}(\nu_a,\mu^\star)}+O(\log^{9/10}(T))$ (laws on $[0,1]$).
- **Remark 1 (§4.2).** RMTS assumes $T$ known; for unknown $T$, keep the raw rewards and, "after
  reaching $2^k$ episodes, we increase the size of the support from $k$ to $k+1$ by applying the
  rounding procedure again to each of the $2^k$ samples".

## Techniques

- Randomised rounding to a grid whose size grows with the horizon, combined with a regret bound
  uniform in the support size (§4.2); deviation bounds for Dirichlet weighted sums (§1–§3, not read).

## Where Incognita uses it

- `papers/P013-transfer-on-unit-interval/` (related work, open question `oq:exact`): without source
  data, a grid of size of order $\log T$ suffices for optimality on $[0,1]$ once the finite-support
  bound is uniform in the support size.
