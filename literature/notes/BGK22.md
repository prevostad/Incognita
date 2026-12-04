# BGK22: A non-asymptotic approach to best-arm identification for Gaussian bandits

| | |
|---|---|
| Work | A. Barrier, A. Garivier, T. Kocák, *A Non-asymptotic Approach to Best-Arm Identification for Gaussian Bandits*, AISTATS 2022, PMLR 151:10078–10109 (see `bibliography.json`) |
| Identifiers | arXiv:2105.12978 (v2, 7 Mar 2022, read here) |
| Read | arXiv v2 PDF: page image of p. 6 (Algorithm 2, §2.3 Proposition 4, Theorem 5 with (5)–(6)); text layer of pp. 1–2 (§1: the model, $\mathcal G$, $\mathcal G^*$, (1)), p. 3 (§2 opening: $w(\boldsymbol\mu)$, $w_{\min}$) and p. 7 (the notes after Theorem 5, Theorem 6). Not read: §3–§5, the appendices (proofs) |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03 |

## Results

Setting (§1, p. 1): $K\ge2$ Gaussian arms of variance 1; $\mathcal G$ the standard Gaussian bandits with means in
$[0,1]$, $\mathcal G^*\subset\mathcal G$ those with exactly one arm $a^*(\boldsymbol\mu)$ of highest mean; a strategy is $\delta$-correct if
$\mathbb P_{\boldsymbol\mu}(\tau<+\infty,\hat a_\tau\ne a^*(\boldsymbol\mu))\le\delta$ for every $\boldsymbol\mu\in\mathcal G^*$. Characteristic time (1):
$T(\boldsymbol\mu)^{-1}=\sup_{v\in\Sigma_K}\inf_{\boldsymbol\lambda\in\mathrm{Alt}(\boldsymbol\mu)}\sum_{a\in[K]}v_a\frac{(\mu_a-\lambda_a)^2}2$, with $w(\boldsymbol\mu)$ "the (unique and well-defined)
maximizer" and $w_{\min}(\boldsymbol\mu)=\min_aw_a(\boldsymbol\mu)$. Exploration-Biased Sampling (Algorithm 2, p. 6) has three inputs:
the confidence level $\delta$, the threshold $\beta(t,\delta)$ and a confidence parameter $\gamma$.

- **Proposition 4 (p. 6), verbatim.** "For any $\delta,\gamma\in(0,1)$ and $\alpha>1$, there exists a constant $R=R(K,\alpha)$ such that
  Exploration-Biased Sampling with parameters $\delta,\gamma$ and threshold $\beta(t,\delta)=\log\bigl(\frac{Rt^\alpha}\delta\bigr)$ (4) is
  $\delta$-correct." (Derived from [GK16, Proposition 12].)
- **Theorem 5 (Non-asymptotic bound) (p. 6, page image), verbatim.** "Fix $\gamma\in(0,1)$, $\alpha\in[1,2]$, $\eta\in(0,1]$ and let
  $\boldsymbol\mu\in\mathcal G^*$. There exists an event $\mathcal E$ of probability at least $1-\gamma$ and $\delta_0=\delta_0(\boldsymbol\mu,K,\gamma,\eta,\alpha)>0$ such that for
  any $0<\delta\le\delta_0$, algorithm Exploration-Biased Sampling with the threshold of Equation (4) satisfies
  $$\mathbb P_{\boldsymbol\mu}\bigl(\tau_\delta>t\cap\mathcal E\bigr)\le2Kt\exp\Bigl(-\frac{tw_{\min}(\boldsymbol\mu)}{4T(\boldsymbol\mu)^2}\frac1{\log^{\frac23}(1/\delta)}\Bigr)\qquad(5)$$
  for any $t>(1+\eta)T(\boldsymbol\mu)\log(1/\delta)$, and
  $$\mathbb E_{\boldsymbol\mu}[\tau_\delta\mathbb 1_{\mathcal E}]\le(1+\eta)T(\boldsymbol\mu)\log(1/\delta)+\frac{2^7KT(\boldsymbol\mu)^4}{w_{\min}(\boldsymbol\mu)^2}\exp\Bigl(-\frac{w_{\min}(\boldsymbol\mu)}{4T(\boldsymbol\mu)}\log^{\frac13}(1/\delta)\Bigr)\log^2(1/\delta)\,.\qquad(6)"$$
  Notes after it (p. 7, text layer): $w_{\min}(\boldsymbol\mu)\ge\Delta_{\min}(\boldsymbol\mu)/(2K)$ (Lemma 28); the proof gives $\delta_0$ explicitly; the
  second term of (6) tends to 0 as $\delta\to0$. The text layer prints the constant as "27": it is $2^7$ on the page.
- **Theorem 6 (p. 7), text layer.** "Fix $\gamma\in(0,1)$, $\alpha\in(1,e/2]$ and let $\boldsymbol\mu\in\mathcal G^*$. Algorithm Exploration-Biased
  Sampling with the threshold of Equation (4) satisfies $\limsup_{\delta\to0}\frac{\mathbb E_{\boldsymbol\mu}[\tau_\delta]}{\log(1/\delta)}\le\alpha T(\boldsymbol\mu)$." The guarantees are said to
  hold also for 1-sub-Gaussian arms with means in $[0,1]$.

## Techniques

Exploration bias: at each step, the parameter of the confidence region $\mathcal{CR}_{\boldsymbol\mu}(t)$ that maximises $w_{\min}$ is
used for the target weights (2), so every arm is explored at least at the rate $w_{\min}(\boldsymbol\mu)$; tracking of the
cumulated weights; Chernoff's stopping rule of [GK16]. Proofs in Appendices D and F (not read).

## Where Incognita uses it

`roadmaps/StochasticBandits/KNOWN.md`, K102 (checked 2026-12-03). Two differences with the source: K102
gives the event $E$ probability "$\ge1-\delta$", while Theorem 5 gives it probability at least $1-\gamma$ for a confidence
parameter $\gamma$ of the algorithm, fixed independently of $\delta$; and K102's "27" is $2^7=128$. The exponent left "to be
checked" there is $-\frac{w_{\min}(\boldsymbol\mu)}{4T(\boldsymbol\mu)}\log^{1/3}(1/\delta)$, multiplied by $\log^2(1/\delta)$ (above). K102's $\varepsilon$ is the source's $\eta$.
