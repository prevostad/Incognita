# Gol26: Fundamental limitations of fixed-budget best-arm identification

| | |
|---|---|
| Work | M. Goldberger, *Fundamental Limitations of Fixed-Budget Best-Arm Identification*, arXiv preprint, 2026 |
| Identifiers | arXiv:2607.11635 (v1 13 Jul 2026, the only version) |
| Read | arXiv:2607.11635v1 PDF, page images of pp. 4–6 (Table 1, §2 preliminaries, §2.1 static oracle, §2.2 with Definition 1 and Theorem 1, §3 opening, Lemma 1, Theorem 2 and Step 1 of its proof) and pp. 8–9 (end of the proof of Theorem 2, §4, Definition 2, Lemma 3, Theorem 3, Step 1 of its proof); text layer of the title block of p. 1. Not read: pp. 1–3 (abstract, §1), p. 7, pp. 10 on (rest of the proof of Theorem 3, §5, the appendix with Lemmas A.1–A.2) |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04 |

Statements marked "verbatim" are copied from the page images, formulas transcribed in LaTeX with the
source's symbols; the rest is summarised. A preprint, not refereed.

## Results

### Setting (§2, p. 4)

- $K$ arms with means $\mu\in\Theta^K$, $\Theta\subseteq\mathbb R$ an open interval, a known parametric
  family $\{\nu_\theta\}$ with mean $\theta$; $\Theta^K_u$ the vectors with a unique best arm $i^*(\mu)$.
  A fixed-budget algorithm samples $A_1,\dots,A_T$ and outputs $\hat\imath_T$; algorithm families
  $\mathcal A=(\mathcal A_T)_{T\ge1}$; error $p_{\mu,T}(\mathcal A_T):=\mathbb P_\mu(\hat\imath_T\ne i^*(\mu))$;
  consistent families
  $\mathcal C_{\mathrm{cons}}(\Theta):=\{\mathcal A:\forall\mu\in\Theta^K_u,\ \lim_{T\to\infty}p_{\mu,T}(\mathcal A_T)=0\}$.
- **Static oracle (§2.1).** For $\omega\in\Delta^0_K$ (interior of the simplex),
  $\Gamma(\mu,\omega):=\inf_{\lambda\in\mathrm{Alt}(\mu)}\sum_{k=1}^K\omega_k\mathrm{KL}(\lambda_k,\mu_k)$, the
  exponential error rate of the static strategy (credited to Glynn and Juneja 2004 and Degenne 2023);
  $\Gamma^*_{so}(\mu):=\sup_{\omega\in\Delta^0_K}\Gamma(\mu,\omega)$, $H_{so}(\mu):=1/\Gamma^*_{so}(\mu)$.
- **§2.2.** $h_{\mu,T}(\mathcal A_T):=T/\log(1/p_{\mu,T}(\mathcal A_T))\in[0,\infty]$;
  $R_{H,T}(\mathcal A,\mu):=h_{\mu,T}(\mathcal A_T)/H(\mu)$, $R_{H,\infty}(\mathcal A,\mu):=\limsup_TR_{H,T}(\mathcal A,\mu)$.
- **Definition 1 (Existence of complexity), verbatim.** "Let $C$ be a class of algorithm families. A
  function $H:\Theta^K_u\to(0,\infty)$ is a *complexity* for $C$ iff: (i)
  $\inf_{\mathcal A\in C}\inf_{\mu\in\Theta^K_u}R_{H,\infty}(\mathcal A,\mu)\ge1$. (ii) There exists
  $\mathcal A^*\in C$ such that $\sup_{\mu\in\Theta^K_u}R_{H,\infty}(\mathcal A^*,\mu)\le1$."
- **Theorem 1 (Degenne 2023, Theorem 3), verbatim.** "Fix a benchmark $H(\cdot)>0$, an instance
  $\mu\in\Theta^K_u$, and a nonempty set $\mathcal D(\mu)\subseteq\mathrm{Alt}(\mu)\cap\Theta^K_u$. For any
  $\mathcal A\in\mathcal C_{\mathrm{cons}}(\Theta)$,
  $$\Big(\sup_{\lambda\in\mathcal D(\mu)}R_{H,\infty}(\mathcal A,\lambda)\Big)^{-1}\le\sup_{\omega\in\Delta_K}\inf_{\lambda\in\mathcal D(\mu)}\Big\{H(\lambda)\sum_{k=1}^K\omega_k\mathrm{KL}(\mu_k,\lambda_k)\Big\}."\qquad(1)$$

### Gaussian rewards (§3)

- Lemma 1 (Gaussian static oracle), summary: for variance-1 Gaussians,
  $\Gamma(\mu,\omega)=\min_{j\ne b}\frac{\omega_b\omega_j}{\omega_b+\omega_j}\cdot\frac{(\mu_b-\mu_j)^2}{2}$ with
  $b=i^*(\mu)$.
- The source recalls that Degenne (2023) proved $\sup_\mu R_{H_{so},\infty}(\mathcal A,\mu)\ge\frac3{80}\log K$
  for every consistent family (Gaussian, variance 1), which exceeds 1 only when $K\ge e^{80/3}$.
- **Theorem 2, verbatim.** "For $K\ge3$ and Gaussian variance 1 rewards,
  $$\inf_{\mathcal A\in\mathcal C_{\mathrm{cons}}(\Theta)}\ \sup_{\mu\in\Theta^K_u}R_{H_{so},\infty}(\mathcal A,\mu)\ \ge\ 1+\sum_{j=3}^K\frac{1}{(1+\sqrt{j-1})^2}>1+\frac18\log(K)."$$
  The proof builds a baseline $x^{(L)}$ and alternatives $\lambda^A$ (moving arms 1 and 2) and
  $\lambda^{B,j}$ (making arm $j$ optimal) at scales $L^k$, and applies Theorem 1; the last inequality is
  Lemma A.2 of the appendix (not read).

### Exponential families (§4)

- Definition 2 (regular one-parameter NEF parameterised by its mean), summary: densities
  $\exp(\eta x-A(\eta))$ with respect to $\nu_0$, $A\in C^2(\mathcal H)$ with $0<A''<\infty$ on an open
  interval $\mathcal H$, reparameterised by the mean $\theta=A'(\eta)$.
- Lemma 3 (summary): the KL divergence is locally quadratic, between
  $(1\mp\delta_L)(\theta-\theta')^2/(2v_0)$ near $\theta_0$, with $v_0$ the variance at $\theta_0$.
- **Theorem 3, verbatim.** "For $K\ge3$ and reward distributions of a regular one-parameter NEF,
  $$\inf_{\mathcal A\in\mathcal C_{\mathrm{cons}}(\Theta)}\ \sup_{\mu\in\Theta^K_u}R_{H_{so},\infty}(\mathcal A,\mu)\ \ge\ 1+\sum_{j=3}^K\frac{1}{(1+\sqrt{j-1})^2}."$$
  The proof rescales the Gaussian instances around a fixed $\theta_0$ by $\varepsilon_L=L^{-(K+1)}$ and
  uses Lemma 3.

### Table 1 (p. 4), "Known results on the existence of a complexity"

- $K=2$ Gaussian: yes (Kaufmann et al. 2016); $K=2$ Bernoulli: no (Degenne 2023);
  $K\ge e^{80/3}$ Gaussian variance 1: no (Degenne 2023); $K\ge3$ one-parameter NEF: no (this paper).

## Techniques

- **Degenne's reduction** of any consistent adaptive family to a static optimisation (Theorem 1 =
  [Deg23, Theorem 3], by change of measure and data processing, as the source says).
- **A family of alternatives that need incompatible allocations** ($\lambda^A$ versus $\lambda^{B,j}$, with
  means at very different scales $L^k$), so no single $\omega$ is good for all; then an elementary
  min–max computation (Lemma A.1, not read).
- **Local Gaussian approximation of the KL** of an exponential family (Lemma 3) to transfer the
  Gaussian construction.

## Where Incognita uses it

- `roadmaps/StochasticBandits/KNOWN.md`: K106 (Section 1.3), K109 (Theorems 2–3, Definition 2,
  Table 1). Checked on 2026-12-04 (bibliographer):
  - K109 agrees with Theorems 2–3 ("$H^\star$" is the source's $H_{so}$).
  - In K109's account of Table 1, the $K=2$ Gaussian row is credited by the source to Kaufmann et al.
    (2016) alone; K109 writes "[KCG16; Deg23]".
  - The quotation of §1.3 in K106 was not checked (pp. 1–3 not read).
