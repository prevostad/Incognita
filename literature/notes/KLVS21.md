# KLVS21: Asymptotically optimal information-directed sampling

| | |
|---|---|
| Work | J. Kirschner, T. Lattimore, C. Vernade, C. Szepesvári, *Asymptotically Optimal Information-Directed Sampling*, Proceedings of Thirty Fourth Conference on Learning Theory, PMLR 134:2777–2821, 2021 |
| Identifiers | arXiv:2011.05944 (v4 2 Jul 2021, headed "Proceedings of Machine Learning Research vol 134:1–42, 2021"); proceedings.mlr.press/v134/kirschner21a.html |
| Read | arXiv:2011.05944v4 PDF, page images of p. 3 (§1.1 setting, (2), Theorem 1, start of §2 with (3)), pp. 6–7 ((8)–(10), §2.1 opening, Theorem 2 and its proof, Theorem 3), pp. 9–10 (proof of Theorem 3, Theorem 5, the remarks after it, the proof sketch). Not read: §1 before §1.1, Algorithm 1 and pp. 4–5, Lemma 4 (p. 8), §§2.2–4, the appendices |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04 |

Statements marked "verbatim" are copied from the page images of arXiv v4 (the COLT 2021 version),
formulas transcribed in LaTeX with the source's symbols; the rest is summarised.

## Results

### Setting (§1.1, p. 3)

- $\mathcal X\subset\mathbb R^d$ a finite set of $k$ actions spanning $\mathbb R^d$ with
  $\mathrm{diam}(\mathcal X)\le1$; $\theta^*\in\mathcal M$, a known convex polytope with
  $\mathrm{diam}(\mathcal M)\le1$; in round $t$ the learner picks a distribution $\mu_t$ over $\mathcal X$,
  $x_t\sim\mu_t$, and observes $y_t=\langle x_t,\theta\rangle+\epsilon_t$ with standard Gaussian noise.
  The upper bounds hold for conditionally 1-subgaussian noise. The optimal action
  $x^*=\arg\max_{x\in\mathcal X}\langle x,\theta^*\rangle$ is assumed unique. $\Delta(x)=\langle x^*-x,\theta^*\rangle$,
  $\Delta_{\min}$ the smallest non-zero gap, $\mathcal H^z_x=\{\nu\in\mathcal M:\langle x-z,\nu\rangle\ge0\}$,
  alternatives $\mathcal C^*=\cup_{x\ne x^*}\mathcal H^{x^*}_x$.
- **(2), verbatim.** "For an allocation $\alpha\in\mathbb R^{\mathcal X}_{\ge0}$ over actions we define the
  associated covariance matrix $V(\alpha)=\sum_{x\in\mathcal X}\alpha(x)xx^\top$. Let $c^*$ be the solution to
  the following convex program,
  $$c^*\triangleq\inf_{\alpha\in\mathbb R^{\mathcal X}_{\ge0}}\sum_{x\in\mathcal X}\alpha(x)\langle x^*-x,\theta^*\rangle\qquad\text{s.t.}\qquad\min_{\nu\in\mathcal C^*}\tfrac12\|\nu-\theta^*\|^2_{V(\alpha)}\ge1."\qquad(2)$$
- Consistency (summary): $R_n(\theta,\pi)=o(n^p)$ for all $\theta\in\mathcal M$ and $p>0$.
- **Theorem 1 (Graves and Lai (1997); Combes et al. (2017)), verbatim.** "Any consistent algorithm $\pi$
  for the linear bandit setting with Gaussian noise has regret $R_n(\theta^*,\pi)$ at least
  $$\liminf_{n\to\infty}\frac{R_n(\theta^*,\pi)}{\log(n)}\ge c^*(\theta^*)."$$

### IDS (§2)

- (3) (summary): at step $s$ the IDS distribution $\mu_s$ minimises over distributions $\mu$ on $\mathcal X$
  the information ratio $\Psi_s(\mu)=\hat\Delta_s(\mu)^2/I_s(\mu)$, a squared gap estimate over an
  information gain. The source credits the IDS principle to Russo and Van Roy (2014) and the
  frequentist version to Kirschner and Krause (2018). In this paper the information gain uses
  alternatives $\hat\nu_s(z)$ weighted by the soft-min mixing distribution $q_s$ of (8), with learning
  rate $\eta_s$, and (10) gives $\hat\nu_s(z)$ in closed form when the constraints on $\mathcal M$ are
  dropped. Algorithm 1 (p. 4) was not read.

### Regret bounds (§2.1)

- **Theorem 2 (Worst-case regret), verbatim.** "The regret of Algorithm 1 is bounded by
  $$R_n\le\mathcal O\big(d\sqrt n\log(n)\big)."$$
  The $\log(n)$ is outside the square root, on the page image of p. 6 (statement and the paragraph
  before it); the proof ends with the same bound, from a total information gain
  $\gamma_n\le\mathcal O(d^2\log(n)^2)$ (Lemma 12) and Cauchy–Schwarz.
- **Theorem 3 (Gap-dependent regret), verbatim.** "The regret of Algorithm 1 is bounded by
  $$R_n\le\mathcal O\big(\Delta_{\min}^{-1}d^3\log(n)^2\big)."$$
- **Theorem 5 (Asymptotic regret), verbatim.** "Algorithm 1 is asymptotically optimal,
  $$\lim_{n\to\infty}\frac{R_n}{\log(n)}=c^*,$$
  where $c^*$ is the solution to the lower bound (2) and we assume that $\|x^*\|>0$."
- After Theorem 5 (summary): the assumption $\|x^*\|>0$ is used in Lemma 21 to bound the number of
  exploration steps. The authors write that whether it is necessary for Algorithm 1 "remains to be
  determined". As a remedy, they propose thresholded gap estimates
  $\hat\Delta^+_s(x)=\langle\hat x_s-x,\hat\theta_s\rangle+\delta^+_s$ with $\delta^+_s=\max(\delta_s,1/\sqrt s)$,
  under which they believe Theorem 5 holds without restriction while Theorems 2 and 3 remain valid.
  This is stated as a belief, not proved.

## Techniques

- **Information-ratio analysis** (Russo and Van Roy, 2014, as the source says): Cauchy–Schwarz on
  $\sum\hat\Delta_s=\sum\sqrt{\Psi_sI_s}$, with a bound on $\Psi_s$ (worst case $\le2$, (11); asymptotically
  $\le4\delta_s(c^*+o(1))$, Lemma 11) and on the total information gain (elliptic potential, Lemma 18;
  refined in Lemma 14).
- **Information gain as the loss of an exponential-weights learner** over the alternatives (Lemma 14,
  credited to the standard analysis in Orabona (2019)): the primal–dual reading of IDS as solving
  the convex program (2).
- **Lower bound** from Graves and Lai (1997) and Combes et al. (2017) (Theorem 1, quoted, not proved).

## Where Incognita uses it

- `roadmaps/StochasticBandits/KNOWN.md`: K31 (Theorems 1, 2, 5), K56 ((3), Algorithm 1), K68 (after
  Theorem 5). Checked on 2026-12-04 (bibliographer):
  - **K31 misstates Theorem 2.** It writes $R_n\le O(d\sqrt{n\log n})$, but the source has
    $R_n\le\mathcal O(d\sqrt n\log(n))$, a factor $\sqrt{\log n}$ larger.
  - K31's account of Theorem 5 (with $x^\star\ne0$, i.e. $\|x^*\|>0$) and K68 agree with the source.
