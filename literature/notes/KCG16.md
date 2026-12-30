# KCG16: On the complexity of best-arm identification in multi-armed bandit models

| | |
|---|---|
| Work | E. Kaufmann, O. Cappé, A. Garivier, *On the Complexity of Best-Arm Identification in Multi-Armed Bandit Models*, Journal of Machine Learning Research 17 (2016) 1–42 (header of p. 1: "Submitted 7/14; Revised 2/15; Published 1/16"; editor Gábor Lugosi) |
| Identifiers | JMLR PDF https://jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf; arXiv:1407.4443 |
| Read | JMLR PDF: page images of pp. 6–7 (§1.2 "Content of the Paper", §2 opening: KL, identifiable classes, Lemma 1, Remark 2, (3)) and pp. 25–26 (A.1 "Proof of Lemma 1": Lemma 19, (18), proof of Lemma 19 with (19); A.2 proof of Lemma 15, Lemma 20); text layer of p. 1 (header) and p. 24 (Appendix A opening, the log-likelihood ratio $L_t$, Lemma 18 statement). Not read: the definition of the filtration $(\mathcal F_t)$ in §1, Appendix A.3 (proof of Lemma 18), Appendix B |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03 (two sessions; the second added §1.1 and §5.1–5.2, below Lemma 20). Earlier readings (JMLR PDF and arXiv v2 HTML, 2026-11-14 to 2026-11-17) are recorded in `index.md` |

## Results

- **Identifiability (§2, p. 7).** $\mathrm{KL}(p,q)=\int\log[\frac{dp}{dq}(x)]\,dp(x)$ "if $q\ll p$, $+\infty$ otherwise" (as
  printed); "we make the assumption that there exists a set $\mathcal P$ of probability measures such that
  for all $\nu=(\nu_1,\ldots,\nu_K)\in\mathcal M_m$, for $a\in\{1,\ldots,K\}$, $\nu_a\in\mathcal P$ and that $\mathcal P$ satisfies
  $\forall p,q\in\mathcal P,\ p\ne q\Rightarrow0<\mathrm{KL}(p,q)<+\infty$. A class $\mathcal M_m$ of bandit models satisfying this property
  is called *identifiable*." $N_a(t)=\sum_{s=1}^t\mathbb 1_{\{A_s=a\}}$.
- **Lemma 1 (§2, p. 7), verbatim.** "Let $\nu$ and $\nu'$ be two bandit models with $K$ arms such that for
  all $a$, the distributions $\nu_a$ and $\nu'_a$ are mutually absolutely continuous. For any almost-surely
  finite stopping time $\sigma$ with respect to $(\mathcal F_t)$,
  $$\sum_{a=1}^K\mathbb E_\nu[N_a(\sigma)]\,\mathrm{KL}(\nu_a,\nu'_a)\ge\sup_{\mathcal E\in\mathcal F_\sigma}d(\mathbb P_\nu(\mathcal E),\mathbb P_{\nu'}(\mathcal E)),$$
  where $d(x,y):=x\log(x/y)+(1-x)\log((1-x)/(1-y))$ is the binary relative entropy, with the convention
  that $d(0,0)=d(1,1)=0$."
  **The hypotheses are mutual absolute continuity of every pair $\nu_a,\nu'_a$ and an almost surely
  finite stopping time** (a.s. under which law is not specified); the conclusion is for events, not for
  $[0,1]$-valued random variables.
- **Remark 2 (p. 7), verbatim.** "This result can be considered as a generalization of Pinsker's
  inequality to bandit models: in combination with the inequality $d(p,q)\ge2(p-q)^2$, it yields:
  $\sup_{\mathcal E\in\mathcal F_\sigma}|\mathbb P_\nu(\mathcal E)-\mathbb P_{\nu'}(\mathcal E)|\le\sqrt{\frac{\sum_{a=1}^K\mathbb E_\nu[N_a(\sigma)]\mathrm{KL}(\nu_a,\nu'_a)}2}$." It continues with
  (3): "$\forall x\in[0,1],\quad d(x,1-x)\ge\log\frac1{2.4x}$".
- **Appendix A (p. 24).** With densities $f_a,f'_a$ of $\nu_a,\nu'_a$ with respect to a measure $\lambda_a$,
  "$L_t=L_t(A_1,\ldots,A_t,Z_1,\ldots,Z_t):=\sum_{a=1}^K\sum_{s=1}^t\mathbb 1_{(A_s=a)}\log\bigl(\frac{f_a(Z_s)}{f'_a(Z_s)}\bigr)$".
  **Lemma 18:** "Let $\sigma$ be any stopping time with respect to $\mathcal F_t$. For every event $\mathcal E\in\mathcal F_\sigma$ (i.e., $\mathcal E$ such
  that $\mathcal E\cap(\sigma=t)\in\mathcal F_t$), $\mathbb P_{\nu'}(\mathcal E)=\mathbb E_\nu[\mathbb 1_{\mathcal E}\exp(-L_\sigma)]$" (text layer; proof in A.3, not read).
- **Lemma 19 (A.1, p. 25), verbatim.** "Let $\sigma$ be any almost surely finite stopping time with respect to
  $\mathcal F_t$. For every event $\mathcal E\in\mathcal F_\sigma$, $\mathbb E_\nu[L_\sigma]\ge d(\mathbb P_\nu(\mathcal E),\mathbb P_{\nu'}(\mathcal E))$."
- **(18), p. 25.** "Lemma 1 easily follows: introducing $(Y_{a,s})$, the sequence of i.i.d. samples
  successively observed from arm $a$, the log-likelihood ratio $L_t$ can be rewritten
  $L_t=\sum_{a=1}^K\sum_{s=1}^{N_a(t)}\log\bigl(\frac{f_a(Y_{a,s})}{f'_a(Y_{a,s})}\bigr)$; and $\mathbb E_\nu\bigl[\log\bigl(\frac{f_a(Y_{a,s})}{f'_a(Y_{a,s})}\bigr)\bigr]=\mathrm{KL}(\nu_a,\nu'_a)$.
  Wald's Lemma (see e.g., Siegmund (1985)) applied to $L_\sigma=\sum_{a=1}^K\sum_{s=1}^{N_a(\sigma)}\log\bigl(\frac{f_a(Y_{a,s})}{f'_a(Y_{a,s})}\bigr)$ yields
  $$\mathbb E_\nu[L_\sigma]=\sum_{a=1}^K\mathbb E_\nu[N_a(\sigma)]\mathrm{KL}(\nu_a,\nu'_a).\qquad(18)$$"
  No integrability condition for Wald's lemma is written.
- **Proof of Lemma 19, summary.** Lemma 18 gives $\mathbb P_\nu(\mathcal E)=0\Leftrightarrow\mathbb P_{\nu'}(\mathcal E)=0$; for
  $0<\mathbb P_\nu(\mathcal E)<1$, Lemma 18 and the conditional Jensen inequality give
  $\mathbb P_{\nu'}(\mathcal E)\ge\exp(-\mathbb E_\nu[L_\sigma|\mathcal E])\mathbb P_\nu(\mathcal E)$ and the same for $\bar{\mathcal E}$ (19); averaging gives $d$.
- **Lemma 20 (A.2, p. 26)** (used for Lemma 15, credited to Lemma 4 of Bubeck et al. 2013a): "Let
  $\rho_0,\rho_1$ be two probability distributions supported on some set $\mathcal X$, with $\rho_1$ absolutely continuous
  with respect to $\rho_0$. Then for any measurable function $\phi:\mathcal X\to\{0,1\}$, one has
  $\mathbb P_{X\sim\rho_0}(\phi(X)=1)+\mathbb P_{X\sim\rho_1}(\phi(X)=0)\ge\frac12\exp(-\mathrm{KL}(\rho_0,\rho_1))$."

Fixed budget, §5.1–5.2 (JMLR PDF, page images of pp. 18–20, text layer of pp. 3–6 and 17–20; read
2026-12-03 by Claude Opus 5.5, bibliographer, to check K105 of `roadmaps/StochasticBandits/KNOWN.md`).
$p_t(\nu)$ is the probability that the recommendation after $t$ draws is wrong; $\kappa_B$, $\kappa_C$ the
fixed-budget and fixed-confidence complexities (§1).

- **Theorem 12 (p. 18), verbatim.** "Let $\nu=(\nu_1,\nu_2)$ be a two-armed bandit model such that $\mu_1>\mu_2$. In
  the fixed-budget setting, any consistent algorithm satisfies
  $$\limsup_{t\to\infty}-\frac1t\log p_t(\nu)\le c^*(\nu),\quad\text{where}\quad c^*(\nu):=\inf_{(\nu'_1,\nu'_2)\in\mathcal M:\mu'_1<\mu'_2}\max\{\mathrm{KL}(\nu'_1,\nu_1),\mathrm{KL}(\nu'_2,\nu_2)\}\,.$$
  Moreover, any consistent algorithm using a uniform sampling strategy satisfies
  $$\limsup_{t\to\infty}-\frac1t\log p_t(\nu)\le I^*(\nu),\quad\text{where}\quad I^*(\nu):=\inf_{(\nu'_1,\nu'_2)\in\mathcal M:\mu'_1<\mu'_2}\frac{\mathrm{KL}(\nu'_1,\nu_1)+\mathrm{KL}(\nu'_2,\nu_2)}2.\qquad(17)$$"
  Proof in Appendix G.1 (below). The quantities $c^*,I^*$ differ in general from $c_*,I_*$ of the
  fixed-confidence Theorem 6.
- **Gaussian case (p. 18).** $c^*(\nu)=c_*(\nu)$; the static strategy drawing $n_1=\lceil\sigma_1t/(\sigma_1+\sigma_2)\rceil$ times arm 1 has
  $\liminf_t-\frac1t\log p_t(\nu)\ge\frac{(\mu_1-\mu_2)^2}{2(\sigma_1+\sigma_2)^2}=c^*(\nu)$, hence "$\kappa_B(\nu)=\kappa_C(\nu)=\frac{2(\sigma_1+\sigma_2)^2}{(\mu_1-\mu_2)^2}$".
  Exponential families: $c^*(\nu)=\inf_{\theta\in\Theta}\max(\mathrm K(\theta,\theta_1),\mathrm K(\theta,\theta_2))=\mathrm K^*(\theta_1,\theta_2)$, the Chernoff
  information; for Bernoulli arms $c^*(\nu)>c_*(\nu)$ (p. 19).
- **Theorem 13 (p. 19), verbatim.** "Consider a two-armed exponential bandit model and $\alpha(\theta_1,\theta_2)$ be defined
  by $\alpha(\theta_1,\theta_2)=\frac{\theta^*-\theta_1}{\theta_2-\theta_1}$ where $\mathrm K(\theta^*,\theta_1)=\mathrm K(\theta^*,\theta_2)$. For all $t$, the static strategy that
  allocates $\lceil\alpha(\theta_1,\theta_2)t\rceil$ samples to arm 1, and recommends the empirical best arm, satisfies
  $p_t(\nu)\le\exp(-t\mathrm K^*(\theta_1,\theta_2))$." Hence $\kappa_B(\nu)=1/\mathrm K^*(\theta_1,\theta_2)$.
- **Theorem 14 (p. 19), verbatim.** "For two-armed Bernoulli bandit models, $\kappa_C(\nu)>\kappa_B(\nu)$." After it: "So far,
  it is not known whether there exists a universal strategy, that would satisfy $p_t(\nu)\le\exp(-\mathrm K^*(\theta_1,\theta_2)t)$
  on every Bernoulli bandit model"; uniform sampling with the empirical best arm has $p_t(\nu)\le\exp(-I^*(\nu)t)$
  (Lemma 27, below), matching (17).
- **Lemma 15 (p. 20), verbatim.** "Let $\nu$ and $\nu'$ be two bandit models such that $\mathcal S^*_m(\nu)\ne\mathcal S^*_m(\nu')$. Then
  $$\max\bigl(\mathbb P_\nu(\mathcal S\ne\mathcal S^*_m(\nu)),\mathbb P_{\nu'}(\mathcal S\ne\mathcal S^*_m(\nu'))\bigr)\ge\frac14\exp\Bigl(-\sum_{a=1}^K\mathbb E_\nu[N_a]\mathrm{KL}(\nu_a,\nu'_a)\Bigr)\,."$$
- **Theorem 16 (p. 20), verbatim.** In the class $\mathcal M_m$ of Gaussian models with equal known variance $\sigma^2$: "Let
  $\nu$ be a Gaussian bandit model such that $\mu_1>\mu_2\ge\cdots\ge\mu_K$ and let $H'(\nu)=\sum_{a=2}^K\frac{2\sigma^2}{(\mu_1-\mu_a)^2}$. There
  exists a bandit model $\nu^{[a]}$, $a\in\{2,\ldots,K\}$, (see Figure 4) which satisfies $H'(\nu^{[a]})\le H'(\nu)$ and is
  such that $$\max\bigl(p_t(\nu),p_t(\nu^{[a]})\bigr)\ge\exp\Bigl(-\frac{4t}{H'(\nu)}\Bigr)\,."$$ After it: "While Theorem 16 does not
  really provide a lower bound on $\kappa_B(\nu)$", $H(\nu)$ improves over $H_2(\nu)=\max_{i:\mu_{[i]}<\mu_{[1]}}i(\mu_{[1]}-\mu_{[i]})^{-2}$ of
  Audibert et al. (2010).
- **§1.1 (pp. 3–6), summary.** Fixed budget: Audibert et al. (2010) and Bubeck et al. (2011) for one best arm
  in bounded models; SAR of Bubeck et al. (2013b) gives $\kappa_B(\nu)\le8\log(K)H(\nu)$; for $m=1$ Audibert et al.
  (2010) prove, for Bernoulli models with means in $[\alpha,1-\alpha]$, that some permutation $\nu'$ has
  $p_t(\nu')\ge\exp(-t/C_\alpha H_2(\nu'))$ with $C_\alpha=\alpha(1-\alpha)/(5+o(1))$ (as quoted there; not read in the source).
  Fixed confidence: LUCB gives $\kappa_C(\nu)\le292H(\nu)$; the lower bound of Mannor and Tsitsiklis (2004) and the
  worst-case bound of Kalyanakrishnan et al. (2012).

Read 2026-12-30 by Claude Opus 5.6 (revise, P012), JMLR PDF, text layer of pp. 18–19 and 38–40:

- **$I^*$ in an exponential family (§5.1, p. 19).** $I^*(\nu)=\frac12\bigl[\mathrm K(\frac{\theta_1+\theta_2}2,\theta_1)+\mathrm K(\frac{\theta_1+\theta_2}2,\theta_2)\bigr]$,
  $\theta_1,\theta_2$ the natural parameters of the two arms. (Remark of the reader: the law of parameter $(\theta_1+\theta_2)/2$ is the
  normalised geometric mean of the two laws, so $I^*(\nu)$ is their Bhattacharyya distance, by [vEH14, (53)] at the order $\frac12$.)
- **Proof of Theorem 12 (App. G.1, p. 38), summary.** Lemma 1 at $\sigma=t$, under an alternative $\nu'$ whose best arm is arm 2, with
  the event that arm 1 is recommended: $\sum_a\mathbb E_{\nu'}[N_a(t)]\mathrm{KL}(\nu'_a,\nu_a)\ge d(\mathbb P_{\nu'}(\mathcal A),\mathbb P_\nu(\mathcal A))$; consistency under both
  models, then the infimum over $\nu'$. Uniform sampling replaces the counts by $t/2$. Only the instance $\nu$ is compared with $\nu'$.
- **Lemma 27 and Remark 28 (App. G.2, p. 39), summary.** With $n_1=\alpha n$, $n_2=(1-\alpha)n$ samples of two arms of an exponential family,
  $\mu(\theta_1)>\mu(\theta_2)$, the empirical means are in the wrong order with probability at most $\exp(-(n_1+n_2)g_\alpha(\theta_1,\theta_2))$ (27),
  $g_\alpha(\theta_1,\theta_2)=\alpha\mathrm K(\alpha\theta_1+(1-\alpha)\theta_2,\theta_1)+(1-\alpha)\mathrm K(\alpha\theta_1+(1-\alpha)\theta_2,\theta_2)$. At $\alpha=\frac12$ the exponent is $I^*(\nu)$, which matches (17).
- The bound for uniform sampling and the case $\alpha=\frac12$ are already in the conference paper [KCG14, Theorem 2, Remark 16].

## Techniques

- Change of measure, in a bandit lower bound, to an instance whose two arms have laws close to a common law, the normalised
  geometric mean in an exponential family (Theorem 12, (17), App. G.1; before it [KCG14, Theorem 2]).
- Change of distribution at a stopping time through the log-likelihood ratio (Lemma 18), conditional
  Jensen on an event and its complement (Lemma 19, (19)), and Wald's lemma for the per-arm sums of
  i.i.d. log-likelihood ratios ((18), credited to Siegmund 1985). §1.2 (p. 6) presents Lemma 1 as "the
  key element to derive the lower bounds", which "also permits, for example, to derive Lai and Robbin's
  lower bound on the regret in a few lines" (Appendix B, a proof of Burnetas and Katehakis's
  generalisation, not read).

## Where Incognita uses it

- `papers/P000-hy-unknown-imposed-grid/`: the techniques table (the fundamental inequality for events at
  a stopping time, [KCG16, Lemma 1]; the $[0,1]$-valued form is [GMS19, Lemma 1 and (6)]).
- `papers/P003-transfer-setting/`: introduction ("Change of measure in bandits": the divergence
  decomposition as [KCG16, Lemma 1] and Wald's identity as in [KCG16, Appendix A, (18)]), Table
  `tab:comparison` ("one seq. rule at a stopping time, one law; ordered history; identity (Wald)"), and
  the techniques table.
- `papers/P008-transfer-lower-bound/`: the techniques table (for events at a stopping time, [KCG16,
  Lemma 1]).
- `papers/P012-finite-classes-linear-factor/`, from version 2 on: the change of measure to the midpoint (`thm:fluct`).
- `roadmaps/StochasticBandits/KNOWN.md`: K2, K98 (Lemma 1); K105 (§1.1, Theorems 12–14, 16; checked against
  the source on 2026-12-03: the statements agree; the sign and the absence of a prefactor in Theorem 16,
  left "to be checked" in K105, are as K105 writes them, with $H'(\nu)$ for the source's name of $H(\nu)$).
