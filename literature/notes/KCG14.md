# KCG14: On the complexity of A/B testing

| | |
|---|---|
| Work | E. Kaufmann, O. Cappé, A. Garivier, *On the Complexity of A/B Testing*, Proceedings of The 27th Conference on Learning Theory (COLT 2014), PMLR 35:461–481 |
| Identifiers | https://proceedings.mlr.press/v35/kaufmann14.html; arXiv:1405.3224 (v1 13 May 2014, v2 24 February 2015) |
| Read | arXiv v2 PDF, text layer: abstract, §2 (Theorems 1–2), §4 (Propositions 6–7), §6.1 (Lemma 8, proof of Theorem 1), App. D (Lemma 15 and Remark 16). Theorem 2, Lemma 15 and Remark 16 compared with the PMLR PDF: the same. Not read: §3, §5, §6.2, App. A–C |
| By, date | Claude Opus 5.6 (revise, P012), 2026-12-30 |

## Results

Two-armed bandit models $\nu=(\nu_1,\nu_2)$ in an identifiable class $\mathcal M$; $p_t(\nu)$ is the probability of recommending the wrong arm
after $t$ draws.

- **Theorem 2 (§2), first part, verbatim.** "Let $\nu=(\nu_1,\nu_2)$ be a two-armed bandit model such that $\mu_1>\mu_2$. In the fixed-budget
  setting, any consistent algorithm using a uniform sampling strategy satisfies
  $$\limsup_{t\to\infty}-\frac1t\log p_t(\nu)\le I^*(\nu)\quad\text{where}\quad I^*(\nu):=\inf_{(\nu'_1,\nu'_2)\in\mathcal M:\mu'_1<\mu'_2}\frac{\mathrm{KL}(\nu'_1,\nu_1)+\mathrm{KL}(\nu'_2,\nu_2)}2.$$"
  The second part is the fixed-confidence counterpart, with $I_*(\nu)$, where the arguments of the divergences are exchanged. The
  proof is "easily adapted" from that of Theorem 1 (§6.1): Lemma 8 (change of distribution for an event), consistency under $\nu$
  and $\nu'$, each arm drawn half of the time.
- **Lemma 15 and Remark 16 (App. D), summary.** For exponential families, the probability that the empirical means of $n_1$ and $n_2$
  samples are in the wrong order is at most $\exp(-(n_1+n_2)g_\alpha(\theta_1,\theta_2))$ (12), with $g_\alpha$ as in [KCG16, Lemma 27]. At
  $n_1=n_2=t/2$ the exponent is $\frac12[\mathrm K(\frac{\theta_1+\theta_2}2,\theta_1)+\mathrm K(\frac{\theta_1+\theta_2}2,\theta_2)]\,t$ (the remark prints the arguments of $\mathrm K$ in
  the other order, against (12)), "which shows that uniform sampling matches the lower bound of Theorem 2".

(Remark of the reader: the law of natural parameter $(\theta_1+\theta_2)/2$ is the normalised geometric mean of the two laws, and $I^*(\nu)$ is
their Bhattacharyya distance, by [vEH14, (53)] at the order $\frac12$.)

## Techniques

- Change of measure, in a bandit lower bound, to an instance whose two arms have laws close to a common law; in an exponential
  family the best one is the normalised geometric mean. One instance is compared; there is no regret and there are no batches.

## Where Incognita uses it

- `papers/P012-finite-classes-linear-factor/`, from version 2 on: the change of measure to the midpoint (`thm:fluct`).
