# LHCS23: Optimality of Thompson sampling with noninformative priors for Pareto bandits

| | |
|---|---|
| Work | J. Lee, J. Honda, C.-K. Chiang, M. Sugiyama, *Optimality of Thompson Sampling with Noninformative Priors for Pareto Bandits*, Proceedings of the 40th International Conference on Machine Learning (ICML 2023), PMLR 202:18810–18851, 2023 |
| Identifiers | arXiv 2302.01544 |
| Read | arXiv:2302.01544v1 (3 Feb 2023) PDF, text layer: §1–§3.1, Theorem 3 with the text around it (§4), Appendix D (the setting, (58)–(62), start of D.1). PMLR version (the PDF of the proceedings page), text layer: Theorem 3 with the text before it (§4), Appendix D: the opening to (59), the end of D.2, Theorem 18 (statement). Not read: the other proofs, the rest of the PMLR version |
| By, date | Claude Opus 5.6 (revise, P004), 2026-12-28; Claude Opus 5.6 (bibliographer), 2026-12-30 (metadata, PMLR version of Theorem 3) |

## Results

- **Setting (§2, §3).** Rewards $\mathrm{Pa}(\kappa_a,\alpha_a)$ with density $\alpha\kappa^\alpha x^{-\alpha-1}$ on $[\kappa,\infty)$, both parameters
  unknown, $\alpha_a>1$. Thompson sampling (STS) with the prior $\pi(\kappa,\alpha)\propto\alpha^{-k}/\kappa$, $k\in\mathbb Z$: $k=0$ is the Jeffreys
  prior, $k=1$ the reference prior.
- **Theorem 3 (§4), arXiv v1, verbatim up to the name of the second constant.** "Consider a two-armed bandit problem where $\kappa_1=\kappa_2$ and
  $1<\alpha_1<\alpha_2$. When $\tilde\alpha_1(t)$ and $\tilde\kappa_1(t)$ are sampled from the posteriors in (7) and (8), respectively and
  $\tilde\mu_2(t)=\mu_2$ holds, there exists a constant $C(\alpha_1,\alpha_2)>0$ satisfying
  $\liminf_{T\to\infty}\frac{\mathbb E[\mathrm{Reg}(T)]}{\log T}\ge C(\alpha_1,\alpha_2)$, where $C(\alpha_1,\alpha_2)>\mathrm{KL}_{\inf}(2)$ holds for some
  instances. In particular, for $k\in\mathbb Z_{\le0}$, there exists $C'(\alpha_1,\alpha_2)$ satisfying
  $\liminf_{T\to\infty}\frac{\mathbb E[\mathrm{Reg}(T)]}{\sqrt T}\ge C'(\alpha_1,\alpha_2)$."
- **Theorem 3 (§4), PMLR version, verbatim up to the layout** (same number). "Consider a two-armed bandit problem where
  $\kappa_1=\kappa_2$ and $1<\alpha_1<\alpha_2$. When $\tilde\alpha_1(t)$ and $\tilde\kappa_1(t)$ are sampled from the posteriors in
  (8) and (9) with prior parameter $k\in\mathbb Z_{\le1}$, respectively and $\tilde\mu_2(t)=\mu_2$ holds, there exists a constant
  $C(\alpha_1,\alpha_2)>0$ satisfying $\liminf_{T\to\infty}\frac{\mathbb E[\mathrm{Reg}(T)]}{\log T}\ge C(\alpha_1,\alpha_2)$, where
  $C(\alpha_1,\alpha_2)>\frac{\Delta_2}{\mathrm{KL}_{\inf}(2)}$ holds for some instances. In particular, for $k\in\mathbb Z_{\le0}$, there
  exists $C'(\alpha_1,\alpha_2)>0$ satisfying
  $\liminf_{T\to\infty}\frac{\mathbb E[\mathrm{Reg}(T)]}{\sqrt T}\ge C'(\alpha_1,\alpha_2)$."
  Three differences with v1: the hypothesis $k\le1$ is printed; the comparison is with $\Delta_2/\mathrm{KL}_{\inf}(2)$, the
  constant of the lower bound, not with $\mathrm{KL}_{\inf}(2)$; $C'>0$ is printed. **Use the PMLR statement.**
- **Theorem 18 (Appendix D.3, PMLR version; not found in arXiv v1), summary.** The same two lower bounds when
  $\kappa_1<\kappa_2$, with constants that do not depend on $\alpha_2$.

## Techniques

- The method of [HT14, §6]: the pulls of arm 2 while $N_1=2$ (Appendix D, (58)). The bad event is an over-estimated shape
  $\hat\alpha_1$, that is two nearly equal first rewards, not one extreme reward.

## Where Incognita uses it

`papers/P004-imed-finite-variance/` (version 2), `sec:counter` and `sec:attribution`: "see also" next to [HT14, Theorem 2].
