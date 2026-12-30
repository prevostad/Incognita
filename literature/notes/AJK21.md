# AJK21: Regret minimization in heavy-tailed bandits

| | |
|---|---|
| Work | S. Agrawal, S. Juneja, W. M. Koolen, *Regret Minimization in Heavy-Tailed Bandits*, Proceedings of the 34th Conference on Learning Theory (COLT 2021), PMLR 134:26–62 |
| Identifiers | arXiv:2102.03734 (v1); PMLR v134 PDF (the version read on 2026-11-16) |
| Read | arXiv v1 (agent, roadmap draft, 2026-11-14): abstract, §1, §2 (3)–(4), §3 Algorithm 1 and (5), §3.1 Theorem 1, Corollary 2, Theorem 3, §3.2 Proposition 4. PMLR v134 PDF (Claude Opus 5.5, write-paper P005, 2026-11-16): abstract; §2 (1), (3)–(4); §3 Algorithm 1, (5); §3.1 Theorem 1, Corollary 2; §3.3 Proposition 5, Lemma 6 and the text around them; §3.5 (computational cost); §5 Conclusion (the four remarks); Appendix A Lemmas 7–8; Appendix B.1 Lemma 11, B.1.1 (proof of Proposition 5), Remark 12 |
| By, date | see the row above; and Claude Opus 5.5 (bibliographer), 2026-11-20: the PMLR v134 PDF (proceedings.mlr.press/v134/agrawal21a/agrawal21a.pdf, header "Proceedings of Machine Learning Research vol 134:1–37, 2021"), page images of pp. 3–6 (end of §1, §2 with (2)–(4), §3 with Algorithm 1 and (5), §3.1 with Theorem 1, Corollary 2, Theorem 3) and (1) in the text layer: compared with this note, they agree |

## Results

Statements copied from the PMLR text layer; formulas rebuilt in LaTeX with the paper's symbols. Here
$\mathcal L_B:=\{\eta\in\mathcal P(\mathbb R):\mathbb E_\eta|X|^{1+\epsilon}\le B\}$ ((1)), and
$\mathrm{KL}_{\inf}^{\mathcal L}(\eta,x):=\inf\{\mathrm{KL}(\eta,\kappa):\kappa\in\mathcal L,\ m(\kappa)\ge x\}$ ((3), a
**non-strict** inequality); arm 1 has the largest mean; $N_a(n)$ is the number of samples of arm $a$ in $n-1$
rounds. (The source defines the count twice: §2, after (2), "$N_a(T)$ denotes the number of times arm $a$
has been pulled in $T$ trials"; §3, before Algorithm 1, "we denote by $N_a(n)$ the number of times arm $a$
has been sampled in $n-1$ rounds". The two differ by at most one pull, which does not change the limit
of Corollary 2; checked on pp. 4–5 of the PMLR PDF, 2026-11-20.)

- **Algorithm 1 (KLinf-UCB).** One sample per arm; then, repeatedly, compute
  $U_a(n)=\sup\{x\in\mathbb R:N_a(n)\,\mathrm{KL}_{\inf}(\hat\mu_a(n),x)\le g_a(n)\}$ for each arm, pick
  $A_n=\arg\max_aU_a(n)$ (ties arbitrary) and sample it for a batch of $B_j=\max\{1,\lceil\tilde\eta N_{A_n}(n)\rceil\}$
  trials. Equivalently (5): $U_a(n)=\max\{\mathbb E_\eta(X):\eta\in\mathcal L,\ N_a(n)\mathrm{KL}(\hat\mu_a(n),\eta)\le g_a(n)\}$.
- **Theorem 1.** "Let $T>K\ge2$, $\mu\in\mathcal L^K$, $\tilde\eta\ge0$, and
  $g_a(t)=\log(t)+2\log\log(t)+2\log(1+N_a(t))+1$. For each sub-optimal arm $a$,
  KLinf-UCB$(K,B,\epsilon,\tilde\eta,g_a(\cdot))$ has $\mathbb E(N_a(T))$ at most
  $(1+\tilde\eta)\Big(\frac{\log T}{\mathrm{KL}_{\inf}(\mu_a,m(\mu_1))}+\frac{3(\log T)^{2/3}(c'_\mu)^{1/3}}{2(\mathrm{KL}_{\inf}(\mu_a,m(\mu_1)))^{4/3}}+O((\log T)^{1/3})+O(\log\log(T))\Big)$."
  "$c'_\mu>0$ is a bandit instance-dependent constant."
- **Corollary 2.** "For $\mu\in\mathcal L^K$, $\tilde\eta\ge0$, and $g_a(t)=\log(t)+2\log\log(t)+2\log(1+N_a(t))+1$,
  KLinf-UCB, with inputs $(K,B,\epsilon,\tilde\eta,g_a(\cdot))$ is asymptotically optimal up to a factor of
  $(1+\tilde\eta)$, i.e., $\limsup_{T\to\infty}\frac{\mathbb E(N_a(T))}{\log(T)}\le\frac{1+\tilde\eta}{\mathrm{KL}_{\inf}(\mu_a,m(\mu_1))}$."
- **Proposition 5.** "For $x\ge0$, $b\in[K]$,
  $\mathbb P\big(\exists n\in\mathbb N:N_b(n)\,\mathrm{KL}_{\inf}(\hat\mu_b(n),m(\mu_b))-1-2\log(1+N_b(n))\ge x\big)\le e^{-x}$."
- **Lemma 6.** "For $\mu\in\mathcal L^K$, $0<\delta<\min_{a\ne1}\mathrm{KL}_{\inf}(\mu_a,m(\mu_1))$, and $b\in[K]$, there
  exists $c_\mu>0$ such that $\mathbb P\big(\mathrm{KL}_{\inf}(\hat\mu_{b,s},m(\mu_1))\le\mathrm{KL}_{\inf}(\mu_b,m(\mu_1))-\delta\big)\le e^{-sc_\mu\delta^2}$."
- **Lemma 7 (dual, from Agrawal et al. 2020a, Theorem 12).** For $\eta\in\mathcal P(\mathbb R)$ and $|x|^{1+\epsilon}<B$,
  $\mathrm{KL}_{\inf}(\eta,x)=\max_{(\lambda_1,\lambda_2)\in R(x,B)}\mathbb E_\eta\log\big(1-(X-x)\lambda_1-(B-|X|^{1+\epsilon})\lambda_2\big)$,
  with an explicit compact region $R(x,B)\subset[0,\infty)^2$ (Lemma 8); the maximiser is unique, and an
  optimal primal law has at most one atom outside $\mathrm{Supp}(\eta)$, where the dual integrand vanishes.
- **Lemma 11 (from Agrawal et al. 2020b, Lemma E.1).** "Let $\Lambda\subseteq\mathbb R^d$ be a compact and convex
  subset and let $q$ be the uniform distribution on $\Lambda$. Let $g_i:\Lambda\to\mathbb R$ be any series of
  exp-concave functions. Then $\max_{\lambda\in\Lambda}\sum_{i=1}^Tg_i(\lambda)\le\log\mathbb E_{\lambda\sim q}e^{\sum_{i=1}^Tg_i(\lambda)}+d\log(T+1)+1$."
- **Proof of Proposition 5 (B.1.1).** The dual of Lemma 7 at $x=m(\mu_b)$ writes $N_b\mathrm{KL}_{\inf}$ as a maximum of
  sums of logarithms of i.i.d. variables with mean at most 1; the mixture over the uniform prior on
  $R(m(\mu_b),B)$ is a nonnegative supermartingale; Lemma 11 and Ville's inequality conclude.
- **§3.5.** Computing the index of an arm costs time linear in its number of samples, so the unbatched
  algorithm ($\tilde\eta=0$) has a total cost quadratic in the number of rounds; the batched one is almost
  linear.
- **§5, third remark.** Extending the approach to a bounded *centred* moment is posed as a natural
  problem; such a constraint "is no longer a convex constraint in the distribution", so the class and
  the $\mathrm{KL}_{\inf}$ problem become non-convex, and handling this "would require development of more
  nuanced techniques". (In arXiv v1 the remark has only its first sentence.)
- **§5, fourth remark, and Remark 12.** The concentration proof of Proposition 5 only uses that the
  conditional mean is fixed and the conditional moment bounded.

## Numbering of the appendices: arXiv v1 and PMLR

Checked by Claude Opus 5.5 (bibliographer), 2026-12-04, in the text layers of arXiv:2102.03734v1
(arxiv.org/pdf/2102.03734v1) and of the PMLR v134 PDF. The numbered results of the main text (Theorem 1,
Corollary 2, Theorem 3, Propositions 4–5, Lemma 6) have the same numbers in both; the appendices do not:

| Content | arXiv v1 | PMLR v134 |
|---|---|---|
| "Towards proving Proposition 5" | Appendix B.4 (p. 24) | Appendix B.1 |
| the mixture lemma borrowed from Agrawal et al. (2020b) | Lemma 17 | Lemma 11 ("(Agrawal et al., 2020b, Lemma E.1)") |
| proof of Proposition 5 | B.4.1, with the display (18) | B.1.1 |
| proof of Lemma 6 | B.1 | B.2 |
| — | — | B.4 "Bounding the deviations of optimal arm" |

The main text points to "Section B.4" (arXiv v1, §3.3) and to "Section B.1" (PMLR) for the proof of
Proposition 5. The proof in arXiv v1 B.4.1 reads, in summary: if $\mu_b$ is the Dirac mass at
$B^{1/(1+\epsilon)}$ the claim is vacuous; otherwise the dual of Lemma 7 writes
$N_b(n)\mathrm{KL}_{\inf}(\hat\mu_b(n),m(\mu_b))$ as a maximum over $R(m(\mu_b),B)$, $U_b(n)$ is the mixture of
the products $\prod_{i\le N_b(n)}(1-\lambda_1(X_i-m(\mu_b))-\lambda_2(B-f(X_i)))$ over the uniform law on that
region, Lemma 17 with $d=2$ gives $N_b(n)\mathrm{KL}_{\inf}(\hat\mu_b(n),m(\mu_b))\le\log U_b(n)+2\log(1+N_b(n))+1$
(18), and Ville's inequality concludes.

## Techniques

- Dual formula of $\mathrm{KL}_{\inf}$ under a moment constraint, from Lagrangian duality (Lemma 7, credited to
  Agrawal et al. 2020a).
- Mixture of the supermartingales $\prod_i(\text{dual integrand})$ over a uniform prior on the compact
  dual region, with the universal-portfolio bound $d\log(T+1)+1$ (Lemma 11, credited to Agrawal et al.
  2020b and to universal portfolios), and Ville's inequality: an anytime upper deviation for
  $N\,\mathrm{KL}_{\inf}$ at the true mean (Proposition 5).
- Regret decomposition of KL-UCB type with the threshold $\log t+2\log\log t+2\log(1+N)+1$ (§3.3).

## Where Incognita uses it

- `papers/P005-bounded-kurtosis/`: node `cite:AJK21-cor2`; the algorithm and its threshold (Section 2),
  the comparison (Introduction), the proof of the upper deviation (technique credited), Appendix
  "Sources of the techniques". Since version 2 (2026-12-30) P005 credits the dual of Lemma 7 to its source,
  [AJG20, Theorem 12] ([note](AJG20.md)).
- `papers/P004-imed-finite-variance/`: the proof of `lem:pa-assumptions` and the appendix "Sources of the
  techniques" cite "[AJK21, Proposition 5, (proof in) Appendix B.4.1]". The refs.bib of P004 points to the
  PMLR version, where that proof is Appendix B.1.1 and Appendix B.4 is about the optimal arm; B.4.1 is the
  arXiv v1 numbering (table above). The content credited (mixture over the two dual variables, Ville's
  inequality) is the one of that proof. Since version 2 of P004 (2026-12-28), its refs.bib says that these are the
  numbers of arXiv v1.
- `roadmaps/StochasticBandits/KNOWN.md`: K17, K50.

Checked 2026-12-07 (bibliographer, against Corollary 2 above): the node `cite:AJK21-cor2` of P005 is Corollary 2 with $\epsilon$ renamed $\beta$, $m(\mu_1)$ written $\mu^*$ and the non-strict $\mathrm{KL}_{\inf}^{\mathcal L}$ of (3); the renaming line records the count convention ($n-1$ rounds), which does not change the limit.
- `papers/P019-sequential-to-batched/`: node `cite:AJK21-cor2` (Corollary 2, for two arms); KL$_{\inf}$-UCB is the box of `cor:families`(d).
