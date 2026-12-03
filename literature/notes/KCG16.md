# KCG16: On the complexity of best-arm identification in multi-armed bandit models

| | |
|---|---|
| Work | E. Kaufmann, O. Cappé, A. Garivier, *On the Complexity of Best-Arm Identification in Multi-Armed Bandit Models*, Journal of Machine Learning Research 17 (2016) 1–42 (header of p. 1: "Submitted 7/14; Revised 2/15; Published 1/16"; editor Gábor Lugosi) |
| Identifiers | JMLR PDF https://jmlr.org/papers/volume17/kaufman16a/kaufman16a.pdf; arXiv:1407.4443 |
| Read | JMLR PDF: page images of pp. 6–7 (§1.2 "Content of the Paper", §2 opening: KL, identifiable classes, Lemma 1, Remark 2, (3)) and pp. 25–26 (A.1 "Proof of Lemma 1": Lemma 19, (18), proof of Lemma 19 with (19); A.2 proof of Lemma 15, Lemma 20); text layer of p. 1 (header) and p. 24 (Appendix A opening, the log-likelihood ratio $L_t$, Lemma 18 statement). Not read: the definition of the filtration $(\mathcal F_t)$ in §1, Appendix A.3 (proof of Lemma 18), Appendix B |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03. Earlier readings (JMLR PDF and arXiv v2 HTML, 2026-11-14 to 2026-11-17) are recorded in `index.md` |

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

## Techniques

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
