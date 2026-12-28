# ARR25: On stopping times of power-one sequential tests: tight lower and upper bounds

| | |
|---|---|
| Work | S. Agrawal, A. Ram, A. Ramdas, *On Stopping Times of Power-one Sequential Tests: Tight Lower and Upper Bounds*, arXiv preprint, 2025 (v2 2026) |
| Identifiers | arXiv 2504.19952 (v1 28 Apr 2025, by S. Agrawal and A. Ramdas; v2 17 Aug 2026, three authors, "57 pages, 1 figure"; no journal-ref) |
| Read | arXiv v2 PDF, page images: pp. 1–14, 24–29; v1 pp. 1, 5–12 (for the differences); appendices B and pp. 15–23, 30–57 of v2 not read |
| By, date | Claude Opus 5.5 (owner's revision of P009), 2026-11-30; Sections 1–3 and 6 of v1/v2 earlier by the owner's agents (26/11/2026); second reading by Claude Opus 5.5 (bibliographer), 2026-12-07: arXiv v2 PDF, page images of pp. 8, 11–12 (definitions of §3.2 with (5), $\mathcal S_C$ and $\nu$, Theorem 3.2, Lemmas 3.4–3.6 with (6)–(7) and the proof of Lemma 3.6, Lemma 3.7): the verbatim items below agree with the source |

The definitions of p. 8, (6), Theorem 3.2 and Lemmas 3.4 and 3.6 are copied verbatim from the page images of v2
(pp. 8, 11–12); the other items are summaries.

## Results (v2)

- **Definitions (§3.2, p. 8), verbatim.** "For $\Delta\in(0,1/e)$, let $F(\Delta):=\frac1{\Delta^2}\log\log\frac1\Delta$.
  […] Formally, consider the set $\mathcal S:=\{\mathbf Q:\mathrm{KL}_{\inf}(Q_i,\mathcal P)\in[e^{-2(i+1)},e^{-2i})\ \forall i\}$. (5)
  […] For $C\ge1$, define
  $\mathcal S_C:=\{\mathbf Q\in\mathcal S:\exists P_{\mathbf Q}\in\mathcal P\text{ such that }\mathrm{KL}(Q_i,P_{\mathbf Q})\le C\,\mathrm{KL}_{\inf}(Q_i,\mathcal P)\ \forall i\}$.
  […] For $c>0$, $N\in\mathbb N$, $\mathbf Q\in\mathcal S_C$, and $\tau_\alpha\in\mathcal T_\alpha$, define the counting
  function $\nu(\tau_\alpha,c,N,\mathbf Q):=\sum_{i=1}^N\mathbf 1\big(\mathbb E_{Q_i}[\tau_\alpha]<cF\big(\sqrt{\mathrm{KL}_{\inf}(Q_i,\mathcal P)}\big)\big)$."
  Here (summary) $\mathcal T_\alpha$ is the set of $\alpha$-correct power-one tests, $P[\tau_\alpha<\infty]\le\alpha$ for
  all $P\in\mathcal P$ and $Q[\tau_\alpha<\infty]=1$ for all $Q\in\mathcal Q$, and
  $\mathrm{KL}_{\inf}(Q,\mathcal P):=\inf\{\mathrm{KL}(Q,P):P\in\mathcal P\}$.
- **Theorem 3.2 (p. 8), verbatim.** "Consider $\mathcal P,\mathcal Q$ such that $\inf_{Q\in\mathcal Q}\mathrm{KL}_{\inf}(Q,\mathcal P)=0$.
  Fix $\alpha\in(0,0.5)$, $C\ge1$, and $\gamma>0$. If $\mathcal S_C\ne\emptyset$ and $\mathcal T_\alpha\ne\emptyset$, then
  $\limsup_{N\to\infty}\sup_{\tau_\alpha\in\mathcal T_\alpha}\sup_{\mathbf Q\in\mathcal S_C}\frac{\nu(\tau_\alpha,\frac{\gamma}{4C},N,\mathbf Q)}{N^\gamma}=0$."
- **Lemma 3.4 (p. 11), verbatim.** "Consider any two probability measures $Q$ and $P$. Let $\tau$ denote a stopping
  time, and let $\mathcal E$ be an $\mathcal F_\tau$-measurable event such that $Q[\mathcal E]\ge0.5$ and
  $P[\mathcal E]\le0.5$. Then, $P[\mathcal E]\ge0.25e^{-2\mathbb E_Q[\tau]\mathrm{KL}(Q,P)}$."
- **(6) (p. 11), verbatim.** "For a universal constant $d_l>0$ (to be chosen later), and $\epsilon>0$ such that
  $\alpha<0.5-\epsilon$, define events:
  $\mathcal E_U:=\{\tau_\alpha<\infty\}$, and $\mathcal E(\Delta):=\mathcal E_U\bigcap\{d_l/\Delta^2\le\tau_\alpha\le\mathbb E_Q[\tau_\alpha]/\epsilon\}$."
- **Lemma 3.6 (pp. 11–12), verbatim.** "Fix $\epsilon>0$ and $\alpha<0.5-\epsilon$, and let
  $d_l<0.5\,\mathrm{kl}(0.5-\epsilon,\alpha)$. Fix any $\tau_\alpha\in\mathcal T_\alpha$, and constants $c>0$ and $C\ge1$.
  Consider a finite sequence (of $n\ge1$ elements) $Q_i\in\mathcal Q$ and define
  $\Delta_i^2:=\mathrm{KL}_{\inf}(Q_i,\mathcal P)$. Suppose the following hold.
  1. $\Delta_i>0$ are strictly decreasing, and there exists a common anchor $P_0\in\mathcal P$ such that
  $\mathrm{KL}(Q_i,P_0)\le C\Delta_i^2$ for all $i\in[n]$.
  2. The events $\mathcal E(\Delta_i)=\mathcal E_U\cap\{d_l/\Delta_i^2\le\tau_\alpha<\mathbb E_{Q_i}[\tau_\alpha]/\epsilon\}$ are
  disjoint, and $\mathbb E_{Q_i}[\tau_\alpha]\le cF(\Delta_i)$ for all $i\in[n]$.
  Then, $\sum_{i=1}^ne^{-2cCF(\Delta_i)\Delta_i^2}\le4\alpha$. (7)"
- **Corollary 3.3 (p. 10), summary, not copied.** It generalises Farrell's lower bound for one-sided tests in a
  one-parameter exponential family. Farrell (1964) is cited for the "Farrell regime" (p. 5).
- **Related work (p. 5; text layer, Claude Opus 5.6 (revise, P009), 2026-12-28).** Robbins and Siegmund (1974) showed that
  the expected sample sizes of their tests "matched the two lower bounds established earlier by Wald [1945] and Farrell
  [1964]". So the authors credit the lower bound $\log(1/\alpha)/\mathrm{KL}$ (small error, fixed gap) to Wald (1945), not read here.
- **v1 differs (summary).** Its Theorem 3.2 has no $\mathcal S_C$ and its Lemma 3.6 no common anchor (the step
  "optimizing the right-hand side over $P'$" does not hold for a sum without a common minimiser); v2 adds the
  anchor, and its Remark 2 (p. 9) says that a fully assumption-free Farrell bound is false.

## Techniques

Proof of Lemma 3.6 (p. 12): disjoint events under one null, $P[\mathcal E_U]\ge\sum_iP[\mathcal E(\Delta_i)]$; each term
by Lemma 3.4 (a single-alternative change of measure, proved by data processing, Appendix B.3) and Lemma 3.5
($Q_i[\mathcal E(\Delta_i)]\ge\frac12$); then the common anchor $P_0$.

## Where Incognita uses it

`papers/P009-regret-beyond-log/`: related work, Table of the Appendix "Sources of the techniques" (a sum of
one-alternative changes of measure over disjoint scales, close to the anytime argument of `thm:lower`(ii), with an
exponent $2\lambda$ and no factor $\sqrt\lambda$). Version 3 (2026-12-28) also cites p. 5 for the credit to Wald (1945).
