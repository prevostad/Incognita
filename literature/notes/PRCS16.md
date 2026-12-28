# PRCS16: Batched bandit problems

| | |
|---|---|
| Work | V. Perchet, P. Rigollet, S. Chassang, E. Snowberg, *Batched Bandit Problems*, The Annals of Statistics 44(2), 660–681, 2016 |
| Identifiers | DOI 10.1214/15-AOS1381; arXiv:1505.00369 (v3, 29 Mar 2016, the IMS reprint: its first page carries the journal header "The Annals of Statistics 2016, Vol. 44, No. 2, 660–681, DOI: 10.1214/15-AOS1381"; its own page numbers are 1–25) |
| Read | arXiv:1505.00369v3 PDF, page images of pp. 3–4 (§2.2 Framework, §2.3–§2.5), p. 14 (Table 1, §5 opening, Theorem 4), p. 15 (proof of Theorem 4, start of §6), pp. 17–18 (Appendix A in full: Lemma A.1, Proposition A.1; start of Appendix B, Lemma B.1); text layer of p. 1 (header). Not read in this session: §3–§4 (ETC policies, grids), the rest of §6, Appendix B |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03. An earlier reading of the whole paper (revise P000, 2026-11-14) is recorded in `index.md`. Page numbers below are those of the arXiv reprint |

## Results

### Framework (§2.2, p. 3), verbatim extracts

- "We employ a two-armed bandit framework with horizon $T\ge2$. […] Extensions to $K$-armed bandit
  problems are mostly technical (see, for instance, [28])."
- Rewards: "i.i.d. draws $Y^{(i)}_1,Y^{(i)}_2,\ldots$ from some unknown distribution $\nu^{(i)}$ with expected value $\mu^{(i)}$. We
  assume that the distributions $\nu^{(i)}$ are standardized sub-Gaussian, that is, $\int e^{\lambda(x-\mu^{(i)})}\nu_i(dx)\le e^{\lambda^2/2}$ for
  all $\lambda\in\mathbb R$."
- Grid and policy: "For any integer $M\in[2:T]$, let $\mathcal T=\{t_1,\ldots,t_M\}$ be an ordered sequence, or *grid*, of
  integers such that $1<t_1<\cdots<t_M=T$. […] An $M$-*batch policy* is a couple $(\mathcal T,\pi)$ where
  $\mathcal T=\{t_1,\ldots,t_M\}$ is a grid and $\pi=\{\pi_t,t=1,\ldots,T\}$ is a sequence of random variables $\pi_t\in\{1,2\}$,
  indicating which arm to pull at each time $t=1,\ldots,T$, which depend only on observations from batches
  strictly prior to the current one." With $J(t)$ the index of the current batch, $\pi_t$ "can only depend on
  observations $\{Y^{(\pi_s)}_s:s\in S_1\cup\cdots\cup S_{J(t)-1}\}=\{Y^{(\pi_s)}_s:s\le t_{J(t)-1}\}$". The grid is chosen by the policy.
- Regret: $R_T=R_T(\pi)=T\mu^{(\star)}-\sum_{t=1}^T\mathbb E\mu^{(\pi_t)}$, $\Delta:=\mu^{(\star)}-\mu^{(\dagger)}>0$.

### Lower bounds (§5, pp. 14–15; Appendix A, pp. 17–18), verbatim

- **Theorem 4.** "Fix $T\ge2$ and $M\in[2:T]$. Any $M$-batch policy $(\mathcal T,\pi)$, must satisfy the following
  lower bounds:
  $\sup_{\Delta\in(0,1]}\bigl\{R_T(\Delta,\mathcal T)-\frac1{\Delta_{\mathsf{xs}}}\bigr\}\gtrsim\frac TM$,
  $\sup_{\Delta\in(0,1]}\{\Delta R_T(\Delta,\mathcal T)\}\gtrsim T^{1/M}$,
  $\sup_{\Delta\in(0,1]}\{R_T(\Delta,\mathcal T)\}\gtrsim T^{1/(2-2^{1-M})}$."
  (The subscript "xs" under the first $\Delta$ is as printed; the proof has $1/\Delta$.) These are bounds on
  the functionals $F_{\mathsf{xs}}$ (excess regret), $F_{\mathsf{cr}}$ (competitive ratio) and $F_{\mathsf{mx}}$ (maximum regret) of §4:
  **minimax bounds, uniform over $\Delta\in(0,1]$, in terms of the number of batches $M$; no
  instance-dependent constant.**
- **Proof of Theorem 4 (p. 15), summary.** $\Delta_k=1/\sqrt{t_k}$ in Proposition A.1, which gives
  $\max_k\{\frac{t_{k+1}}{4\sqrt e\,t_k}-\sqrt{t_k}\}$ for the excess regret, $\max_k\{\frac{t_{k+1}}{4\sqrt e\,t_k}\}$ for the competitive ratio,
  and $\max_k\{\frac{t_{k+1}}{4\sqrt{et_k}}\}$ for the maximum risk; then an optimisation over the grid.
- **Appendix A (p. 17).** Two Gaussian alternatives: "$P_1=\mathcal N(\Delta,1)\otimes\mathcal N(0,1)$ and $P_2=\mathcal N(0,1)\otimes\mathcal N(\Delta,1)$";
  "At a given time $t\in[T]$, the choice of $\pi_t\in\{1,2\}$ is a test between $P^t_1$ and $P^t_2$ where $P^t_i$ denotes the
  distribution of observations available at time $t$ under $P_i$."
- **Lemma A.1 (p. 18)** (see [35], Chapter 2). "Let $P_1$ and $P_2$ be two probability distributions such that
  $P_1\ll P_2$. Then for any measurable set $A$, $P_1(A)+P_2(A^c)\ge\frac12\exp(-\mathsf{KL}(P_1,P_2))$, where $\mathsf{KL}(\cdot,\cdot)$ is the
  Kullback–Leibler divergence defined by $\mathsf{KL}(P_1,P_2)=\int\log\bigl(\frac{dP_1}{dP_2}\bigr)dP_1$."
- p. 18: "As $\pi$ depends on observations $\{Y^{(\pi_s)}_s:s\in[t_{J(t)-1}]\}$, $P^t_i$ is a product distribution of at most
  $t_{J(t)-1}$ marginals. It is straightforward to show that whatever arms are observed over the history,
  $\mathsf{KL}(P^t_1,P^t_2)=t_{J(t)-1}\Delta^2/2$. Therefore, $E^t_1[R(t,\pi)]\vee E^t_2[R(t,\pi)]\ge\frac14\exp(-t_{J(t)-1}\Delta^2/2)$."
- **Proposition A.1 (p. 18).** "Fix $\mathcal T=\{t_1,\ldots,t_M\}$ and let $(\mathcal T,\pi)$ be an $M$-batch policy. There exist reward
  distributions with gap $\Delta$, such that $(\mathcal T,\pi)$ has regret bounded below as, defining $t_0:=0$,
  $R_T(\Delta,\mathcal T)\ge\Delta\sum_{j=1}^M\frac{t_j}4\exp(-t_{j-1}\Delta^2/2)$."

## Techniques

- Lower bound by a two-point test at every round between the two symmetric Gaussian instances, on the
  observations of the previous batches only (Appendix A), with Lemma A.1 (the Bretagnolle–Huber
  inequality, credited to [35], Chapter 2, i.e. Tsybakov's book; the name is not printed), then a choice of
  gaps $\Delta_k=1/\sqrt{t_k}$ adapted to the grid (proof of Theorem 4).
- Upper bounds: explore-then-commit policies on minimax, geometric and arithmetic grids (§3–§4, not
  read in this session).

## Where Incognita uses it

`papers/P000-hy-unknown-imposed-grid/`: introduction and related work ("Batched bandits with a chosen
grid": Theorem 4 as a minimax lower bound in terms of the number of batches, which the source
confirms), the ETC baseline remark of the experiments (Figure 1, Section 2.2: two arms), and the
techniques table (Appendix A, the quotation "a product distribution of at most $t_{J(t)-1}$ marginals",
copied correctly).

`papers/P015-optimality-vs-gap-uniformity/paper.tex` (version 3, 2026-12-28): Proposition A.1 and the proof of Theorem 4, as the source of the worst-case exponent.
