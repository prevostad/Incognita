# JTXHXG21: Almost optimal anytime algorithm for batched multi-armed bandits

| | |
|---|---|
| Work | T. Jin, J. Tang, P. Xu, K. Huang, X. Xiao, Q. Gu, *Almost Optimal Anytime Algorithm for Batched Multi-Armed Bandits*, Proceedings of the 38th International Conference on Machine Learning, PMLR 139, 2021 (footer of p. 1) |
| Identifiers | PMLR PDF https://proceedings.mlr.press/v139/jin21c/jin21c.pdf (10 pages) and supplement jin21c-supp.pdf (15 pages) |
| Read | Main PDF, page images of pp. 1–2 (abstract, §1 with (1), contributions, start of §2.1) and p. 5 (Algorithms 5–6, §4.1 Theorems 2–3, §4.2 Theorem 4 and the sentence after it); supplement, page images of pp. 12–14 (end of the proof of Lemma 6; Appendix C in full: Lemmas 7–8, proof of Theorem 4 with (29)–(32); start of Appendix D). Not read in this session: §2.2–§3 (BABA), §5–§6, Appendices A–B |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03. Earlier readings of the whole paper (owner's session for P000) are recorded in `index.md` |

## Results

### Setting (§1, pp. 1–2)

- "we have a set $[K]=\{1,2,\ldots,K\}$ of $K$ arms, where each arm $i$ is associated with a reward
  distribution of some canonical one-dimensional exponential family with mean $\mu_i$. We assume the best
  arm is unique. Without loss of generality, we assume that arm 1 has the maximum expected reward
  throughout the paper, i.e., $\mu_1>\mu_i$ for any $i\in[K]/\setminus\{1\}$" (as printed).
- Grid: "the time horizon $T$ is divided into batches represented by a grid $\mathcal T=\{t_1,t_2,\ldots\}$, which
  means after $j$-th batch, the total number of pulls of all arms reaches $t_j$. In this paper, we study
  the static grid setting (Perchet et al., 2016; Gao et al., 2019), i.e., $t_1,t_2,\ldots$ are predefined
  numbers. At each time step $t$, there exists a unique $j$ such that $t_{j-1}<t\le t_j$, and the agent makes a
  decision on pulling arm $A_t$ based on all the outcomes up to time $t_{j-1}$." The grid is chosen by the
  algorithm (static: fixed in advance, not adaptive); the horizon is unknown (anytime).
- Regret $R_T=T\cdot\mu_1-\mathbb E[\sum_{t=1}^T\mu_{A_t}]$; (1), credited to Lai & Robbins (1985):
  "$\liminf_{T\to\infty}\frac{R_T}{\log T}\ge\sum_{i\in[K]\setminus\{1\}}\frac{\Delta_i}{\mathrm{kl}(\mu_i,\mu_1)}$, (1) where $\Delta_i:=\mu_1-\mu_i$ and $\mathrm{kl}(\mu,\mu')$ is
  the Kullback-Leibler divergence between two distributions with mean $\mu$ and mean $\mu'$. We refer to
  $\lim_{T\to\infty}\frac{R_T}{\log T}$ as the asymptotic regret rate, and say that the algorithm is asymptotically optimal if
  its asymptotic regret rate matches the right hand side of (1)."
- p. 2: "Besson & Kaufmann (2018) conjectured that no anytime algorithm can achieve the asymptotically
  optimal regret with the exponential time grid (i.e., $t_i=a^{b^i}$ for some constants $a$ and $b$)
  incurring $\mathcal O(\log\log T)$ batches."

### Main results (§4, p. 5), verbatim

- **Theorem 2 (Batch Complexity).** "For any input $\alpha\in\mathcal O_T(1)$ and $I_1$ satisfying (6), the number of
  batches for Algorithm 1 is $O(\log\log T\cdot\mathrm{ilog}^\alpha(T))$." ($\mathrm{ilog}^\alpha$: the logarithm iterated $\alpha$ times,
  footnote 1.)
- **Theorem 3 (Regret).** "For any input $\alpha\in\mathcal O_T(1)$ and $I_1$ satisfying (6), Algorithm 1 achieves the
  asymptotically optimal regret, i.e., $\lim_{T\to\infty}\frac{R_T}{\log T}=\sum_{i=2}^K\frac{\Delta_i}{\mathrm{kl}(\mu_i,\mu_1)}$."
- **Theorem 4.** "For any static grid and constant $c>0$, no anytime algorithm can achieve the
  asymptotically optimal regret in (1) within $c\log\log T$ batches." Introduced by: "Besson & Kaufmann
  (2018) conjectures that *the geometric doubling trick can never bring the right constant in asymptotic
  regret bound* in (1). We present a lower bound that theoretically confirms this conjecture." Followed
  by: "this is the first lower bound for anytime batched bandit problem in the literature".
  **No quantitative factor is stated.**

### Appendix C, proof of Theorem 4 (supplement, pp. 12–14)

- **Lemma 7** "(Lemma 15.1 of Lattimore & Szepesvári (2020))": the divergence decomposition
  $\mathrm{KL}(\mathbb P_\nu,\mathbb P_{\nu'})=\sum_{i=1}^K\mathbb E_\nu[T_i(N)]\mathrm{KL}(P_i,P'_i)$ for the $N$-round interconnection.
- **Lemma 8** "(Lemma 14.2 of Lattimore & Szepesvári (2020))": "$P(A)+Q(A^c)\ge\frac12\exp(-\mathrm{KL}(P,Q))$"
  (the Bretagnolle–Huber inequality, not named in the source).
- Proof, summary. Assume $c>1$ and a strategy with static grid $t_1<t_2<\cdots$ that is asymptotically optimal
  with at most $c\log\log T$ batches; with $\epsilon=1/(16c)$: (29) $s\le c\log\log T$ for $t_s\le T<t_{s+1}$, and (30)
  $\frac{R_T}{\log T}\le\sum_{i=2}^K\frac{(1+\epsilon)\Delta_i}{\mathrm{kl}(\mu_i,\mu_1)}$. A pigeonhole argument on the grid $M_i=(t_{j'})^{x^i}$, $x=e^{1/(4c)}$,
  gives (31): $t_j\le N_n<N_{n+1}<t_{j+1}$ with $N_{n+1}=(N_n)^x$. Then for one suboptimal arm $i$, $\nu'$ raises
  its mean to $\mu'_i>\mu_1$ with $\mathrm{kl}(\mu_i,\mu'_i)\le\mathrm{kl}(\mu_i,\mu_1)+\epsilon'$; "Note that the interconnection before
  time $N_{n+1}$ is $t_j$", so Lemma 7 bounds the divergence by $\mathbb E_{\nu\pi}[T_i(t_j)](\mathrm{kl}(\mu_i,\mu_1)+\epsilon')$, Lemma 8
  and the regrets at $N_{n+1}$ under $\nu$ and $\nu'$ give
  $\frac{\mathbb E_{\nu\pi}[T_i(t_j)]}{\log(t_j)}\ge\frac{x(1-\epsilon')}{\mathrm{kl}(\mu_i,\mu_1)+\epsilon'}$, contradicting (30).
- As printed, the last step reads "$\ge\bigl(1+\frac c4\bigr)\frac{(1-\epsilon')}{\mathrm{kl}(\mu_i,\mu_1)+\epsilon'}$, where the last inequality is because
  $x=e^{1/(4c)}\ge1+\frac1{4c}$", and (32) has $1+c/8$: the factors $1+c/4$ and $1+c/8$ are as printed (with
  $x=e^{1/(4c)}$ one gets $1+\frac1{4c}$; presumably $1+\frac1{4c}$ and $1+\frac1{8c}$ are meant). Not used here.

## Techniques

- Lower bound (Appendix C): change of measure on one arm over the observations before a batch end
  $t_j$ (the divergence decomposition, Lemma 7, and the Bretagnolle–Huber inequality, Lemma 8, both
  taken from LS), evaluated at a later round $N_{n+1}=(N_n)^x$ inside the same batch; a pigeonhole argument
  on a doubly exponential auxiliary grid finds such a batch. The factor obtained is the ratio
  $\log N_{n+1}/\log t_j\ge x$.
- Upper bound: the BABA algorithm (Algorithms 1–6), epochs of five batches (exploration, elimination,
  confident exploration, exploitation), not read in this session.

## Where Incognita uses it

- `papers/P000-hy-unknown-imposed-grid/`: introduction and "What is new" (Theorem 4 as the closest
  published lower bound, "without a constant"), the related-work passage "Anytime learners on static
  grids" (Theorem 4 and its proof in Appendix C), Table `tab:related`, the BABA baseline of the
  experiments (Algorithms 1–6, Section 3.1, Section 6), and the techniques table. P000's description of
  Theorem 4 and of its proof agrees with the source: one change of measure on the observations before a
  batch end, Lemma 8 (Bretagnolle–Huber), a factor at most the ratio of the logarithms of consecutive
  grid points, and no quantitative factor in the statement.
- `papers/P006-batched-setting/`: related work (Theorem 4; anytime learners on a static grid chosen by
  the learner).
- `papers/P019-sequential-to-batched/`: Theorem 4 in `sec:related` (exponential families, no constant).
