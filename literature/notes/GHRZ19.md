# GHRZ19: Batched multi-armed bandits problem

| | |
|---|---|
| Work | Z. Gao, Y. Han, Z. Ren, Z. Zhou, *Batched Multi-armed Bandits Problem*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019) |
| Identifiers | arXiv:1904.01763 (v3, "26 Oct 2019" in the margin of p. 1) |
| Read | arXiv:1904.01763v3 PDF: text layer of p. 1 (§1 setting); page images of pp. 2–9 (§1: (1)–(2), Theorems 1–3, Corollaries 1–2, §1.1–§1.3; §2: BaSE, the grids (3), Algorithm 1, Theorem 4 with (4)–(5), Lemma 1, the proof of Theorem 4 for the minimax grid with (6)–(8); §3.1: Lemma 2, (9), Lemma 3, Remarks 1–2, (10); §3.2: (11), Lemmas 4–5 and the sketch; §4 Experiments and Figure 1) and of pp. 14–15 (B.3 proof of Lemma 3; B.4 proof of Lemma 4 with (17)–(19); start of B.5). Not read in this session: Appendices A, B.1–B.2, the rest of B.5, C |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-03. An earlier reading of the whole paper (revise P000, 2026-11-14) is recorded in `index.md` |

## Results

### Setting (§1, pp. 1–2)

- p. 1 (text layer): "Throughout this paper we assume that the reward follows a Gaussian distribution, i.e.,
  $\nu^{(i)}=\mathcal N(\mu^{(i)},1)$, where generalizations to general sub-Gaussian rewards and variances are
  straightforward." Grid $\mathcal T=\{t_1,\cdots,t_M\}$, $1\le t_1<t_2<\cdots<t_M=T$, either "Static grid: the grid […] is fixed
  ahead of time, before sampling any arms" or "Adaptive grid: for $j\in[M]$, the grid value $t_j$ may be
  determined after observing the rewards up to time $t_{j-1}$ and using some external randomness." The grid
  is chosen by the policy; "the policy $\pi_t$ only depends on observations strictly anterior to the current
  batch of $t$" (p. 2).
- (1)–(2): $R^\star_{\text{min-max}}(K,M,T)\triangleq\inf_{\pi\in\Pi_{M,T}}\sup_{\{\mu^{(i)}\}_{i=1}^K:\Delta_i\le\sqrt K}\mathbb E[R_T(\pi)]$ and
  $R^\star_{\text{pro-dep}}(K,M,T)\triangleq\inf_{\pi\in\Pi_{M,T}}\sup_{\Delta>0}\Delta\cdot\sup_{\{\mu^{(i)}\}_{i=1}^K:\Delta_i\in\{0\}\cup[\Delta,\sqrt K]}\mathbb E[R_T(\pi)]$.

### Main results, verbatim

- **Theorem 2 (p. 2).** "For the $M$-batched $K$-armed bandit problem with time horizon $T$ and any static grid,
  the minimax and problem-dependent regrets can be lower bounded as
  $R^\star_{\text{min-max}}(K,M,T)\ge c\cdot\sqrt KT^{\frac1{2-2^{1-M}}}$, $R^\star_{\text{pro-dep}}(K,M,T)\ge c\cdot KT^{\frac1M}$, where $c>0$ is a numerical
  constant independent of $K,M,T$."
- **Theorem 3 (p. 3).** The same for "any adaptive grid", with $cM^{-2}$ in place of $c$.
- **Theorem 4 (p. 5).** "Consider an $M$-batched, $K$-armed bandit problem where the time horizon is $T$. let
  $\pi^1_{\text{BaSE}}$ be the BaSE policy equipped with the grid $\mathcal T_{\text{minimax}}$ and $\pi^2_{\text{BaSE}}$ be the BaSE policy equipped with
  the grid $\mathcal T_{\text{geometric}}$. For $\gamma\ge12$ and $\max_{i\in[K]}\Delta_i=O(\sqrt K)$, we have
  $\mathbb E[R_T(\pi^1_{\text{BaSE}})]\le C\log K\sqrt{\log(KT)}\cdot\sqrt KT^{\frac1{2-2^{1-M}}}$, (4)
  $\mathbb E[R_T(\pi^2_{\text{BaSE}})]\le C\log K\log(KT)\cdot\frac{KT^{1/M}}{\min_{i\ne\star}\Delta_i}$, (5)
  where $C>0$ is a numerical constant independent of $K,M$ and $T$."
- **Algorithm 1 (BaSE), p. 5.** Input: arms, $T$, $M$, grid $\mathcal T=\{t_1,\ldots,t_M\}$, tuning parameter $\gamma$. For
  $m=1,\ldots,M-1$: during $[t_{m-1}+1,t_m]$ pull the active arms the same number of times; at $t_m$, remove arm $i$
  if "$\bar Y^{\max}(t_m)-\bar Y^i(t_m)\ge\sqrt{\gamma\log(TK)/\tau_m}$"; in the last batch pull an arm of largest average.
  Grids (3): minimax $u_1=a$, $u_m=a\sqrt{u_{m-1}}$; geometric $u'_1=b$, $u'_m=bu'_{m-1}$; $t_m=\lfloor u_m\rfloor$.
- **Lemma 2 (§3.1, p. 7).** "For any static grid $0=t_0<t_1<\cdots<t_M=T$ and the smallest gap $\Delta\in(0,\sqrt K]$, the
  following minimax lower bound holds for any policy $\pi$ under this grid:
  $\sup_{\{\mu^{(i)}\}_{i=1}^K:\Delta_i\in\{0\}\cup[\Delta,\sqrt K]}\mathbb E[R_T(\pi)]\ge\Delta\cdot\sum_{j=1}^M\frac{t_j-t_{j-1}}4\exp\bigl(-\frac{2t_{j-1}\Delta^2}{K-1}\bigr)$."
- **Lemma 3 (p. 7).** "Let $Q_1,\cdots,Q_n$ be probability measures on some common probability space $(\Omega,\mathcal F)$, and
  $\Psi:\Omega\to[n]$ be any measurable function (i.e., test). Then for any tree $T=([n],E)$ with vertex set $[n]$ and
  edge set $E$, we have $\frac1n\sum_{i=1}^nQ_i(\Psi\ne i)\ge\sum_{(i,j)\in E}\frac1{2n}\exp(-D_{\text{KL}}(Q_i\|Q_j))$."
- **Lemmas 4–5 (§3.2, p. 8).** With $T_j=\lfloor T^{\frac{1-2^{-j}}{1-2^{-M}}}\rfloor$, $\Delta_j=\frac{\sqrt K}{36M}\cdot T^{-\frac{1-2^{1-j}}{2(1-2^{-M})}}$ (11), $A_j=\{t_{j-1}<T_{j-1},t_j\ge T_j\}$,
  $P_{j,k}$ the Gaussian product with means $\Delta_j+\Delta_M$ on arm $k$ and $\Delta_M$ on arm $K$, and
  $p_j=\frac1{K-1}\sum_{k=1}^{K-1}P_{j,k}(A_j)$, $p_M=P_M(A_M)$: "**Lemma 4.** If $p_j\ge\frac1{2M}$ for some $j\in[M]$, then we have
  $\sup_{\{\mu^{(i)}\}_{i=1}^K:\Delta_i\le\sqrt K}\mathbb E[R_T(\pi)]\ge cM^{-2}\cdot\sqrt KT^{\frac1{2-2^{1-M}}}$, where $c>0$ is a numerical constant
  independent of $(K,M,T)$ and $(\pi,\mathcal T)$." "**Lemma 5.** The following inequality holds: $\sum_{j=1}^Mp_j\ge\frac12$."

## Techniques

- Static grids (§3.1): a multiple hypothesis test between $K$ Gaussian products at every round, on the
  observations of the previous batches, with the tree form of the two-point bound (Lemma 3, through
  $\int\min\{dQ_i,dQ_j\}=1-\mathrm{TV}$ and Lemmas 6–7 of the appendix); the divergence is
  $D_{\mathrm{KL}}(P^t_1\|P^t_i)=2\Delta^2\mathbb E_{P^t_1}T_i(t)$, where $T_i(t)$ counts the pulls before the current batch, (10).
- Adaptive grids (§3.2, B.4–B.5): hypotheses built after the policy; the event $A_j$ "can be determined by the
  observations up to time $T_{j-1}$" so that the observations at time $T_j$ "are the same as those seen at
  time $T_{j-1}$" on $A_j$ (step (c) of (17)); a common reference measure $P_M$ for all the worlds, with the
  data-processing inequality $|P_M(A_j)-P_{j,k}(A_j)|\le\mathrm{TV}(P^{T_{j-1}}_M,P^{T_{j-1}}_{j,k})$ (B.5).

## Where Incognita uses it

`papers/P000-hy-unknown-imposed-grid/`: introduction and related work (the learner chooses the grid;
lower bounds "minimax bounds in terms of the number of batches", Section 3), the BaSE baseline of the
experiments (Algorithm 1 with the imposed grid; "Their Theorem 4 asks $\gamma_{\mathrm B}\ge12$", confirmed; $\gamma=1$
in their experiments, Section 4, confirmed), and the techniques table (Section 3.1; "a reference measure
for the observations before a batch", Section 3.2, Lemmas 4–5 and Appendices B.4–B.5).
