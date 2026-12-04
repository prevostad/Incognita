# HKZ24: UCB algorithms for multi-armed bandits, precise regret and adaptive inference

| | |
|---|---|
| Work | Q. Han, K. Khamaru, C.-H. Zhang, *UCB algorithms for multi-armed bandits: Precise regret and adaptive inference*, arXiv preprint, 2024 |
| Identifiers | arXiv 2412.06126 |
| Read | arXiv:2412.06126v1 (9 Dec 2024, the only version): text layer of pp. 1–2 (abstract, contents, §1.1 with (1.1)–(1.2)); page images of pp. 7–11 (§2.1 end with (2.2), §2.2 with (2.3)–(2.6), Algorithm 1, §3.1–§3.3: (3.1)–(3.9), Definition 3.1, Remark 1, Assumption A, Theorem 3.2, Proposition 3.3, Remark 2, Corollaries 3.4–3.5, §3.4 to Theorem 3.6). Not read in this session: pp. 3–6, §4–§8, Appendix A (proofs) |
| By, date | Claude Opus 5.5 (bibliographer), 2026-12-04 |

Algorithm 1, Definition 3.1, (3.7), Theorem 3.2 and Corollaries 3.4–3.5 are copied verbatim from the
page images.

## Results

### Setting (§1.1, p. 2; §3.1, p. 8)

Rewards "$R_t\equiv\mu_{A_t}+\sigma\cdot\xi_t$, (1.1)" with $\{\xi_t\}_{t\in[T]}$ i.i.d. $\mathcal N(0,1)$; $\Delta_a=\mu_*-\mu_a$; regret
"$\mathtt{Reg}(\mathscr A)\equiv\mathbb E\sum_{t\in[T]}(\mu_*-R_t)=\mathbb E\sum_{t\in[T]}\Delta_{A_t}=\sum_{a:\Delta_a>0}\Delta_a\mathbb En_{a;T}$. (1.2)"
**Algorithm 1** ("UCB1 algorithm with exploration rate $\gamma_T>0$"): "Pull once each of the $K$ arms in the first $K$ iterations.
for $t=K+1$ to $T$ do Choose the arm $A_t$ by $A_t\in\arg\max_{a\in[K]}\Big\{\hat\mu_{a;t-1}+\frac{\sigma\cdot\gamma_T}{\sqrt{n_{a;t-1}}}\Big\}$." The noise level $\sigma$ is known;
the level $\gamma_T$ depends on $T$ only. $R(\Theta)\equiv\mathtt{Reg}(\mathtt{UCB1})$, $\Theta\equiv(T,K,\Delta,\sigma,\gamma_T)$ (3.3).

### Definition 3.1 (p. 8–9), verbatim

"(1) Let $n_*(\Theta)$ be determined via the equation $\sum_{a\in[K]}n_*(1+n_*^{1/2}\Delta_a/(\sigma\gamma_T))^{-2}=T$. (3.4)
(2) With $n_*(\Theta)$ defined in (3.4), let $n^*_{a;T}\equiv n_*(\Theta)(1+n_*^{1/2}(\Theta)\Delta_a/(\sigma\gamma_T))^{-2}$, $a\in[K]$. (3.5)
(3) The theoretical regret $\mathtt{Reg}^*_T(\Theta)$ for UCB1 is defined as $\mathtt{Reg}^*_T(\Theta)\equiv\sum_{a\in[K]}\Delta_an^*_{a;T}$. (3.6)"
Remark 1: $n_*(\Theta)\in[T/K,T]$ is unique (Lemma 6.1). And (3.7), verbatim:
"$\mathtt{err}(\Theta)\equiv\frac{\sqrt{\log\gamma_T}+\sqrt{\log\log T}}{\gamma_T}+\frac KT+\frac{\|\Delta/\sigma\|_\infty^2}{\gamma_T^2}$."

### Theorem 3.2 (p. 9), verbatim

"Suppose Assumption A holds. There exists a universal constant $C>0$ such that if $\mathtt{err}(\Theta)\le1/C$, then
$\Big|\frac{R(\Theta)}{\mathtt{Reg}^*_T(\Theta)}-1\Big|\le C\cdot(\mathtt{err}(\Theta)+\vartheta^*_T)$. Here $\vartheta^*_T\equiv\gamma_T^{-2}\cdot Te^{-\gamma_T^2/2}$."
Assumption A: "The scaled noises $\{\xi_t\}_{t\in[T]}$ are i.i.d. $\mathcal N(0,1)$." The error depends on the instance only through
$K/T$ and $\|\Delta/\sigma\|_\infty^2/\gamma_T^2$ (Remark 2(2): at $\gamma_T=\sqrt{2\log T}$, $\mathtt{err}(\Theta)\to0$ iff $K/T\to0$ and $\|\Delta/\sigma\|_\infty/\gamma_T\to0$); Remark 2(3):
$\gamma_T$ "cannot drop substantially below $\sqrt{2\log T}$" because of $\vartheta^*_T$.

### Corollaries 3.4–3.5 (pp. 10–11), verbatim

- **Corollary 3.4.** With $\mathscr C(L)\equiv\{\Delta\in\mathbb R^K:\mathrm{supp}(\Delta)\subsetneq[K],\{\Delta_a/\sigma\}_{a:\Delta_a>0}\subset[L\sqrt{K\log T/T},\eta_T\sqrt{\log T}]\}$ for a fixed
  $\eta_T>0$: "Suppose Assumption A holds. Consider the UCB1 allocation rule with $\gamma_T\equiv\sqrt{2\log T}$. Let
  $R^{\mathsf{LR}}(\Theta)\equiv2\log T\cdot\sum_{a:\Delta_a>0}(\sigma^2/\Delta_a)$. Then there exists some universal constant $C>0$ such that for $K/T\le1/C$, the
  following hold: (1) For any $L>C$, with $\varepsilon_{T,K}\equiv\sqrt{\log\log T/\log T}+K/T$,
  $\sup_{\Delta\in\mathscr C(L)}|R(\Theta)/R^{\mathsf{LR}}(\Theta)-1|\le C\cdot(1/L+\varepsilon_{T,K}+\eta_T)$. (2) For any $\varepsilon\in(0,1/2)$, $\inf_{\Delta\in\mathscr C(\varepsilon)}R(\Theta)/R^{\mathsf{LR}}(\Theta)\le C\cdot\varepsilon^2$."
- **Corollary 3.5.** "Suppose Assumption A holds. Consider the UCB1 allocation rule with with $\gamma_T=\sqrt{2\log T}$. Then there
  exists some universal constant $C>0$ such that for $K/T\le1/C$, with $\varepsilon_{T,K}\equiv\sqrt{\log\log T/\log T}+K/T$,
  $\sup_{\Delta\in\mathbb R^K_{\ge0}}(R(\Theta)/\sigma)\ge(1/\sqrt8-C\cdot\varepsilon_{T,K})_+\sqrt{TK\log T}$."
  The text after it: the maximal risk deviates from the minimax regret by a factor $\sqrt{\log T}$; the only related result
  known to the authors is [KZ21, Theorem 4] (two arms); "our lower bound for general $K$ in the above corollary is new".

## Techniques

- Comparison of UCB1 with a noiseless continuous-time counterpart (§2.2, (2.3)–(2.6)): sample-size curves solving a
  fixed-point equation, giving the deterministic $n^*_{a;T}$ of (3.5); the index (2.2) is presented as a slight
  generalisation of Lai's [Lai87] KL-inverted UCB.
- Gaussian boundary-crossing estimate (Appendix A, Lemma A.1; not read), used per Remark 2(5).

## Where Incognita uses it

`papers/P009-regret-beyond-log/`, related work: [HKZ24, Theorem 3.2] (the regret of the constant-level index is a
deterministic fixed-point value up to a factor $1+o(1)$; P009 says "uniform over the instances": the factor is
$1+O(\mathtt{err}(\Theta)+\vartheta^*_T)$, uniform over the instances with $\|\Delta/\sigma\|_\infty=o(\gamma_T)$ and $K/T\to0$, as (3.7) shows) and
[HKZ24, Corollary 3.5] (at $\gamma_T=\sqrt{2\log T}$ the worst-case regret exceeds the minimax rate by a factor $\sqrt{\log T}$), which
agrees with the source.
