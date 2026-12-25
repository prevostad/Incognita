# SBSS20: Bandits with mean bounds

| | |
|---|---|
| Work | N. Sharma, S. Basu, K. Shanmugam, S. Shakkottai, *Bandits with Mean Bounds*, arXiv preprint, v1 of 19 Feb 2020, v5 of 28 Oct 2024 (arXiv comment: accepted to Transactions on Machine Learning Research) |
| Identifiers | arXiv 2002.08405 (v5 read) |
| Read | arXiv PDF of v5, text layer (`pdftotext -layout`): §1, Contribution 3; §5: Algorithm 2 (GLUE) with (7)–(8), §5.1, §5.2 (Theorem 6 and its proof sketch), §5.3 (Table 1, "Uncertain mean bounds", Corollary 6.1); Appendix C, Lemmas 20 and 21. Not read: the linear case (§4), the confounded logs (§6), the rest of the appendices. The TMLR version not compared |
| By, date | Claude Opus 5.6 (revise, P016), 2026-12-25 |

The displays are rebuilt from the text layer.

## Results

- **Setting (§5).** A stochastic bandit where known numbers $l_k\le\mu_k\le u_k$ bound the mean of each arm (rewards in $[0,1]$).
- **Algorithm 2 (GLUE), pruning phase.** "Define $l_{\max}=\max_{k\in K_0}l_k$ and eliminate all arms $i\in[K_0]$ with $u_i<l_{\max}$." The
  text adds: "Such a strategy is also followed by B-KL-UCB of [32]", where [32] is Zhang and Bareinboim (`ZB17`).
- **Index (8).** $U_k(t)=\min\big\{u_k,\ \hat\mu_k(t)+\sqrt{2\psi_k^2\log(f(t+1))/T_k(t)}\big\}$ with $f(t)=1+t\log^2(t)$; $\psi_k$ is a
  subgaussian factor computed from the bounds (7).
- **Theorem 6.** For $\delta>0$ let $\mathcal K_1(\delta)=\{k:\mu^*>u_k+\delta,\,k>1\}$ and $\mathcal K_2(\delta)=\{k:\mu^*\le u_k+\delta,\,k>1\}$. The regret is
  at most $\inf_{\delta>0}R_n(\delta)$, where an arm of $\mathcal K_1(\delta)$ contributes $5\psi_1^2\Delta_k/(\max\{\delta,\mu^*-u_k\})^2$ and an arm of
  $\mathcal K_2(\delta)$ a term of order $\log n$; and (9) $\limsup_nR_n/\log n\le\sum_{k\in\mathcal K_2(0)}2\psi_k^2/\Delta_k$. The boundary case
  $u_k=\mu^*$ is in $\mathcal K_2(0)$: the bound is logarithmic there.
- **Lemma 21 (Appendix C).** An arm $k\ne1$ with $\mu^*\ge u_k+\delta$ has $\mathbb E[T_k(n)]\le5\psi_1^2/(\max\{\delta,\mu^*-u_k\})^2$ for every $n\ge1$
  ("meta-pruned" arms).
- **Uncertain bounds (§5.3, Corollary 6.1).** If the bounds of arm $k$ hold with probability $1-p_k$, the regret grows by at most $n\sum_kp_k$; the text
  mentions bounds computed from a history of $O(\log T)$ observations of each arm.

## Techniques

- Dropping an arm whose known upper bound is below a known lower bound on another arm (credited to `ZB17`).
- An index capped by the known upper bound: a suboptimal arm whose cap is below $\mu^*$ by a margin is pulled only when the index of the best arm is too
  low, which has a summable probability (proof of Lemma 21).

## Where Incognita uses it

`papers/P016-value-of-source-data/` (Section `sec:boundary`, comparison with earlier bounds; appendix "Sources of the techniques"): the dropping rule of
Capped-Transfer, whose ceiling is estimated from source samples and compared with a lower confidence bound.
