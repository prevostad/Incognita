# Tsi88: decentralized detection by a large number of sensors

| | |
|---|---|
| Work | J. N. Tsitsiklis, *Decentralized detection by a large number of sensors*, Mathematics of Control, Signals, and Systems 1(2), 167–182, 1988 |
| Identifiers | DOI 10.1007/BF02551407 |
| Read | pp. 167–174 (§1–§3), page images of the author's scan (www.mit.edu/~jnt/Papers/J020-88-detection_large.pdf). Not read: pp. 175–182 |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-24 |

## Results

$M$ hypotheses $H_1,\dots,H_M$; $N$ sensors, each sends $\gamma_k(y_k)\in\{1,\dots,D\}$ with a decision rule
$\gamma_k\in\Gamma$ chosen before the observations; a fusion centre decides by the MAP rule; $J_N(\gamma^N)$ is its
probability of error, $R_N=\inf_{\gamma^N}\frac{\log J_N(\gamma^N)}N$, and $Q_N$ the same infimum over the choices with at most $M(M-1)/2$
different rules.

- **Theorem 1 (p. 169).** "Subject to Assumption 1 below, $\lim_{N\to\infty}(Q_N-R_N)=0$."
- **(1) (p. 169).** "$\mu_{ij}(\gamma,s)=\log\Big[\sum_{d=1}^D(p_i^\gamma(d))^{1-s}(p_j^\gamma(d))^s\Big]$", with "the convention $0^0=0$"
  (the sum is over the $d$ with both probabilities non-zero); credited to Shannon, Gallager and Berlekamp.
- **Lemma 1 (p. 170)**: for two hypotheses and independent, not identically distributed observations, with
  $\mu(s)=\sum_i\mu(i,s)$ minimised over $[0,1]$ at $s^*$: (a) some rule has sum of errors at most $2\exp\{\mu(s^*)\}$; (b) every rule has
  at least $\frac12\exp\{\mu(s^*)-[2\mu''(s^*)]^{1/2}\}$. Credited to the same source. (Summarised.)
- **The allocation problem (p. 171).** "$\Lambda(F)=\min_{x_\gamma}\max_{\{(i,j):i\ne j\}}\min_{s\in[0,1]}\sum_{\gamma\in F}x_\gamma\mu_{ij}(\gamma,s)$",
  subject to $x_\gamma\ge0$ (2a) and $\sum_{\gamma\in F}x_\gamma=1$ (2b); $\Lambda^*=\inf_F\Lambda(F)$ over finite $F\subseteq\Gamma$. The proof of
  Theorem 1 shows that $R_N\to\Lambda^*$, and §3 says that the optimal $x_\gamma$ are the proportions of sensors that should use
  each rule.
- **Lemma 2 (p. 172)**: subsets of at most $M(M-1)/2$ rules suffice in $\Lambda^*$ (a linear program once the $s_{ij}$ are fixed).

## Techniques

- Upper bound by the sum over pairs of hypotheses and the Chernoff bound of each pair, for a fixed allocation of the
  observations to the rules (p. 172–173, (4)–(5)).
- The optimal allocation as a max–min of pairwise Chernoff exponents, a different $s$ for each pair.

## Where Incognita uses it

The attribution audit of P012 (`catalogue/attribution/P012.md`): covering allocations (def:covering). Cited by P012 from version 2 on.
