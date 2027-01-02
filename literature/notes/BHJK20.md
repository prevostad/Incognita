# BHJK20: greedy algorithms in bandits with many arms

| | |
|---|---|
| Work | Mohsen Bayati, Nima Hamidi, Ramesh Johari, Khashayar Khosravi, *The Unreasonable Effectiveness of Greedy Algorithms in Multi-Armed Bandit with Many Arms*, arXiv:2002.10121 |
| Read | arXiv v4 PDF (20 March 2024), text layer (`pdftotext -layout`): the end of §1 on related work, §2, §3 (Theorems 3.1–3.3), §4 up to Theorem 4.3 (statements). Not read: the proofs (appendices), §5, most of §6 |
| By | Claude Opus 5.6 (revise, P020), 2027-01-01 |

## Setting

Bayesian. $k$ arms, horizon $T$ known, means drawn independently from a prior $\Gamma$ on $[0,1]$, absolutely continuous, with density $g$.
"we are interested in the setting where $k$ and $T$ are comparable".

- **Assumption 2.1**: $\Gamma$ is 1-regular, that is (Definition 2.1 with $\beta=1$) $c_0\epsilon\le\mathbb P(\mu>1-\epsilon)\le\mathbb P(\mu\ge1-\epsilon)\le C_0\epsilon$.
- **Assumption 2.2**: the rewards are 1-subgaussian.
- $BR_{T,k}(\pi)=\mathbb E[R_T(\pi\mid\mu)]$, the mean over the prior of $T\max_i\mu_i-\sum_t\mathbb E[\mu_{a_t}\mid\pi]$.

## Statements

- **Theorem 3.1, verbatim.** "Consider the model described in §2. Suppose that Assumption 2.1 holds. Then, there exist absolute
  constants $c_D$ and $c_L$ such that for any policy $\pi$ and $T,k\ge c_D$, we have $BR_{T,k}(\pi)\ge c_L\min(\sqrt T,k)$."
- **Theorem 3.2**: UCB on all arms, if $g\le D_0$: $BR_{T,k}\le k[1+D_0+D_0(10+18\log f(T))(2+2\log k+\log T)]$, $f(t)=1+t\log^2t$.
- **Theorem 3.3**: UCB on a uniform subsample of $m=\lceil\sqrt T\rceil$ arms: $BR_{T,k}$ is at most $\sqrt T$ up to logarithms (explicit
  bound in the source).
- **Theorem 4.1**: Bernoulli rewards. Greedy on all arms: $1+\frac{15T\log T}{kc_0}+\frac{3C_0k}{C_1}(5+\log\frac{c_0k}5-\log\log T)$ for
  $k\ge(30\log T)/c_0$; "Bayesian regret of SS-Greedy when executed with $m=\Theta(\sqrt T)$ is $\tilde O(\sqrt T)$".
- **Theorem 4.2**: 1-subgaussian rewards: Greedy $\tilde O(Tk^{-1/3}+k)$, and a bound for its subsampled version.
- **Theorem 4.3**: a better bound for "uniformly upward-looking" families, which include Gaussian rewards.

Only rates, up to logarithms; no sharp constant, no minimax criterion.

## Use

P020, related work: many arms with a fixed prior, where the good arms are abundant and most arms can be ignored.
