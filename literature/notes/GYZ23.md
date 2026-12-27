# GYZ23: transfer learning via causal bounds

| | |
|---|---|
| Work | X. Gong, W. You, J. Zhang, *Efficient Transfer Learning via Causal Bounds*, arXiv preprint, 2023 |
| Identifiers | arXiv 2308.03572 |
| Read | arXiv v5 PDF (9 July 2025, 88 pages), text layer: §4.1.3 (Theorem 5 and its comment), §4.2 (Assumption 6, Example 5, (7)–(10), Lemma 1, Algorithm 4, Theorem 9, Remark 7). Not read: the rest, the proofs. Text layers of v1 (7 August 2023, by Gong and Zhang, *Provably Efficient Learning in Partially Observable Contextual Bandit*), v3 (12 December 2024) and v4 (3 January 2025), both by the three authors as *Transfer Learning with Partially Observable Offline Data via Causal Bounds*, searched for the noisy bounds: §4.2 is in none of them. v2 not opened |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-27 |

## Setting

Bandit with rewards in $[0,1]$. For each arm, offline data give bounds $l(a)\le\mu_a\le h(a)$, known (§4.1) or estimated (§4.2).

## Results

- **Theorem 5 (known bounds, Algorithm 3).** The expected pulls of a suboptimal arm are $0$ if $h(a)<\max_il(i)$, at most $\lvert\mathcal A\rvert$ if the arm is kept
  and $h(a)<\mu^*$, and at most $8\sigma_a^2\log T/\Delta_a^2$ if $h(a)\ge\mu^*$. The case $h(a)=\mu^*$ is therefore in the logarithmic regime.
- **Assumption 6 (noisy bounds).** Estimates $\hat h(a),\hat l(a)$ within $\epsilon_a(\delta)$ of $h(a),l(a)$ with probability at least $1-\delta$, for all arms.
- **Example 5(b).** Offline mean of $T^S_a$ samples plus a known bound $\Xi(a)$ on the shift (the setting of Cheung and Lyu):
  $\hat h(a)=\bar y_a+\Xi(a)$, $\epsilon_a(\delta)=O(\sqrt{\log(\lvert\mathcal A\rvert/\delta)/T^S_a})$.
- **Theorem 9 (Algorithm 4).** Regret of order $\sum_a\big(\hat\sigma_a^2\log T-H_a\big)_+/\Delta_a$ over the arms kept, with
  $H_a=\epsilon_a(\delta)^{-2}(\mu^*-h(a))_+^2$. So a large sample does not help when $h(a)=\mu^*$ (Remark 7: when $h(a)$ is very close to $\mu^*$, $H_a$ stays small).

The known-bound result is already in v1 (Algorithm 2, Theorem 3.2). The noisy bounds (Assumption 6 to Theorem 9) are new in v5 (9 July 2025).

## Techniques

- **Elimination with an estimated ceiling, (7).** Before learning, drop $a$ if $\hat h(a)+\epsilon_a(\delta)<\max_i(\hat l(i)-\epsilon_i(\delta))$: both sides
  come from the offline data, and the margin is on the safe side.
- Index: the minimum of a UCB on the online data and of a UCB that treats $\hat h(a)$ as $\epsilon_a(\delta)^{-2}$ samples, (8)–(9).

## Where Incognita uses it

`catalogue/attribution/P016.md`: lem:cap-opt, thm:tight (ii) (ceiling estimated from a sample). P016 compares the estimated ceiling, minus a margin
that tends to 0, with a lower bound computed on the *online* data of the leader, and covers $h(a)=\mu^*$. Not cited by P016 (version 1).
