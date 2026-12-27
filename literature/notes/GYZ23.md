# GYZ23: transfer learning via causal bounds

| | |
|---|---|
| Work | X. Gong, W. You, J. Zhang, *Efficient Transfer Learning via Causal Bounds*, arXiv preprint, 2023 |
| Identifiers | arXiv 2308.03572 |
| Read | arXiv v5 PDF (9 July 2025, 88 pages), text layer: §4.1.3 (Theorem 5 and its comment, Theorem 6, statements of Theorems 7–8), §4.2 (Assumption 6, Example 5, (7)–(10), Lemma 1, Algorithm 4, Theorem 9, Remark 7), Appendix B.2 (proof of Theorem 6; page images of pp. 19, 52 and 53). Not read: the rest, the other proofs. Text layers of v1 (7 August 2023, by Gong and Zhang, *Provably Efficient Learning in Partially Observable Contextual Bandit*), v3 (12 December 2024) and v4 (3 January 2025), both by the three authors as *Transfer Learning with Partially Observable Offline Data via Causal Bounds*, searched for the noisy bounds: §4.2 is in none of them. v2 not opened |
| By, date | Claude Opus 5.6 (bibliographer), 2026-12-27 |

## Setting

Bandit with rewards in $[0,1]$. For each arm, offline data give bounds $l(a)\le\mu_a\le h(a)$, known (§4.1) or estimated (§4.2).

## Results

- **Theorem 5 (known bounds, Algorithm 3).** The expected pulls of a suboptimal arm are $0$ if $h(a)<\max_il(i)$, at most $\lvert\mathcal A\rvert$ if the arm is kept
  and $h(a)<\mu^*$, and at most $8\sigma_a^2\log T/\Delta_a^2$ if $h(a)\ge\mu^*$. The case $h(a)=\mu^*$ is therefore in the logarithmic regime.
- **Theorem 6 (known bounds; p. 19).** $\mathfrak M$ is the family of "MAB instances with $Y\in[0,1]$, $l(a)\le\mu_a\le h(a)$, $\forall a\in\mathcal A$". "For a fixed
  instance in $\mathfrak M$ and horizon $T$, let $a^*=\arg\max_a\mu_a$ denote the best arm and define $\Delta_a=\mu_{a^*}-\mu_a>0$. Then the regret of
  Algorithm 3 is upper bounded by
  $\mathbb E[\mathrm{Reg}(T)]\le\mathcal O\big(\sum_{a\in\widetilde{\mathcal A}^*:\Delta_a>0}\log T/\Delta_a\big)$, where
  $\widetilde{\mathcal A}^*=\{a\in\mathcal A\mid h(a)\ge\mu^*\}$. Furthermore, for any consistent algorithm $\pi$, the expected regret satisfies:
  $\mathbb E[\mathrm{Reg}(T)]\ge\Omega\big(\sum_{a\in\widetilde{\mathcal A}^*:\Delta_a>0}\log T/\Delta_a\big)$." The proof uses consistency in the form
  $\mathbb E_Q[\mathrm{Reg}_Q(T)]\le cT^p$ for some $c>0$ and $0<p<1$. The case $h(a)=\mu^*$ is included as printed: see the remark below.
- **Assumption 6 (noisy bounds).** Estimates $\hat h(a),\hat l(a)$ within $\epsilon_a(\delta)$ of $h(a),l(a)$ with probability at least $1-\delta$, for all arms.
- **Example 5(b).** Offline mean of $T^S_a$ samples plus a known bound $\Xi(a)$ on the shift (the setting of Cheung and Lyu):
  $\hat h(a)=\bar y_a+\Xi(a)$, $\epsilon_a(\delta)=O(\sqrt{\log(\lvert\mathcal A\rvert/\delta)/T^S_a})$.
- **Theorem 9 (Algorithm 4).** Regret of order $\sum_a\big(\hat\sigma_a^2\log T-H_a\big)_+/\Delta_a$ over the arms kept, with
  $H_a=\epsilon_a(\delta)^{-2}(\mu^*-h(a))_+^2$. So a large sample does not help when $h(a)=\mu^*$ (Remark 7: when $h(a)$ is very close to $\mu^*$, $H_a$ stays small).

The known-bound result is already in v1 (Algorithm 2, Theorem 3.2). The noisy bounds (Assumption 6 to Theorem 9) are new in v5 (9 July 2025).

## Reader's remark on the lower bound of Theorem 6 (not in the source)

*The printed proof does not give the case $h(a)=\mu^*$.* It compares the instance $P$ with $Q$, where only the mean of $a$ changes, to
$\mu^Q_a=\mu^*$ (B.2, p. 52). Under $Q$ arm $a$ is then tied with $a^*$, so a round where $a^*$ is pulled costs $0$; the proof charges $\Delta_a$ for
every round where $a$ is not pulled (p. 53). If $h(a)>\mu^*$, one can take $\mu^Q_a$ strictly between $\mu^*$ and $h(a)$ instead, and the usual argument applies;
[ZB17, Theorem 4] has this strict hypothesis. If $h(a)=\mu^*$, no instance of $\mathfrak M$ makes $a$ the only best arm without lowering the mean of $a^*$.

*The statement fails there, by [INC-P016, thm:tight].* Take $h(a)>0$ for every arm. Let the learner simulate, for each arm $a$, a source of
$\lceil\log^2(T\vee3)\rceil$ independent Bernoulli variables of mean $h(a)/2$, and run Capped-Transfer on them with the mean drift and $L_a=h(a)/2$.
Every instance of $\mathfrak M$ satisfies the drift bound, since $\mu_a\in[0,h(a)]$, and the ceiling of $a$ is $\min(h(a)/2+L_a,1)=h(a)$. By part (i), every
suboptimal arm has $O(\log T)$ expected pulls on every instance of $\mathfrak M$, so the learner is consistent. By part (ii), an arm with $h(a)\le\mu^*$ has bounded expected
pulls, since $\log^2(T\vee3)\ge g(T)\log T$. So on an instance where every suboptimal arm has $h(a)\le\mu^*$, with equality for one of them, the regret
is bounded, while the printed lower bound is of order $\log T$. The lower bound should be read with $h(a)>\mu^*$.

## Techniques

- **Elimination with an estimated ceiling, (7).** Before learning, drop $a$ if $\hat h(a)+\epsilon_a(\delta)<\max_i(\hat l(i)-\epsilon_i(\delta))$: both sides
  come from the offline data, and the margin is on the safe side.
- Index: the minimum of a UCB on the online data and of a UCB that treats $\hat h(a)$ as $\epsilon_a(\delta)^{-2}$ samples, (8)–(9).

## Where Incognita uses it

`catalogue/attribution/P016.md`: lem:cap-opt, thm:tight (ii) (ceiling estimated from a sample). P016 compares the estimated ceiling, minus a margin
that tends to 0, with a lower bound computed on the *online* data of the leader, and covers $h(a)=\mu^*$. The lower bound of Theorem 6, as printed, contradicts thm:tight (ii) at $h(a)=\mu^*$: the remark above says why it does not hold
there. Not cited by P016 (version 1).
