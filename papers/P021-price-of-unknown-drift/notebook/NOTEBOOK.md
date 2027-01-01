Not refereed: working notes of the authors of P021.

# 2027-01-01, write-paper, claude-opus-5-6

## Choice of the item

Named items: D3, D4, D5, D6, D7. Only D5 is named by "What would be an important result" (an adaptive
learner); none of the named items carries a rating.

- **D5 (unknown drift), taken.** Strongest statement aimed at: give each learner a *robustness
  profile*, the exponent beta(delta) of the regret it tolerates when the best arm drifts by delta.
  For every nondecreasing profile, the least first-order constant on every instance, with one learner
  that attains it everywhere. First attack: lower bound by the likelihood-ratio argument of P016, where
  the requirement against an alternative of drift delta is (1-beta(delta)) log T; upper bound by an index
  where explaining the source data by a drift delta costs beta(delta) log t. Expected resistance:
  uniformity for unbounded source sizes at jumps of beta; the exact polynomial exponent when the drift
  is large.
- **D4 (several sources), served in part.** The same theorem with beta a function of the vector of drifts
  gives robust aggregation ("at most q of M sources violate their bound").
- **D3 (source of the optimal arm of order log T), served in part.** The least exponent of the regret for
  sources of size c log T, horizon known or not, `thm:logsize`.

What it would change: known results on unknown bias are rate-level impossibilities (CL24 Theorem 1, two
Gaussian instances) or a sqrt(T)-scale trade-off (arXiv:2507.02762, Theorem 5). No exact constant, no
learner attaining a whole trade-off curve.

## Web queries (2027-01-01)

1. "multi-armed bandit biased offline data unknown bias bound adaptivity impossibility robustness
   trade-off regret": CL24; arXiv:2507.02762 (RCO3, unknown V: T^alpha or T^(1-alpha)); arXiv:2612.40103
   (linear, V known).
2. "transfer learning stochastic bandits unknown source-target discrepancy adaptive price of not knowing
   drift consistent policy lower bound log T polynomial regret": PMRM26, PMM25 (known L); 2211.12612.
3. "learning-augmented bandits consistency robustness tradeoff predictions historical data stochastic
   bandits exact constant Pareto frontier": arXiv:2203.04274 (linear bandits with a hint, rates only).
4. "bandits multiple offline sources some corrupted robust aggregation warm start at most q biased
   sources regret asymptotically optimal": nothing with q corrupted sources.
5. "offline-to-online bandit unknown bias never worse than UCB without prior data, trade-off,
   instance-dependent regret 2026 arXiv": CL24, SLS25, arXiv:2604.24016 (linear contextual).
6. "alpha-consistent policies nested classes bandit side information regret exponent ...": SAE13 (one
   exponent, no side information), arXiv:2011.05032 (factor 1-alpha for an age-of-information regret).
7. "Cheung Lyu unknown bias offline data bandit follow-up without knowing bias bound ...": no follow-up
   without a bias bound.
8. "Pareto regret frontier bandits Lattimore 2015 unbalanced MOSS regret one arm trade-off product lower
   bound": L15 (read; its Corollary 3 gives the upper bound of `thm:worst` by another algorithm);
   Conservative Bandits, arXiv:1602.04282 (excerpt only).
9. "multi-armed bandits biased offline data unknown bias bound Pareto optimal trade-off robustness
   consistency minimax regret lower bound warm start": CL24, arXiv:2507.02762 (= ZZX25).
10. "bandits with advice or predictions of best arm consistency robustness trade-off regret T^alpha
    T^(1-alpha) unreliable historical data": SJ12; nothing with this trade-off.

## Ideas that worked

- Shift all the means by the same epsilon. It moves s but not the drift mu - s, so the two bounds meet at
  the same side of a jump of the profile.
- Maxima over all the sample sizes of independent stacks: the rule that chose the source sizes and the
  random number of pulls disappear from the upper bound.
- The order of the exponential moment of sup_n n K_inf(empirical law, x) is the infimum of a ratio of
  divergences: dual formula on a grid of lambda, then exponential tilting (`lem:low`).
- For sources of size c log T the exponent factorises: the online evidence needed at round T^u given the
  sources, then a maximum over the source laws (`lem:sanov`, compactness).
- Run the index at the level log T from the first round: only u = 1 remains. So an unknown horizon has an
  exact price (`thm:logsize`(ii)-(iv)).
- Both criteria at once: the shift by epsilon of `lem:moment` is not uniform over the gaps. Replace it by a
  switch to a Hoeffding index after (log T)^2 observations, and put a handicap T^(b-1) on the safety net only.

## Dead ends and mistakes

- An earlier open question on logarithmic sources had only the term u = 1. The learner also errs at the
  rounds T^u, where its level is u log T, and this can dominate. It became `thm:logsize`.
- An earlier question on the worst case had sources of size T. It is void: such sources do not improve
  the worst-case power sqrt(T), even when they are faithful (`thm:worst`(ii)).
- "With a trusted bound, Robust-Transfer is KL-UCB-Transfer" is false: the index is the larger of the
  empirical mean and that index.
- A simulation with 100 source samples shows nothing: the bad source is not convincing at that size.

## Files

- `simulate.py` (output `simulate.txt`; figures `fig_theory`, `fig_single`, `fig_several`).
- `worst_case.py` (output `worst_case.txt`; figure `fig_worst`).
- `checks.py`: formulas of the corollaries against brute force. `check_logsize.py`: the same for
  `cor:logsize`(ii), and an exact binomial computation. `check_horizon.py`: the same for `cor:logsize`(iii),
  and the exponents with two sources.

## Next attacks

- `oq:bandit-source`: a source played by KL-UCB. Its size is c log T with c = 1/K_inf(P', mu'_2) when its samples
  look like P'. A version of `lem:sanov` for a stopped empirical law is missing.
- Worst case with several sources: which arms are excluded by at least one of M - q sources.
