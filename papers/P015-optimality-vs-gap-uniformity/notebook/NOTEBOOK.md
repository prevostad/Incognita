Not refereed: working notes of the authors of P015.

# 2026-12-24, write-paper, claude-opus-5-6

## Choice of the item (named: D1, D4, D5, D7)

No named item carries a rating `high`, and "What would be an important result" names no id. So the rule
"the one whose answer would be strongest" applies. Strongest statement and first attack for each:

- **D1** (practical optimality for x>1, or a price). Aim: decide whether the constant x^2/K_a is compatible
  with a finite-time bound whose remainder is polynomial in 1/gap (what C1 asks, and what "reasonable
  second-order terms" means). Attack: change of measure on two consecutive batches; see below. TAKEN.
- **D4** (existence frontier). An earlier session (owner-answers, 2026-12-14) found it answered by P000
  lem:onebatch plus forced exploration: a consistent learner exists iff log L_{l+1} = o(L_l); counts
  O(L_l) iff limsup x_l < infinity. No strong statement is left without a reframing by the owner.
- **D5** (beyond [0,1]). Aim: x^2/K_inf for exponential families and moment classes. Attack: P000's boundary
  tilt inside the family; upper bound by HY with another deviation inequality. Expected resistance: x=1 (water
  level). Reachable, but an extension of a known law, not a new phenomenon.
- **D7** (batched BAI). With an imposed grid, delta->0: the count is T* log(1/delta) rounded up to the next
  end (strong change of measure), tracking is exact to first order. Little left at first order.

## The theorem aimed at

Class U_beta (gap-uniform consistency of degree beta): for every eps there is C such that for ALL instances and
ALL batch ends, E N_c(t_l) <= C t_l^eps gap_c^{-2 beta}. Grid with ratio limit x>1, L_l = log t_l.

1. (lower, one-parameter exponential families, the learner may know the grid) for every l
   Phi_beta(E N_a(t_l), E N_a(t_{l+1}) - E N_a(t_l)) >= (1-o(1)) L_{l+3}; Gaussian rewards:
   the weighted harmonic mean of N(t_l), N(t_{l+1}) with weights 1/(1+beta), beta/(1+beta) is >= L_{l+3}/KL.
   Hence limsup K_a E N_a(t_l)/L_l >= x^2 (x+beta)/(1+beta) > x^2.
2. (upper, Gaussian) for beta > x a learner of M_0 attains exactly x^2 (x+beta)/(1+beta).
3. No learner is gap-uniform when beta < x.

Consequences: x^2-optimality excludes any remainder polynomial in 1/gap (C1 is false for x>1); the astronomical
remainder of HY is not an artefact. In the literature: sequentially, both hold at once (KL-UCB++, etc.).

## Derivations (ideas)

Lower bound. Fix l. Truths for arm a: nu_a (to know the counts n' at t_l and n at t_{l+1}, both decided
before the rewards of batch l+1), xi (mean between, under which the learner must not pull a more than t^eps in
batch l+2), and mu* +- s (barely optimal / suboptimal: consistency with gap s forces batch l+2 to pull a at least
s^{-2} times, or the bulk of batch l+3 goes wrong). Path: a looks like nu_a up to t_l, like R in batch l+1.
E N under xi small => pulls M in batch l+2 satisfy log M <= cost of the path under xi. Gap-uniformity at
s^{-2} = M: L_{l+3} <= cost of the path under mu* + beta log M. Minimise over R and xi. Gaussian: harmonic mean.

Upper bound. Evidence = sum over batches of m_j (level - batch mean)_+^2/2 (a chi-square under the null; the change
of measure to the null costs nothing on the event "the arm finally looks at least as good"). Net:
exp((L-evidence)/beta) pulls: gives uniformity by itself. Plan: n solves the harmonic-mean equation: gives the cost.

## Web queries (2026-12-24)

1. "batched bandits impossibility simultaneously asymptotically optimal regret and finite-time instance-dependent
   bound polynomial in inverse gap static grid": JTXHXG21 (Thm 4), Robust Batched Bandits (2510.03798), RJX24; none
   states a trade-off.
2. "trade-off asymptotic optimality and minimax optimality batched multi-armed bandit doubly exponential grid
   Lai-Robbins constant lower bound": KL-UCB++ (MG17), Double ETC (2002.09174), JTXHXG21; no trade-off.
3. "multistage hypothesis tests three-stage Lorden geometric stage sizes uniformly small gap ...": L83, Bartroff
   2007, Xing-Fellouris 2206.09433; nothing uniform in the gap.
4. "asymptotically optimal bandit algorithm lower-order term must be superpolynomial in 1/gap ...": nothing.
5. "optimal batched linear bandits asymptotically optimal and minimax optimal simultaneously ...": RJX24, known
   horizon and grid chosen by the learner: both hold there, no contradiction with an anytime imposed grid.

## Dead ends and choices (upper bound)

- Evidence. A pairwise likelihood-ratio evidence, or evidence only against a "confirmed" leader, fails: the
  change of measure to "a is optimal" must be paid by ONE variable whose exponential moment is t^{o(1)}. The sum over
  arms and batches of the squared deviations of batch means (chi-square with K l degrees of freedom, l ~ loglog t) works.
- Cap of a plan. e^{sqrt(log s)} instead of (log s)^2: a leader starved in an early batch then breaks the accuracy. The cap
  N_a (log s)^2 is harmless on typical paths and gives the product Pi_l = exp(C (loglog t)^2) in the finite-time bound.
- Tilting one batch only in the lower bound gives the weaker constant x^2/(1-(1-1/x)/(1+beta)). Tilting with a third mean
  xi (under which the learner must stop pulling a) gives the constant that the learner attains.

## Second pair (degree 1/2)

- With beta large, the first pair alone has worst-case regret exponent governed by R/beta, and by the leader's error at gap
  t^{-1/2}; beta-uniformity alone gives only 1-1/(2 beta).
- A second net (degree 1/2, level 1/2 - omega/8) alone breaks beta-uniformity: it is not switched off by enough evidence.
  It needs its own plan (degree 1/2, level 1/2), which on a typical path asks for (2/gap^2)(x/4) log t_{l+1} pulls, less than
  the x^2 log t_l already made. So the first-order constant is unchanged.
- check_pairs.py: in the runs of the experiments the second pair sets the target in 0% of the batches for beta = 1.6 and 2.8,
  in 8-19% for beta = 10.

## Varying parameters (superpolynomial remainders)

- Between two consecutive ends, all the inequalities remain true if beta increases and omega decreases. So the parameters
  can change at ranks chosen late enough, with thresholds that depend on two consecutive pairs only.
- For the limit at a fixed instance, thresholds must be uniform over the instances with gaps >= 1/k in phase k; hence the
  parameter g in the lemmas on calm paths, and the bound (iii) of the calm-path lemma with a constant (16 x^3/gap^2) that does
  not depend on the pair.
- In M_0 this fails as such: an open net costs t^{|x_{l+1}-x_l|}, so omega must dominate an unknown modulus of convergence.
- The scheduled learner is not simulated: its ranks are existential.

## Experiments

- experiments.py (seeds fixed, ~25 s), then figures.py. NAP and Thompson sampling are simulated by batch statistics;
  UCB round by round (hence 1000 runs only).
- Very long grid (10^157): the empirical mean of the count is dominated by a handful of runs where the wrong arm led once;
  the figure shows the median and the central 90% range. The limit of the mean is a statement on rare events which this
  number of runs cannot check.
- check_constants.py: closed forms of the constants against numerical optimisation; Bernoulli values quoted in the paper.

## A route, not proved: removing 1 + omega in M_0 for a fixed beta

- omega is not needed for uniformity: with omega = 0 the losses are t^{o(1)}, which beta-uniformity allows. It is needed for the
  limit of the mean, where rare events must cost o(log t), and there it must beat the unknown |x_{l+1} - x_l|.
- For a fixed beta the steady count is (x+beta)/(1+beta) > 1 times the x^2 level, so there is room for a margin that is
  constant. Three changes look sufficient: (1) a small extra net, of size (log s)^2 only, opened when the evidence is below
  (1+c) x_l log s; it makes a wrong leader cost t^{-c x} at a fixed instance, without changing the uniform bound; (2) a "safe"
  plan (1+c) x_l^2 log s / (gap^2/2), with 1+c < (x+beta)/(1+beta), so that the nets close after two calm ends; (3) the net of
  degree beta with the level (1 - (log t_l)^{-1/2}) x_{l-1}^2 log t_l, computed from the past grid only.
- This does not work as such for beta -> infinity (the room (x-1)/(1+beta) vanishes): it says nothing on Open question 2.
- Not checked in detail, hence not in the paper.

## Check of the proofs

- Appendices B and C were reread line by line by the author, then by a second agent which was given only the paper and
  asked to break the proofs. No error found in the proofs. It found sentences in the abstract, the introduction and Section 6.4 that
  claimed more than the theorems (a bound "polynomial in 1/gap" without "subpolynomial in the round"; "exact
  boundary"): corrected.
