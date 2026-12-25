Not refereed: working notes of the authors of P016-value-of-source-data.

# 2026-12-25, write-paper, claude-opus-5-6

## Choice of the item

Class drawn: C. Named items: C7 (high), C2, C3, C5, C6, C8, C9 (medium). The only named item rated
`high`, or named by its id in "What would be an important result", is **C7** (that section names D1,
D5, D8, which were not drawn; C7 contains D1).

**C7, strongest statement aimed at.** For d in {TV, KS, W1, mean}, every learner consistent for the
source strategy at hand (it may even know the strategy), every size rule (no moment condition), with
X_T = N'_a(T)/log T:

    P( N_a(T)/log T < D_a(X_T) - eps ) -> 0,

hence liminf ( E N_a/log T - E D_a(X_T) ) >= 0. First attack: the original Lai-Robbins argument
(likelihood ratio on an event), applied to the pair (source data, online game), instead of the
divergence decomposition, which averages the source term. Source LLN: on {N'_a <= M log T} the
source log-likelihood ratio is N'_a KL(nu'_a,Q') + o(log T) for all sizes at once, whatever the
size rule. Step expected to resist: X_T unbounded, when the value of the constant at infinity is
only approached by alternatives on the boundary (mu'_a = mu* - L_a for the mean drift: D2).

**What it changes.** arXiv:2610.21582 states both questions as open (section 4.2 "Tightness", section
10): does the gap persist for source policies whose sizes do not concentrate, and what happens
exactly at the boundary mu'_a = mu_1 - L_a; it conjectures that a different technique is needed.
Library open questions touched by the same argument: P013 oq:random-lower (C7), P008 oq:fluctuations
(D1), P008 oq:boundary (D2), P010 oq:constants.

## Plan of the results

1. Sample-path lower bound (thm:main): (A) size rules, learner consistent for that strategy only;
   (B) arbitrary sizes, even peeking at unshown source values, learner consistent for deterministic
   sizes, subpolynomial sizes (union over the sizes instead of the stopping property).
2. L1 law for optimal learners; deterministic sizes are best (Jensen, D_a convex); budget.
3. Boundary (critical arms): for every learner there is a scale g -> infinity below which it pays the
   full constant; for every g there is a learner that pays O(log log T) above it, and is optimal
   everywhere else (index of P013 with L_k reduced by s_t -> 0 when N'_k >= g(t) log t). A UCB1
   version for the closed drift classes of P008.
4. Several sources, mean drift: lower bound matching Theorem 6 of arXiv:2610.21582.
5. Peeking sizes: with a learner that knows the strategy, the lower bound is false without the
   stopping property (the size encodes the source mean).

## Dead ends and remarks

- Boundary learner by restarting a base learner in epochs with frozen shift: loses a factor up to 2
  in the constant (sum of log of epoch lengths). By a wrapper that blocks the requests of a base
  learner for a discarded arm: the base stays stuck on the blocked arm and optimal arms may starve.
  By a shift that depends on N'_a only (static): needs a function s(n) adapted to every growth, and
  the cited misspecification theorem does not cover small sizes. The time-varying shift inside the
  index avoids all three.
- For the closed drift condition the grid index has no margin on the optimal arm (the optimal arm
  itself may sit at its boundary): the tightened index of item 3 is proved for strict drift only;
  the UCB1 version handles the closed classes because its cap is only lowered by s_t -> 0.

## Later the same day: what changed

- Item 3, closed classes: the UCB1 version of the tightened index was replaced by Cap-UCB. The ceiling of an arm is
  compared with the lower confidence bound of the leader, and the leader is never dropped. This covers an optimal arm at
  its own boundary, which the tightened index does not.
- prop:exchange needs no cut-off N'_a <= M log T: the event itself bounds the sizes whenever kappa'_j > 0.
- lem:sub: a shorter proof than lem:sub-sched of P013 (partition of the ratio, one event on the source).
- The peeking strategy (item 5) writes the source mean in the size: N'_k = n_T^2 + floor(n_T * mean), n_T ~ log log T.

## The final learner: Capped-Transfer

- One learner replaces Tightened-Transfer (s_t-reduced drift bound, strict drift only, O(log log T) pulls beyond the rate)
  and Cap-UCB (closed classes, bounded pulls, but not first-order optimal elsewhere). It *enlarges* the drift bound by
  sigma_t -> 0 (a best arm at its own boundary gets a margin) and drops an arm whose estimated ceiling, minus tau_t, is
  below the lower confidence bound of the leader.
- The number of pulls beyond the rate is O(1): a pull of a critical arm at a late round t forces every optimal arm to have
  few pulls, so some suboptimal arm has a number of pulls linear in t, and a round u >= t/(2K) was atypical.
- This needs a probability summable in t for "some round in [t/(2K), t] is atypical": hence M_t and sigma_t constant on
  dyadic blocks (one union over the numbers of pulls for a whole block) and 2 log log t in the exploration rate.
- The enlarged bound costs nothing at first order: mix q' with q to come back to L_a, cost log(1 + sigma/L_a) per source
  sample, on at most c_R log T of them.

## The price of a rate (prop:price)

- If E N_a = o(log T) on a critical instance with n source samples, n/log T -> infinity, move the source mean by
  (1+rho) c sd sqrt(log T/n) (density 1 + theta (y - mean)) and the target mean to mu* + c sd sqrt(log T/n). The source
  log-likelihood ratio is (c^2/2) log T + o(log T), so the learner pulls arm a at most o(log T) times with probability at
  least T^(-c^2/2 - eps) under the alternative, where a is the best arm: T^(1 - c^2/2 - eps) wrong pulls.
- Upper side: the thresholds of lem:cap-event and lem:opt depend on the schedule only, and lem:cap-opt (a), (b) needs only
  gaps >= 3 tau_t and >= 8 (sigma_t + 1/M_t). So Capped-Transfer pays u + O(log T/gap^2) at such gaps, for all instances at once.
- Not tried: a drop test calibrated on the variance of the source sample, which might attain 1 - c^2/2 (oq:rate).

## Simulations

`python3 simulate.py` (about eight minutes on four cores), seed 20261225, 200 runs per horizon; output `simulate.txt`; `--plot` redraws
the figures, `--only LEARNER` reruns one learner, `--check` compares the fast decision rule with the direct indices (no difference in about 219 000 decisions for
each of three learners). Remarks:

- rule "values": the reference curves are irregular in T because the mean of floor(2 log T) Bernoulli values reaches .3
  exactly for some sizes only;
- rule "uniform" at T = 1e5: Capped-Transfer drops arm 2 as soon as N'_2 >= (log T)^2, although D_2 > 0 up to 21.2 log T;
  the bound is asymptotic (g(T) -> infinity);
- boundary, sizes (log T)^2: E N_2/log T is 7.6 at 3e3, 7.3 at 1e4, 6.6 at 3e4 and 5.7 at 1e5; E N_2 is flat, about 68.

## Web queries

Listed with their dates in DOSSIER.md, section Searches.
