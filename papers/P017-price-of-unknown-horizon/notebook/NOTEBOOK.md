Not refereed: working notes of the authors of P017-price-of-unknown-horizon.

## 2026-12-27, write-paper, claude-opus-5-6: choice of the item

High-rated named items: C1, C3, C8, C12, C13, C14. The four whose full answer would change the
literature most:

- **C1** (anytime policy with the exact minimax constant): the anytime literature has orders only; a
  separation of constants would be a qualitative fact about unknown horizons.
- **C14** (exact minimax constant together with the problem-dependent optimality): joins two literatures.
- **C3** (limit of V_K/sqrt K): the constant of the minimax regret for many arms.
- **C12** (second-order coefficient on all laws on [0,1]): the last unknown order on the main model.

Strongest statement, first attack, tools, resistance:

- C1. "No anytime policy attains the constant, for every K >= 2; the best anytime constant is the value
  W_K of a game, attained." Attack: W_K = min over limit policies on [0,infinity) of
  sup_{t,h} r_t(Q,h)/sqrt t; if W_K = V_K then Q is Bayes at every horizon, hence myopic, hence it can
  be stuck on a bad arm. Tools: P001 (compactness, minimax theorem). Resists for K >= 3, where a least
  favourable prior may have an unbounded support.
- C14. "Same policy: sigma V_K sqrt T in the worst case and the Lai-Robbins constant." Attack: run a
  problem-dependent optimal policy for delta T rounds, then switch if no arm is eliminated. Looks
  provable for fixed K; more a construction than a discovery.
- C3. Attack: many-armed limit search model. Resists: least favourable prior unknown.
- C12. Attack: second order of the KL-inf boundary crossing. Resists: infinite-dimensional nuisance.

**Choice: C1.** Target theorem: (i) every anytime policy has limsup_T sup_nu R_T/sqrt T >= sigma W_K;
(ii) for Gaussian rewards an anytime policy has R_n <= sigma W_K sqrt n + sum of the gaps, for all n;
(iii) W_2 > V_2, and W_K > V_K([-M,M]^K) for all K, M. In the literature: the first exact-constant
statement about unknown horizons in bandits would be the analogue of the two-expert result of Harvey,
Liaw, Perkins and Randhawa.

## Attempts and dead ends (K >= 3, W_K > V_K without a condition)

1. *Stuck argument with an unbounded prior.* If Q is minimax at every horizon it pulls, at almost
   every t, a maximiser of the posterior mean under the prior rescaled to horizon t. With a compactly
   supported prior the empirical leader wins as soon as its lead exceeds 2B/sqrt t, so an arm can be
   abandoned for ever with positive probability. With a heavy tail P(spread > M) = T(M) the near shapes
   have likelihood exp(-evidence/2), about t^{-(K-1)/2} at best, and the far shapes have T(sqrt t): the
   far shapes can bring an abandoned arm back.
2. *Tail bound.* Force an exploration of length log M/M^2 when the data are ambiguous, then switch to a
   policy with risk <= V_K - c far away: T(M) <= C log M/M^2, and with more care about M^{-3}. Not enough:
   a power larger than any p would be needed.
3. *Variance at ties.* Near a tie between arms 1 and j, a policy that is Bayes at horizon t + eps must
   have equal volatilities of the posterior difference for the two arms, that is Var(h_1) = Var(h_j)
   under the posterior at every tie it visits (otherwise it gains c eps^{3/2} by pulling the more
   informative arm). This fails on the tie manifold far from the start, and everything is analytic; what
   is missing is that the visited ties fill an open part of the manifold (for K = 2 they do).

## 2026-12-27, second attack on K >= 3 (after the first complete version of the paper)

Nothing below is proved in detail; none of it is claimed in the paper.

4. *Reduction by induction.* If V_K = V_{K-1} and W_{K-1} > V_{K-1}, then W_K >= W_{K-1} > V_K. So one may
   assume V_K > V_{K-1}: then far instances (top cluster of J < K arms) are strictly easier, near-least
   favourable priors are tight, and a least favourable prior rho exists.
5. *Tail of rho.* Explore each arm for delta = C log M/M^2, then run a minimax policy that first reads the
   stored samples. The extra cost on a near instance g is at most sp(g) delta P_g(tau_k(1) <= delta), and
   P_g(tau_k(1) <= delta) <= C delta^{1/4} by a change of instance and Cauchy-Schwarz. This suggests
   T(M) = rho(spread > M) <= C M^{-p} for some p > 2 (5/2 up to logarithms).
6. *Three arms: plausible route.* Write y_i = X_i - tau_i Xbar. In the swap identity of lem:leader, Lambda_{g'} <=
   exp(F_k) on the region where the swap has the wrong sign, with
   F_k = sum_{i != 1,k} E_i - 2 y_k^2/sum_{i != 1,k} a_i and E_i = y_i^2/(2 a_i). For K = 3, F_2 < 0 iff
   |y_2| > |y_3|/2, and symmetrically: the losing arm with the larger |y| is never the posterior leader, and
   the other one is pulled only until its |y| is half of it. With p > 2 the far part is then smaller than the
   near part when the lead is large, so both losing arms are pulled for a bounded time and the policy is
   stuck. To write: the tail bound, "only maximisers of the posterior mean are pulled" for each arm
   separately, and the control of the path. About four pages.
7. *K >= 5: why this stops.* There is no state where all F_k are negative (the symmetric state is the best
   one, and there F_k > 0). A prior with a polynomial tail could then make Q explore every arm for a fixed
   fraction of the time while the evidence is moderate, which no longer contradicts the risk bound. A bound
   on the tail faster than every power would suffice, but for many arms a minimax policy may leave an arm
   almost unpulled with a probability that is not small, and then the tail may really be polynomial.

## Simulations

- `sim.py tune` (1500 rounds): best parameters near b = 0.5, c = 0.4; c = 0 (follow the leader) diverges.
- `results.json`: all policies, 4000 runs per gap. `results_lag.json`: 16000 more runs for the threshold rule.
  The first 4000 runs of the threshold rule gave 0.755 at n = 10^4, the 16000 others 0.708. The figure pools
  the 20000 runs (0.717). The regret has rare large values, so the standard errors are optimistic.

## Web queries

See DOSSIER.md, section Searches.
