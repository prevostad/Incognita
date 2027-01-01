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

## 2026-12-27, revise (research round 1), claude-opus-5-6: W_K > V_K for every K

Aim: the strong statement of C1. The stuck argument (items 1-7 above) needs the tail of the least favourable
prior; power counting shows that a tail M^{-p} and an exploration threshold (p-2) log M are consistent for every
p >= 3, so that route cannot work for K >= 5. New route, local, where the tail plays no role because all clocks are
positive at a fixed time (the likelihoods are then Gaussian in g):

1. *Reduction.* If V_K = V_{K-1} use induction (W_K >= W_{K-1} > V_{K-1}). If V_K > V_{K-1}, a policy that
   eliminates one arm early has risk <= V_K - c for large spreads, so near-least favourable priors keep mass at
   spreads of order one; their vague limit rho (a sub-probability) is not zero. Every statement below uses rho only.
2. *Ties.* Exact computation: at a state where arms i, k have equal posterior means and a_i > a_k,
   q_i < q_k with q_i = int (g_i - gbar)^2 Lambda_g rho. Proof: move along the tie curve from the symmetric state;
   the derivative of q_i - q_k is -2A(1/u + Var(w)) < 0. Checked by `check_ties.py` (4000 random priors, K <= 5).
3. *Blow-up at a tie.* On windows of length zeta after a tie, Q converges to a policy of a local game with payoff
   E sum_j int <Y, v_j> d sigma_j, Y = sum N_l v_l, optimal at every horizon r in (0,1].
4. *Minimal ties.* Take the smallest size of a tie at which an excursion of a strict leader ends. Near such a tie all
   excursions end at the same tie set J, so the blow-up lives on a "spider" {-L w + p e_j}. Its payoff is explicit
   (Walsh Brownian motion). Testing "pull arm l briefly, follow it while it leads, then restart" gives
   |q_l - <v_l, v_pi>| <= kappa, and the algebra forces w >= 0 and q_j = max q for the arms used.
5. So the arms used after such a tie have equal clocks. But at the end of an excursion of arm j the clock of j differs
   from all the others almost surely (a Brownian motion has no atoms). Contradiction.

Then, the other limits named by the judge:

6. *Constant identified for Gaussian rewards only.* Solved up to epsilon (`thm:attain`). Dead end first: a screening phase at
   every scale costs a constant fraction of the regret of each scale. What works: blocks of size delta times the past
   pulls of the same arm, Gaussian noise that fills the variance up to sigma_bar^2 + delta, and only a one-sided
   comparison of densities, 1 + O(B^{-1/8}), whose product over geometric blocks converges. Outliers (where the
   comparison fails) are caught by (log t)^{10} separate samples; the exponents must satisfy 1/8 > 1/10, so that the
   detection time exp((2B)^{1/10}) is negligible against the probability exp(-c B^{1/8}).
7. *No structure of the optimal policy.* `prop:selfsimilar`: a minimiser that is invariant by scaling (Markov-Kakutani).
   So W_K is the known-horizon game restricted to self-similar policies.
8. *Size of the price.* `window_game.py`, multiplicative weights on a discretised game for two arms. Versions that failed: a
   uniform time grid (much too coarse at the early horizons), bilinear interpolation (biased low, 0.61 for V_2), a free
   start (the cost before the first time step was forgotten). Final: geometric time steps, cubic interpolation.
   Ratios to the known horizon at equal step: 1.04 (window ratio 10), 1.06 (100 and 1000). Not certified.
9. *Dependence on K.* Nothing proved. The strict inequality is local near a tie and gives no size.

Two readings of the new proofs by agents that did not write them (same session, cold prompts). Corrected after them: the
hypothesis of `lem:spider` was "no w_j is 1", which `lem:optspider` did not prove (with negative weights, w_j = 1 does not imply
w = e_j: v = (1,0,1), (0,1,1), (2,1,1) gives w = (1, 1/2, -1/2)); it is now "w is not one of the e_j", which is all the proof
needs. The neighbourhood in `lem:window` now has a free radius, since `lem:blowup` needs it small.

## 2026-12-27, revise (referee round 1), claude-opus-5-6

No statement of a result and no step of a proof changed in substance. By defect:

- SC1.1: optimal ratio of the restarts credited to AdaHedge (EGKR11) and BK18, after `prop:value` and in `sec:attribution`.
- SC1.2: LS14 in the introduction, `sec:related`, `tab:comparison` and `sec:attribution` (`def:anytime`).
- SC1.3: Adu25, HP23, Adu26 in `sec:related` and `sec:attribution`; comparison with Adu26 before `lem:transfer`.
- SC1.4: DOSSIER, Closest known (Adu26, K126, HP23, LS14, P009), and the ten acceptance criteria.
- SC1.5, SC1.6: new rows of `sec:attribution`, now three tables; "source not known" for `lem:blowup` and `lem:optspider`.
- SC1.7: `sec:strict` proves that there is no price for h = (d,-d): the likelihood depends on X_1 - X_2, a Brownian motion under every
  policy, so the symmetric Bayes risk is bounded below by a quantity that does not depend on the policy, and the myopic policy
  attains it. The range of n is given in the introduction.
- SC1.8: "Idea." in the eight proofs. SC1.10: opening sentences. SC1.11: SA11 and AMS09 in `sec:related`, with P009.
- SC1.9: local game (N, sigma) -> (chi, omega); S, Phi, w, N renamed or removed in the proofs of `lem:flat`, `lem:escape`,
  `lem:informative`, `lem:window`; the spread is defined in the appendix (`def:spread`). Items 2 to 4 above use the old letters.
- SC1.12: displays in `lem:local`, `lem:transfer`, `lem:virtual`, `thm:attain`, `lem:flat`, `lem:escape`, `lem:window`, `lem:optspider`,
  `lem:blowup`.
- PF1.1, PF1.2: new nodes `lem:prior`, `def:spread`, `def:translation`, `def:rescaled`, `def:extended`, `ass:blocks`, `def:invariant`,
  `def:bayes`, `def:state`, `lem:gauss`, `def:leaders`, `def:vectors`, `lem:affine`, `def:windows`, `def:excursion`, `lem:excursions`.
- PF1.3: all `\uses` lists compared with the text by a script.
- `oq:principle` is restricted to linear subspaces of means, as the referee suggested, which makes it a precise question.

## 2026-12-27, revise (referee round 2), claude-opus-5-6

`thm:main` and its proof are unchanged in substance. All eight defects are fixed, none is disputed.

- SC2.1: fixed. BJK56, Fel62 and Rod78 (Bayesian setting, as described by CLZ22) and KK23 (minimax version) are credited after
  `prop:known-average` and in `sec:attribution`; DOSSIER, Closest known.
- SC2.2: fixed in `sec:related`, before `lem:transfer` and in `sec:attribution`: Adu26 states the extension to any fixed K.
- SC2.3: fixed. New node `prop:known-average`, proof in Subsection B.4; the introduction and `oq:principle` point to it.
- SC2.4: fixed. `sec:related` shortened; `thm:main` starts on page 5 (items (ii) and (iii) are on page 6).
- SC2.5: fixed. The payoff constant of `lem:spider` and `lem:optspider` is now Upsilon; D_u is I_u in `lem:flat`; the number of rounds D is
  Xi in the proof of `thm:attain`; the elimination time of `lem:escape` is theta. D is only the set of signs of `lem:local`.
- SC2.6: fixed. Long sentences split and bounds displayed in `lem:scaling`, `prop:value`, `lem:local`, `lem:transfer`, `thm:upper`, `lem:virtual`,
  `lem:run`, `lem:flat`, `lem:escape`, `lem:informative`, `lem:window`, `lem:follow`, `lem:spider`, `lem:optspider`, `lem:blowup`, `lem:ends`,
  `thm:strict`, `oq:principle`.
- PF2.1: fixed. `prop:value`(iii) states 0 < V_K and W_K < infinity; `thm:lower` and `lem:prior` cite it.
- PF2.2: fixed. `lem:gauss` and `lem:affine` are named in Step 3 of the proof of `thm:strict` and in its `\uses`.

Not raised by the referees: `tab:comparison` gave 0.286 for KK23, their constant for the regret with the maximum inside the expectation.
Our regret is their pseudoregret, whose constant is 0.265 (Corollary 3.10).

Check (`known_average.py`): sup_d 2d int_0^1 P(N > d sqrt s) ds = 0.5298 at d = 1.247, so 0.2649 at variance 1/4. The formula (3.24) of KK23 has
the same maximum, 0.52979, at 1.247. KK23 prints the maximiser as about 1.274, where the value is 0.52965: probably a permutation of digits
there; the constant is not affected.

## 2026-12-27, revise (erratum E1, version 2), claude-opus-5-6

- E1: fixed, as it proposes (first option: $c>0$ in the conclusion of `lem:local`). Nodes changed: `lem:local` (statement and proof),
  `lem:transfer` (hypothesis named, Step 4 of the proof). The counterexample of the entry was checked by hand and is right: Step 4 needs
  max_i(c h_i) = c max_i h_i, false for c < 0.
- Why not the other option (assume eps' < sigma_bar in `lem:local`): it would add a condition to the choice of eps' in the proof of
  `thm:lower`, whose statements are frozen; with c > 0 in the conclusion, that proof does not change.
- Found while checking case (b): version 1 divided by (int g_B^2)^{1/2} without saying that it is not 0. It follows from
  int (z - mu_0) g_B = int iota_B^2 > 0. Now written.
- For the Lean: the proof gives c >= sigma_0 = max(sigma_bar - eps'/2, sigma_bar/2) in case (a) only; in case (b), c > 0 and
  c >= sigma_bar - eps'. If nu_0 has an infinite variance (rich class, not regular), the limit of int iota_B^2 is infinite: use a lower
  bound for B large, not a convergence in the reals.

## 2026-12-28, revise (dependency check P001 v7 -> v8, P009 v2 -> v3), claude-opus-5-6

Not affected (`dependency-checks.md`). Only `depends_on` changes; `paper.tex` stays at version 2.

For the next version of `paper.tex` (not a reason to write one): P001 v8 now names earlier sources for three techniques that
`sec:attribution` credits to P001 as the earliest source found. According to P001 v8 (these sources were not opened here):

- limit policies: for two arms, the allocation processes of [Adu26, Definition 1, Lemma 1 and Theorem 1], and [MV94], [MSV90] for the time
  changes in continuous-time bandits;
- Gaussian noise that raises the variance (`def:virtual`): [Kat25, proof of Lemma D.3], to compare two Gaussian games;
- screening of the bad arms (`lem:escape`): [EMM06] and [PR13] for successive elimination, [Kat25, Section 5] for the simple regret.

## 2027-01-01, revise (source correction, version 3), claude-opus-5-6

Answers to the attribution audit (`catalogue/attribution/P017.md`). No node changed, no simulation was run.

| Correction of the audit | State | Where |
|---|---|---|
| 1. Restarts, ratio phi^2: CB97 | fixed | after `prop:value`; table of sources |
| 2. Walsh Brownian motion in bandits: MV94, EKK97, BZZ22 | fixed | after `def:spider`; `sec:overview`; table of sources |
| 3. Less explored arm: GW92 through Yu11 | fixed, "see also" | table of sources |
| 4. Value 0.530 (0.265): Bat83 through KK23, FvZ70 | fixed, Bat83 as "see also" | after `prop:known-average`; `tab:comparison` |
| 5. `DOSSIER.md` | fixed | Closest known, Searches, Reading notes |

- Checked in the sources: MV94 does not use the name of Walsh and gives no proof, so the paper speaks of the structure, and of the decomposition of (S1). EKK97 gets unequal weights only when the
  index functions differ by a change of scale; the weights are then 1/(1+alpha) and alpha/(1+alpha) (our computation from beta = (1-alpha)/(1+alpha)).
- FvZ70 bounds the minimax risk over all pairs of means; KK23 and Bather have means of sum 1. The paper says it.
- **Not done: the corollary for a known horizon** (paragraph "Known horizon" after `thm:upper`). The owner asked for it on 2026-12-30, with a proof, in the next version that has another reason. But
  `certify.py check` refuses any new result in a source correction without an open erratum ("a source correction changes no statement"), as AGENTS.md section 5.6 says. The paragraph is unchanged. It is for the next
  version that may change statements.
- The notes of 2026-12-28 on P001 v8 (earlier sources for the limit policies, the noise and the screening) are not in the audit, so nothing was changed for them.

Dead ends: none (no mathematics in this session).

## Simulations

- `sim.py tune` (1500 rounds): best parameters near b = 0.5, c = 0.4; c = 0 (follow the leader) diverges.
- `results.json`: all policies, 4000 runs per gap. `results_lag.json`: 16000 more runs for the threshold rule.
  The first 4000 runs of the threshold rule gave 0.755 at n = 10^4, the 16000 others 0.708. The figure pools
  the 20000 runs (0.717). The regret has rare large values, so the standard errors are optimistic.

## Web queries

See DOSSIER.md, section Searches.
