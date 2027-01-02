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

## Next attacks (see the next section: the first one is solved)

- `oq:bandit-source`: a source played by KL-UCB. Its size is c log T with c = 1/K_inf(P', mu'_2) when its samples
  look like P'. A version of `lem:sanov` for a stopped empirical law is missing.
- Worst case with several sources: which arms are excluded by at least one of M - q sources.

# 2027-01-01, revise (research round), claude-opus-5-6

Aim: a judgement asked for more interest. The strongest extension of D5 is that the trade-off has nothing to do with drifts:
attach a requirement to each element of any family of bandits.

## What was proved

- `thm:structured`: finitely many scenarios, arbitrary side information, one exponent per scenario.
- `thm:compact`, `cor:structure`: compact classes, and the exact price of trusting a structure.
- `thm:bandit-source`: a source collected by a bandit algorithm. It answers the old `oq:bandit-source`.
- `thm:structure-worst`: the worst-case price of trusting a structure. It answers `oq:worst-structure`, written in the same round.
- `thm:insurance`: any learner can be insured, as a black box. It replaced a learner for linear structures only, and gives the upper bound of `thm:structure-worst` for every structure.

- `thm:uniform`, `cor:structure-uniform`: a uniform worst-case guarantee costs nothing at first order. With the next idea it answers `oq:both-structure` (removed): one learner has the exact constant on each instance of a structure,
  its minimax regret up to logarithms, and the cover T^b outside.

- `thm:contextual`, `thm:contextual-lower`: the insurance in contextual bandits with a finite class G of mean rewards, and a lower bound of the same order K T log #G, for every learner. They answer `oq:large-insurance`
  (written and removed in this round) for finitely many arms.

## Ideas that worked

- Each scenario is rejected at its own level (1-beta(theta)) log T. For an infinite class a union bound loses the level; the average likelihood
  over a finite net is a martingale ratio against *each* scenario, so no union bound is needed.
- A lucky start: O(log T) rounds of low rewards of the other arms have probability T^(-o(1)), and a consistent algorithm then samples the bad arm as often as we want.
- Worst case for a structure: take a point of the structure and its reflection with respect to a constant vector. For one of them, half of the arms
  have gaps within a factor 2. So the known lower bound for one special structure holds for each given one.
- Handicap again: an arm "challenges" the choice of the base learner only if its confidence bound is larger by h. It decouples the two guarantees.
- The excess over the handicap does two jobs. Summed, it bounds the regret of the base learner everywhere (so a budget stops a bad one); and e + gap(challenger) <= gap(base arm) + width(challenger) - h,
  so a good base learner never spends it. The challenges cost the sum over n of (sqrt(6 log T/n) - h)_+ = 6 log T/h for each arm, whatever the base learner does.
- From a factor 3 to an additive premium: a first version had R <= 3 R_base + 15 K log T/h. Pull the challenger with probability eps only, and multiply the budget by 1/eps. The excesses grow to R_base + 6 K log T/(eps h),
  but only a fraction eps of them is paid, twice. So the fee does not change and the factor is 1 + 2 eps. With eps = sqrt(K log T/T)/h the second bound only changes by a constant, and eps R_base is below the fee.

- Store the rewards of the challengers and give them to the base learner when it asks for these arms. Then the pulls of an arm are at most max(base, verification), pathwise. The verification at the level (1-b) log T asks for exactly the
  exploration that the lower bound imposes on a robust learner, so it is free. Without the store, a learner that explores late would pay twice.
- Plan-and-Reject has no useful worst case on the structure: with small gaps it explores very long. Let r be the minimax regret on the structure. If Plan-and-Reject has not committed after (log T)^2 (1+r) rounds,
  switch to a minimax learner. The rounds before cost at most r, up to logarithms. On a fixed instance the commitment takes O((log T)^2) rounds on average, so the switch has probability O(1/r) and costs O(1).
- After the stop the index must have the full level log T: with the level (1-b) log T, the best arm is lost with probability T^(b-1), which costs T^b on a fixed instance.
- The handicap T^(b-1) bounds the time during which a base arm is underestimated: the sum over n of T^(b-1) exp(-n h^2/2) is of order T^(1-b), the premium.

- Contextual insurance: inverse gap weighting around the arm of the base learner, with the handicap h in the gap. Every error costs at most h or its square over h; the squares have a bounded sum at the arms that are pulled.
  Two kinds of exploration are needed: q/(h+gap) with q = log #G/(hT) for all arms, and eps/2 for an arm that is predicted better by more than h. The second one is free (a wrong prediction there is an error larger than h/2), and makes the budget work.
- The base learner must see contexts of the right law. So a coin that is independent of the context decides if it is told the round. A probability that depends on the context would bias its contexts.
- Lower bound for learners that look at the context first: do not count the contexts that the learner may select (union bound, factor T^N, as in MZ21). The increment of the mixture is a sum of m signs, Gaussian with variance S/m^2, where S is the sum of the squared likelihood ratios.
  Its largest value over T rounds is only log T times larger, and S is at most m^(7/4). So selecting contexts gains log T against m^(1/4): nothing.
- The factor K in the same bound: the learner can follow one policy and learn about it at each pull, so S explodes for this policy. Freeze each likelihood ratio after 16n/K matches. A pull matches about m/K policies, so few are frozen on average. A first version had K = 2 only.

## Dead ends and mistakes

- Contextual lower bound by flipping the best arm in all the contexts of a product class: the learner detects the change in a few contexts only. The product of the regrets is then KT, without the number of contexts. Random policies are harder to detect.
- Conjecture of the old `oq:bandit-source` (exponent for the typical number of pulls): **refuted** by the lucky start.
- `thm:structured` with beta = 0 was already in P018 (`thm:finite`), found after the first version of the proof. What remains is the unequal requirements; the text says so.
- `linear.py`: with the best arm pulled 40 log T times, the plan with margin 0.1 never rejects the alternatives that move the best mean a little. The margin needs about 540 log T.
- First plan for `thm:structure-worst`(ii): LinUCB with its ellipsoid and a handicap. It gives d sqrt(T) instead of sqrt(dT), so the frontier starts too late. Second plan: elimination with an optimal design and
  challenges inside each phase. Correct (commits be1363e, 0ab72e2), but only for linear structures, with worse constants. Abandoned when the budget made the base learner arbitrary.
- First rule for the challenges: compare the challenger with the largest structured index. Outside the structure it does not control the arm that is pulled. The rule must compare it with this arm.
- The product bound in the worst case is known for one structure (LS, Theorem 24.4) and for causal structures (LAR24): the first draft of the open question did not know it.

## Moves

- Numerical section, comparison table, example of the line: moved to the appendices; two sentences stay in the main text.
- Section 7 (exact powers), `prop:paid`, `cor:all-learners`: statements moved to the appendices, with a summary in the main text.
- Logarithmic sizes, worst case for a drift, algorithms of Section 6, `cor:sharp`, `ex:constants`: statements moved to the appendices, to keep the main text short.

## Files

- `structured.py`, `structured.txt`, `fig_structured.pdf`: Track-and-Reject. `linear.py`, `linear.txt`: the programme of `cor:structure` on a line.
- `check_bandit_source.py`, `.txt`: number of samples of a bad arm collected by KL-UCB. `verify.py`, `verify.txt`: `thm:uniform`. `contextual.py`, `contextual.txt`: the inequality of `lem:squarecb` and the constants of `thm:contextual-lower`. `challenge.py`, `challenge.txt`: `thm:insurance` and the counting step of `thm:structure-worst`.

## Web queries

Listed in `DOSSIER.md`, section Searches (the last thirteen), and the PDFs of arXiv:2006.09255 and 2012.13045.

## Next attacks

- `oq:bandit-profile`: an arbitrary profile with a source played by KL-UCB.
- `oq:decision-insurance`: solved and removed, see the next section.
- `thm:contextual-lower` needs m >= (4K log(KT))^8. For small classes, is the order still K log #G? For K = 2 and a class of two functions the question is the usual one.

# 2027-01-01, same round, later: an insurance for any learner in any problem (claude-opus-5-6)

## What was proved

- `thm:general-insurance`: any base learner, any stochastic decision problem where some learner has a regret at most sqrt(c n). Premium 4c/h, cover 6hT. It contains the contextual insurance, whose special learner (Trust-and-Regress, labels `thm:contextual` and `def:regress`, retired) was removed.
- `cor:insured-classes`: K arms (without the logarithm when K >= log T, with MOSS-anytime) and finite contextual classes (SquareCB).
- `thm:episodic`: in episodic reinforcement learning the product SAHT is attained, and necessary even for a fixed policy.
- `thm:context-insurance`: for any base learner on S contexts the product is KT, not SKT, up to logarithms and a constant factor in front of its regret. It replaces the version for a fixed policy (label `thm:policy-insurance`, retired), which had the factor 1 + O((L/h) sqrt(SK/T)).

- `thm:smooth-insurance`: smooth rewards on [0,1]^d. The product is K T in any dimension; same proof as `thm:context-insurance`, written for cells of contexts.
- `thm:covariates`: a status quo against a treatment with d Gaussian covariates. The least product is sqrt(d) T up to logarithms, lower and upper, when the square of the minimax regret is d T.
- `thm:testing`: for a fixed decision, in any stochastic decision problem, the least premium for a cover C is the cost of a test that notices a loss h within C/h rounds, up to logarithms. It explains all the products above.
- `cor:test-programme`, `thm:simulator`: for a trusted simulator in a finite class, this cost is the value of a linear programme, lower and upper, up to logarithms.
- `prop:two-safe`: with two safe environments the programmes do not give the price (values 0, premium of order T/C).
- `thm:value`, `cor:known-value`: any base learner is insured if the best value can be estimated; the premium is the regret of the estimate, up to logarithms, and a factor 1 + 1/lambda. It is a constant if the best value is known.
- `prop:experts`: this estimate is not necessary. With full information the rounds of B show the best value: premium at most 3, while an estimator that only sees its own rounds costs T/C.

## Ideas that worked

- A base learner that learns: do not test its decisions, compare the sum of its rewards with n times an estimate of the best value. The precision h is needed only after C/h rounds, so the precision is doubled with the number of rounds. The factor 1 + 1/lambda is the price of Markov's inequality for the switch; a higher alarm level gives a factor closer to 1 and a larger cover.
- Trusted simulator: play the optimal plan at random (each round draws a decision with probability proportional to its weight). No rounding per decision, so the bound does not depend on their number. Both errors of the likelihood ratio have the same bound, the affinity, so the divergence in the other direction is not needed.
- An insurance is a test: the regret of a learner is nondecreasing in time, so a cover C after T rounds is also a cover after C/h rounds, when a bad decision has lost a multiple of C. Converse: tests from the shortest to the longest. Two precautions: the test may lose a lot when the decision is bad (control by the rewards of the decision, in pairs of rounds), and a false alarm costs the minimax regret (the control level must be at least this regret, so that Markov's inequality gives a multiple of the cost of the tests).
- From contexts to cells: inside a cell the map of B may play several arms. It is enough to average its loss over the cell, and to have an oscillation below h/(500 log). The sum over the regret of B must use the true losses, the alarm the cell gaps.
- Status quo with covariates: the loss of arm 1 depends on two numbers (m, r), and the decision needs them only relatively to the scale of the effect. A stage of n observations costs n s with s the scale, and n s^2 is about sqrt(d): the premium is sqrt(d)/h, not sqrt(d)/h^2.
- Lower bound against a learner that chooses its contexts: the divergence is the sum of <posterior mean, context>^2. The posterior mean is independent of the next context, so a choice among T contexts gains a factor log T only. The norm of the posterior mean is bounded by (r^2/d) times the information, by Pinsker for each coordinate. No matrix concentration.
- With Gaussian noise of known variance, the squares of the rewards also detect the effect after 1/r^4 observations. Rewards +-1 remove this (the square is constant).
- The comparison of two learners needs no confidence bound of the base learner. Flip an independent coin: U plays with probability eps. The importance-weighted rewards are an unbiased estimate of (regret of B) - (regret of U). If B is good, only the noise can stop it, and the noise is T/eps: eps = c/(h^2 T) is exactly the value for which a deviation hT has probability exp(-c).
- The cost of U during the comparison is eps times nothing: U has played eps T rounds, so sqrt(c eps T) = c/h. This concavity makes the premium c/h and not eps sqrt(cT).
- Testing against learning: the "dead end" above (flip the best arm in all the contexts: the product is only KT) is in fact a theorem. A fixed policy on S contexts is tested on a random sample of the contexts.
- From a fixed policy to any learner: (1) a fair coin separates the inspections from the game of B, which is then independent of the sample; (2) the inspections learn the gaps of all the arms, not only whether phi(x) is beaten, since the map of B changes; (3) the alarm compares the loss per visit with delta T/t, not delta, so that an initial error is not punished.
- Precision of the inspections: the i-th sampled context is inspected at the precision i h. The cost is the sum of K/(i h), a logarithm times K/h. The number of inspections with a precision below the loss of their context has mean v/h: spread or concentrated losses are treated together. A single precision loses a factor sqrt(T/(SK)).
- With episodes the learner chooses its state, so a tree hides one good arm among SAH: nothing to sample, the full price.

## Dead ends and mistakes

- Trust-and-Regress (inverse gap weighting around the arm of the base learner): correct, with constants 14 and 8 instead of 384 and 6, but only for finite contextual classes and two pages longer. Replaced.
- Lower bound SKT/log S for a fixed policy on S contexts by matching moments (the alternative hidden in the signs of the gaps): false. A few contexts inspected deeply reveal one positive gap. This attempt led to `thm:context-insurance`.

## Files

- `insured.py`, `insured.txt`: Trust-and-Compare in a contextual bandit and in an episodic problem. `policy.py`, `policy.txt`: the inspections of Trust-and-Inspect for a large horizon, and the constants of the proof. `covariates.py`, `covariates.txt`: estimates, decisions and constants of `thm:covariates`. `testing.py`, `testing.txt`: both directions of `thm:testing` on two arms, and its constants. `audit.py`, `audit.txt`: `thm:value`, its constants and simulations with a known and an unknown best mean.

## Next attacks

- `thm:testing` for a base learner that learns. Its loss may begin at any time, and jump; a test must then run all along the game and give the alarm before the loss exceeds B. This definition is close to the insurance itself, so the statement loses its interest. `thm:value` gives a sufficient condition (an estimate of the best value). It is not necessary (`prop:experts`). Open: a necessary and sufficient one, where the observations of B are free; and the regret of this estimate for linear contextual bandits (the number of observations is known, KVB20).
- The cost of a test as a formula of the class (a modulus, or a coefficient as in the theory of decision-making with observations), at least for linear contextual bandits.
- `oq:least-product`: done for a status quo and Gaussian covariates (`thm:covariates`). Open: K arms (the covariance of the K effects is estimated in the same way, KVB20), an unknown law of the contexts (KVB20: the exponent of d is then close to 1), and a premium without the power of the logarithm.
- The constant in front of the regret of the base learner in `thm:context-insurance`: after an alarm, one could keep the policy in the contexts where it was not refuted.
- `oq:bandit-profile`, as above.

# 2027-01-01, revise (round 1 of the referees), claude-opus-5-6

Both reports: `major`, no mathematical error found in the proofs. All the defects are fixed; none is disputed.

## Answers to the defects

| Defect | Answer | Nodes changed |
|---|---|---|
| PF1.1 | fixed: rewards nonnegative at each step; ZCLD24, Theorem 1 restated | `def:episodic` (new), `cite:ZCLD24-T1` (new), `thm:episodic` |
| PF1.2 | fixed: DP16, Theorem 3 restated and used | `cite:DP16-T3` (new), `cor:insured-classes`, `thm:smooth-insurance`, `prop:cells` |
| PF1.3 | fixed: the size rule is a hypothesis of the lower bound only; (ii) and (iii) are one-sided, for every source strategy; the two-sided limits are the last sentence | `thm:main`, `def:robust-T`, `thm:exponent` |
| PF1.4 | fixed: stated for a learner with a given regret exponent at the single alternative | `prop:exchange`, `lem:finite`, `thm:main`, `thm:uniform` |
| PF1.5 | fixed: three lemmas | `lem:raise`, `lem:commit`, `lem:already` (new); `thm:structure-worst`, `thm:episodic`, `thm:compact`, `thm:uniform`, `cor:structure-uniform` |
| PF1.6 | fixed: convention for an arm without source sample | `def:handicap` |
| PF1.7 | fixed: `\uses` completed | the eight nodes of the report |
| SC1.1 | fixed: the claim on D6 is removed from the dossier, D5 is justified against "Out of scope", and Section 8.1 gives the reason for the two-sided drift | `DOSSIER.md`, Section `sec:worst`, text after `def:worst` |
| SC1.2 | fixed: the lemma of P004 is restated, and `lem:uniform` is its specialisation | `cite:INC-P004-lem:pa-assumptions` (new), `lem:uniform` |
| SC1.3 | fixed: see PF1.1 and PF1.2 | as there |
| SC1.4 | fixed: PR13, Section 4 and Theorem 4.1 read and recorded | `literature/` |
| SC1.5 | fixed: (i) AL99, see also; (ii) RZ10; (iii) KV18; (iv) Che59, see also; (v) LS, Theorem 14.2, and BH79, see also | Section `sec:related`, Appendix `sec:attribution`, proof of `thm:worst` |
| SC1.6 | fixed: GL97, ACFS02, Ing97, Bar02 (see also); AMS09, SA11, JGS13, WSLS16, ALNS17, BPR13, SZZ23b, GC11 (read in part) | as SC1.5 |
| SC1.7 | fixed: $\log T$, $\log(KT)$ written out; no auxiliary constant in `thm:simulator`; number of contexts $\#\mathcal X$, of cells $\#\mathcal Q$ | `thm:testing`, `thm:simulator`, `thm:value`, `thm:context-insurance`, `def:inspect`, `prop:cells`, `thm:smooth-insurance` |
| SC1.8 | fixed: new experiments with the constants of the theorems, two published competitors, curves and bands; baselines and bands in the figure of the worst case | Section `sec:examples`, Appendix `sec:more` |
| SC1.9 | fixed: see SC1.7; no symbol for the regret exponent; $\mathrm{WD}_T(V)$ and $\mathrm{WS}_T(\mathcal H)$ for the two worst regrets; the trimmed sum is only in the appendix | `def:drift`, `def:profile`, `def:worst`, `def:worst-structure`, `cor:count`, proofs of Appendices G and H |
| SC1.10 | fixed: paragraphs of at most about six lines in the main text, displays, steps | Sections 1, 2, 8 to 11; proofs of `lem:finite`, `thm:testing`, `thm:compact` |
| SC1.11 | fixed | Section `sec:overview` |
| SC1.12 | fixed: one inequality per line, with its reason | `thm:simulator`, `thm:contextual-lower` |
| SC1.13 | fixed: three tables | Section `sec:related`, Appendix `sec:attribution` |
| SC1.14 | fixed: experiments and first table in the main text, links to the proofs, macro | Sections `sec:related`, `sec:examples`; `thm:logsize`, `thm:smooth-insurance`, `thm:covariates`, `thm:structure-worst`, `thm:uniform`, `cor:structure-uniform` |

## What was learned

- The first-order statement (ii) was two-sided, so it needed the size rule for its lower half only. Splitting the sides removes the mismatch and makes the upper bound more general.
- Why a two-sided drift in the worst case: a first explanation ("a suboptimal arm that looks good misleads too") does not match the proof of `thm:worst`(i), where only the best arm drifts. The right reason: with a condition on the best arm only, the source may give the same mean to all the arms, and nothing can be gained even at drift $0$.
- `prop:experts`(i) was known up to the constants: SNL14, Corollary 1. Found by the referee's list; credited in the text.

## Experiments

- With the proved constants the protection is invisible at $T=30\,000$: the covers exceed the horizon. At $T=10^7$ (C code) the least handicaps are $0.004$ (arms) and $0.025$ (contexts), and the base learner is stopped in every run where it is wrong.
- Result to keep in mind: when the trust is wrong, CORRAL and D$^3$RB have a regret 10 to 300 times smaller than the insured learners. When it is right, the insured learner with the larger handicap is the best one. The constants $3hT$ and $5hT$ of the stopping rules are the place to improve.
- KL-UCB-Transfer gains nothing in the worst case over the gaps, even without drift: the gaps below its bound are not helped by the source.

## Dead ends

- A table with the whole comparison does not fit on one page. Splitting it by question (first order, worst case, problems) also reads better.
- An episodic experiment with proved constants: impossible, the constant of ZCLD24 is not explicit.

## Files

- New: `insurance.py`, `insurance.txt`, `insurance_curves.txt`, `fig_insurance.pdf`. Changed: `worst_case.py`, `worst_case.txt`, `fig_worst.pdf`.
- No longer used by the paper, kept as checks of the mechanisms: `insured.py` (fitted constant $\mathfrak c$), `challenge.py` (still used for the counting step of `lem:raise`).

## Next attacks

- Smaller constants in the covers: a stopping rule that uses the variance of the rewards, or the confidence bounds of $\mathfrak U$.
- `oq:least-product`: a decision-estimation coefficient (FGH23) where the reference models are the safe environments.

# 2027-01-02, revise (dependency check P018v2 -> v3), claude-opus-5-6

Not affected: `paper.tex` and `DOSSIER.md` unchanged, `depends_on` updated, reasons in `dependency-checks.md`. P018 v3 changes two numbers on a simulation; this paper cites P018 for
comparison and attribution only, in no proof. `DOSSIER.md` (Closest known) still says "version 2" of P018: to update with the next version of this paper.
