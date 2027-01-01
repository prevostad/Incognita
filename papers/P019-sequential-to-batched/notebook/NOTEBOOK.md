Not refereed: working notes of the authors of P019-sequential-to-batched.

# 2026-12-30, write-paper, claude-opus-5-6

## Before choosing: the named items (D4, D5, D7)

None of the three carries a rating, and the roadmap names no id under "What would be an important
result". So the rule is: the item whose answer would be strongest.

- **D4 (existence frontier).** Strongest statement: a consistent batched learner exists on a grid iff
  log log t_{l+1} = o(log t_l), and logarithmic counts iff the ratios are bounded. First attack: P000
  Lemma C.1 for necessity, forced exploration for sufficiency. A former session already told the owner
  that it follows from known entries in about a page; P014 (thm:dichotomy, cor:infinite) covers more.
- **D5 (beyond [0,1]).** Strongest statement: the factor x^2 (more generally the horizon two ends
  ahead) holds for EVERY class of laws in which the sequential constant is attained, by a reduction
  that uses the sequential learner as a black box. First attack: short independent runs of the
  sequential learner ("duels") are tests; many of them give any error level at the sequential price.
  Expected resistance: error sums over many batches, planning the number of samples of the next test.
- **D7 (batched best-arm identification).** Strongest statement: exact constant of the expected stopping
  time on a grid. First attack: Garivier-Kaufmann bound, one end ahead. With bounded growth of the ends the
  first order is trivial (first end after T* log(1/delta)); the interesting regime (ends growing
  exponentially) needs the unknown fixed-budget exponents for K >= 3. That is the blocking step.

**Choice: D5.** Aim: for every class F of integrable laws and every two-armed sequential learner on F
with E N <= C log T, a K-armed batched learner has E N_a(t_l) <= (C+o(1)) log t_{l+2} (three known ends) and
(1+eps) x^2 C log t (no known end, x unknown). Lower bound with K_inf of F when F is convex, an exponential
family, or the Gaussians of unknown variance. It would change the literature by replacing one proof per
family by one theorem. Second aim: a merely consistent learner is enough for counts log T * omega(T).

## Proof idea that works

- Duel of length T_i = e^{b_i} between two arms: a fresh run of the box; verdict = the arm pulled more.
  Wrong with probability <= 2 E N_sub(T_i)/T_i.
- All tests at integer level i are functions of the reward streams and of i only, never of the batch.
  So errors are summed over levels, not over ends (there may be many ends at the same level).
- Reject c if (1-eta) m_i of m_i duels say so and c has enough samples; plan the next count from the mean
  consumption of J_i duels at the next level.
- Invariant: a wrong leader at t_l needs an optimal arm rejected at t_{l-1} against a sub-optimal one.

## Dead ends

- Duels against simulated reference laws (to test "mean below mu"): works, but needs a dense family of
  reference laws and lists of levels, and a strict order when a level equals the best mean. Duels between
  the arms themselves remove all this.
- Exact constant x^2 without eps in M_0 for a black box: the wrong rejection has probability
  t^{-1+o(1)} only, while x_l -> x at an unknown rate; an error t^{delta_l} is not O(log t). HY and
  TwoAhead have a strict gain in the exponent, which a black box need not have.

- "A consistent learner is enough for counts omega(T) log T" (second aim above): a proof by amplification works, but medians of block
  means give the same counts with finite means only and no learner at all. Kept: `prop:free`.
- A floor of forced exploration at every level, and a target equal to a maximum over all levels up to the current one: both useless.
  The target at the level of the current round is enough, because m_j (y_j + 1) is non-decreasing in j.
- Removing eps in M_0 by letting eps depend on the past fluctuations of the ratios: a grid can be still for a long time and then move by a
  small delta; each such event costs t^delta, and there can be infinitely many.
- Changing the comparison law to gain in the exponent (mixing the two arms, in a convex class): the duel is easier or harder, but the
  only bound on its error stays 1/T, so nothing is gained. See `oq:exact`.

## The converse (`thm:between`), found while rereading the lower bound

The regular pairs give x^2, the finite classes of P012 at most a multiple of x. Is x a lower bound for every class, even if no optimal
sequential learner exists? A change of measure cannot say it, since the best sequential constant has no formula then. Reduction in the other
direction: the actions of batch l+2 are fixed at t_{l+1}, so a batched learner is a test with error log t_{l+2} / t_{l+2} that costs C log t_{l+1} pulls.
Many copies of this test, with l small, give a sequential learner with constant C/x. With sequential feedback nothing is planned.

- Why not C/x^2: one would have to simulate the pulls of arm a in batch l+1 without reading its rewards. For regular pairs the change
  of measure does it with the law G; a black box cannot.
- Sharpness of x: two hypotheses separated by a one-sided test (delta_0 against (1-h) delta_0 + h delta_1): the Chernoff coefficient at 1 equals the divergence.
  With two-sided tests the covering constant of P012 appears.
- First version of the box: `Lift` with verdicts of the batched learner. It fails, because the number of duels is not monotone when the length
  jumps from one end to the next. The direct construction (run the test, then play the winner) needs no monotonicity.

## One pair at a time (`prop:pair`), found while rereading `thm:between`(ii)

The hypothesis "there is an optimal box" is only used at the pair (P,Q). For one pair the laws are known, so the test can be made for them. Is 1/K_F always the best constant of a pair?

- First idea, reverse information projection of P on the convex set of better laws: needs convexity and a dominated class. Not needed.
- Second idea, a countable family of continuous functions as approximate likelihood ratios, dense in L1 of every law at once: works for every class. But the test already exists: Ram26, Theorem 6, (11). Quoted.
- The learner must stay logarithmic elsewhere. Danger 1: arm 2 is worse but its law is Q: only arm 1 can show it, at the price log T / K. Danger 2: arm 2 is worse and the j^2 pulls of the confirmation are
  too many: a screening with sqrt(j) samples makes them unlikely.
- Phases of length e in log t fail: the maximum over the phases of (cost of a vote) x 1(vote) is not small when P(vote) tends to 0 slowly. With geometric levels the sum is dominated by its last terms.
- Consequence: the factor is x^2 for every convex class. This was an open question of the first draft.
- Candidate value for the other pairs: see `oq:between`. The lower bound by the change of law fixes the pair of counts (at t_l, at t_{l+1}); a learner could alternate between two values and gain in mean.

## Experiments

`python3 experiments.py` (numpy, matplotlib; seed 20261230; 200 runs; about 16 s on 4 cores). It writes `results/counts.csv`, `fig_bernoulli.pdf`, `fig_gaussian.pdf`.

- First attempt with beta_0 = 4 and ends up to 10^18: only the flat part is visible (the net V_j is larger than every plan). Time is now followed on the
  scale of log t, up to log t = 1460: during a batch the counts have a closed form given the data at its start. beta_0 = 3 gives duels of length 34 at the last levels.
- The chains of duels of all the levels with the same T_j are shared, since a duel depends on the level through T_j only. This divides the time by 17.
- Last end of the grid with x = 3/2, mean count over benchmark: Bernoulli 1.74 (Lift_3), 1.94 (Lift_0), 0.44 (IMED frozen); Gaussian 2.67, 2.94, 0.44 (CHK frozen).
- No run had a wrong leader. The frozen policies are below the benchmark for the same reason: the runs that cost a whole batch are too rare to be seen in 200 runs.

## Web queries

See DOSSIER.md (Searches).

# 2026-12-30, revise (research round after judgement 1, 7/10), claude-opus-5-6

## What the judge asked, and the answers

- *The exact constant in M_0 is missing; do the four named models admit an exact learner?* Answered: `thm:exact`, `prop:guards`, `cor:ends`. Yes for [0,1], bounded moments, exponential families
  with an exponential left tail or a lowest atom; no for the Gaussians and the other families, where two known ends are needed and enough. `oq:exact` is removed.
- *For the named families the answer is the expected one.* The number of ends that must be known (0 or 2, never 1 or 3) and the role of the left tail were not expected.
- *The part on D3 is a transport; `prop:free` is a side result.* Both are now in appendices.
- *The left inequality of `thm:between` is less deep than it looks; what happens inside the interval is unknown.* Not treated; `oq:between` is kept, see below.
- *Nothing is quantitative or practical.* Not treated.

## How the result was found

- Start: the dead end "exact constant in M_0 for a black box" above. The wrong rejection of an optimal arm R has probability t^{-1+o(1)}. Where could a gain come from? The box protects *every* law of the class. If the bad
  samples of R look like samples of R', still better than Q, then the error under R is the error under R' times the likelihood ratio, exponentially small. This is (G2).
- When does it fail? When very few samples eliminate the arm: then the likelihood ratio is not exponential in j. So look at arms P_i with K_F -> infinity. For Gaussians KL(P_i, P^+) ~ K_F(P_i, mu(Q)), and nothing is gained.
  The same condition gives the impossibility. For exponential families the two conditions are complementary.

## Dead ends

- "M_2 is impossible too": false. A learner that sees t_{l+2} at t_l can still sample in batch l+1. The proof needs that batch l+1 is played without knowing t_{l+2}. This gave the theorem with two ends.
- Asking for the full gain (n proportional to j with a constant) in M_2: for a guard that is not strong, the really bad arms are then never rejected in time. The confidence must tend to 0, but slower than the error of the forecast:
  its square root works.
- First version of (G2) without the alternative "or Psi = 0": false for samples that look good.
- A guard from the deviations of the empirical K_inf: needs one inequality per class, which is what the paper wants to avoid. Means are enough.

## `oq:between`: what was tried

- Deterministic oscillation of (pulls of a) / log t_l between two values does not help: KL is convex in the pair of counts, and the average is at least the candidate value.
- A *randomised* phase may beat the candidate value, since the constraint is then on the law of the counts. Not worked out. This is why the question does not state the value as a conjecture.

## Checks

- Ratio KL(P_i, P^+) / K_F(P_i, mu(Q)) computed for six families; values in DOSSIER.md (Sanity checks).
- An independent agent (fresh context) read the proofs; its eight remarks are corrected (list in DOSSIER.md, Weak points).
- PA26 generalises discrimination equivalence to all classes and has no example beyond FG24. The Gaussians with unknown variance are one: let the variance of the bad arm tend to 0.

# 2026-12-30, revise (round 1, reports on `715ccac80a39`), claude-opus-5-6

Nothing is disputed. No theorem, proposition or corollary changes its claim, except that `cor:ends` now fixes $K$ (PF1.3). New nodes: `lem:oneduel`, `def:guardlevels`.

## Scope report

- SC1.1 (gap). INC-P015 is compared in `sec:intro`, `sec:related` ("Gaussian rewards on imposed grids", "Closest related work"), Table 1, after `cor:families` (known up to $\varepsilon$ there) and after `cor:ends` ($\Theta=(-1,2)$). META: `depends_on`. Dossier: closest known, C12 (first half only).
- SC1.2 (error). "Gap with the literature" rewritten: two constants are known outside $[0,1]$ (KO21b at $x=1$; INC-P015). Two rows added to Table 1.
- SC1.3 (error). FG24, Propositions 1 and 2, and PA26, Examples 4.3 and 4.4, credited in `sec:related`, after `prop:guards` ("What was known") and in the table of sources (three rows). The words "source not known" remain for the guards, the restricted parameters and the use with batches only.
- SC1.4 (error). CK15, Theorem 1, in `sec:related`, `sec:free` and the table, with the difference (almost sure, sequential).
- SC1.5 (error). ZCYC19, Theorem 3, before Ram26 in the table and in `sec:cited`. Hoeffding: not read, so only reported as the credit given by ZCYC19.
- SC1.6. `refs.bib`: ANKJ20 at AISTATS 2021 with its numbers (Section 4.3, Theorem 4); KO21b at ISIT 2021, numbers of arXiv v1, said in the entry.
- SC1.7. Credit to Ram26 in "Two arms suffice" and a row in the table.
- SC1.8. `def:regular` is in Section 3, the two learners are described before `thm:main`, the levels of the guarded learners are in `def:guardlevels` (Appendix C). Moved to appendices too: `prop:regular`, the comparison with discrimination equivalence. The comparisons asked by SC1.1 to SC1.4 take the room that this frees:
  the main text still has about 19 pages.
- SC1.9. "Idea" before the proofs of `cor:families` and `prop:guards`.
- SC1.10. Every `align` row has a reason (checked by a script: 78 rows). The chains named in the report are now `align` displays.
- SC1.11. Costs of duels $\Xi,\overline\Xi,\xi,\bar\xi$; set of instances $\mathcal I$; $\mu_{\max}$ for $D^{1/(1+\gamma)}$; $r'_k$ in `def:medians`; $g_\circ$ for the prefix of a grid; $W_n$ in `lem:lln`; $M_1,M_2$ in `lem:chain`; $D_n$ in `lem:unlift`, as in `lem:pairbox`; $\delta$ in (S3).
- SC1.12. Split: `def:schedule`, `def:fragile`, items 3 and 4 of `def:lift` (with (eq:avail)), the comparison with sequential feedback, Step 1 of `lem:plan`, the setting of `thm:exact`(iii), Step 5 of `prop:guards` (now Steps 5 and 6).
- Advice also followed: Wald's identity named; XMWX26 next to `def:pairbox`; C7 in `\extends` of `oq:between`; `oq:ends` has a first case (unimodal Gaussian bandits), and linear bandits, out of the scope of the roadmap, are removed; D3 called an extension; weak point 7 settled.

## Proofs report

- PF1.1. `def:schedule` in the `\uses` of `def:bad`.
- PF1.2. `prop:guards`(a), heavy tails, Step 4: the two small-sample cases have one item each ($\Psi$ bounded on the event; (G2) empty).
- PF1.3. $K$ fixed in `cor:ends`; the proof says that the value does not depend on it.
- PF1.4. `lem:oneduel`, for two laws of $\mathcal F$ with different means; used in `lem:errors`, `lem:gain` (laws $R'$, $\nu_d$) and `lem:pairbox` (laws $R_1$, $R_2$).
- PF1.5. `thm:exact`(iii), Step 3: the bound of `lem:lln` does not depend on the learner, which varies with $\ell$.

# 2027-01-01, revise (dependency check P012v2 -> v3), claude-opus-5-6

Not affected: `paper.tex` and `DOSSIER.md` unchanged, `depends_on` updated, reasons in `dependency-checks.md`. Consistency seen on the way: on the class of `thm:between`(iii), P012 `thm:fluct` gives
the factor $x$ exactly, since $2\mathrm{Ch}_{1/2}(\delta_0,Q_h)=\mathrm{KL}(\delta_0,Q_h)=\log\frac1{1-h}$.
