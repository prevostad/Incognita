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

# 2026-12-24, revise, claude-opus-5-6 (round 1 of the referees)

No mathematical error was reported. All the defects are fixed, none is disputed. No claim of a theorem changed.

## Answers

- SC1.1 (net, evidence): the equivalence "count below its net iff r log N + I < lambda log s" is in Section 6.1, with HT15 (3) and
  Algorithm 1, and P000 Definition 5.1 for the weight and the frozen statistics; GK16 Section 3.2 (7) for the pairwise part.
  Rows of `sec:attribution` corrected. New, as far as we know: weight = degree of uniformity, dispersion in the evidence.
- SC1.2 (Lorden): paragraph "Multi-stage tests" in `sec:related`; L83 and GHRZ19 Section 3.2 in `sec:attribution`.
- SC1.3 (double explore-then-commit): JXXG21 read (literature/notes/JXXG21.md), compared in `sec:related`, `tab:comparison`, dossier.
- SC1.4: "known horizon" for MG17 in the text and the table; Lai87 Theorem 2 in the text and the table.
- SC1.5: see "Experiments" below; script and command named in `sec:examples`; reason why HY is not run.
- SC1.6: gap s -> sigma; cost c -> zeta; events B, B' -> calligraphic E, E'; budget Lambda -> calligraphic B; base measure lambda ->
  nu_o; threshold lambda -> y; contraction factor lambda -> chi. c is always an arm, s always a round.
- SC1.7: a reason on the lines of the align chains of Appendices B and C. Lines without one are pure algebra.
- SC1.8: "Idea." paragraphs in the proofs of `thm:lower`, `thm:price`, `lem:noise`, `lem:service`, `lem:leader`, `lem:net`,
  `lem:recursion`, `lem:noisy`, `thm:upper`(iii).
- SC1.9: paragraph "Change of reward class" in `sec:setting`.
- SC1.10: the four targets are written inside the definition of T; their short names are defined in Appendix C only
  (`def:rank-constants`); costs renamed Phi_1, Phi_2; G_i expanded in `lem:spring`.
- SC1.11: `thm:boundary` Steps 1-2, the setting of `sec:pf-key` (now `ass:key`) and Section 7.1 displayed.
- PF1.1: `\uses` of `cor:hy`, `thm:upper`, `lem:recursion` and all of Appendix C redone. A script found no unknown label, no
  cycle, and no lemma named in a proof and missing from its list.
- PF1.2: eq:moment is `lem:noise`(v); eq:unrolled, eq:product, eq:finite-time and eq:unrolled-regret are `lem:unroll`.
- PF1.3: new nodes `ass:schedule`, `def:rank-constants`, `lem:constants`, `def:noise`, `lem:dispersion`, `def:capped`, `def:poor`,
  `ass:gap`, `def:recursion`, `lem:fixed-point`, `def:calm`; in Appendix B `ass:key`, `def:tilt`.
- PF1.4: the two combinations of pairs of phase k are named; q^(k) is the explicit sequence of the proof of `lem:noisy`; its
  hypothesis holds by (a).
- Remark of the draft-judge: comparison with WF23 added to `sec:related`.

## Experiments (replaces the figures given above)

- Thompson sampling now has the standard normal prior of KO21b Algorithm 1 (it had a flat prior). UCB: 40000 runs instead of 1000 (code
  vectorised for two arms). BaSE added (GHRZ19 Algorithm 1, gamma = 1, imposed grid, knows the last end), 40000 runs.
- experiments.py takes about two minutes. NAP is unchanged, and so are the medians on the long grid (2.42 and 2.28).
- BaSE has the smallest regret at the two smallest gaps (it knows the horizon) and is above UCB elsewhere.
- Not done: a Bernoulli panel with HY, and a panel of gap^(2 beta) E N against the gap (both optional in the report). The second one would
  mostly show the unspecified constants at these horizons.

# 2026-12-26, revise, claude-opus-5-6 (dependency check P000v5 -> v6)

- Not affected (`dependency-checks.md`). P000 v6 corrects sentences on its figures only (its erratum E2). A comparison of the two
  sources found every environment, proof, heading, macro and label identical, in the same order. P015 uses no figure or simulation of P000.
- `depends_on` names v6. `paper.tex` and `DOSSIER.md` were left unchanged in this session (version 2 below changes both).

# 2026-12-27, revise, claude-opus-5-6 (round 1 on the dependency check; erratum E1, version 2)

- SC1.1, PF1.1: fixed. `dependency-checks.md` names `thm:main` as Theorem 7.1 and says that version 1 of the paper printed 6.1 by
  mistake. The conclusion "not affected" stays.
- SC1.2, PF1.2 (= E1): fixed in `cite:INC-P000-thm:main` (title), the introduction, "Imposed batches", `tab:comparison`, "Closest
  related work", and the dossier. Entry E1 with its `Revised in` line, `version = 2`, section Changes of the dossier. "Theorem 6.1" of
  JXXG21 is another source and stays. None disputed.
- Lesson: the first check compared the sources of v5 and v6, which shows that the numbers did not move, not that the numbers
  cited are right. Compile the dependency and read the numbers in its `paper.aux`.

# 2026-12-28, revise, claude-opus-5-6 (erratum E2 and attributions, version 3)

Scope: E2, and the attributions of `catalogue/attribution/P015.md` in the same version (owner's answer of 2026-12-28). A script
compared `paper.tex` with `main`, environment by environment: only `tab:comparison` differs (one row added, two theorem numbers).

## E2

- Fixed (text of "Interpretation of Figure 1"; no node). Numbers recomputed from `results.json` by `check_erratum_e2.py`; the simulations were not run again.
- The fix proposed in the entry ("from the end 96 on, larger than UCB") is true in the plotted panels, not at every gap: at the gap 0.05
  NAP is below UCB and Thompson sampling at 96 (bands overlapping) and at 7680. So the text names the panels.
- Found on the way: "for small gaps it behaves as if the arms were equal up to the last batch" is not what the data say (shares 36%,
  29%, 21% at 7680). What they say: up to 7680 NAP is within 11% of UCB and Thompson sampling, and the last batch makes the difference
  (ratio up to 6.8). Replaced.
- The other sentences on the figure were checked too (BaSE; the crossing of the two values of beta, at the last end): true.

## Attributions

Done: HT10, PRCS16 (Proposition A.1), Pro03, ZJM20, GHRZ19 (Lemmas 4-5 for the gap), FG24, TBFX25 (for Lai and Shih), KMS21 (as a claim), RJX24
(orthonormal arms; 5.4 instead of 5.2 in the table), BK96. Details in DOSSIER.md, Changes.

- KMS21: Appendix B.4 read again (arXiv v1). The asymptotic part refers to Lemma B.18, with 4 log T / gap^2: twice the constant claimed. The
  paper says this and does not judge the statement.
- Not cited: Lai and Shih 2004 (paywall), Bauer and Koehne 1994, Proschan and Hunsberger 1995 (not read), BT24 (restates L83, which is cited),
  SZZ23 (orders only; FG24 is the source with a constant).

## Dead ends

None (no mathematics in this session).
