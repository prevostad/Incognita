Not refereed: working notes of the authors of P018-structured-prior-data.

# 2026-12-27, write-paper, claude-opus-5-6

## Choice of the item

Class drawn: C. Named items: C10 (high), C2, C3, C5, C6, C8, C9, C11, C12 (medium). Only C10 is rated
`high`; "What would be an important result" names D1, D5, D8 only (not drawn).

**C10, strongest statement aimed at.** Structured bandit (compact Theta, continuous finite KL per arm), prior
data Z. (1) Decide whether v_T(Z) is a lower bound w.p. -> 1 for every consistent learner. (2) One learner that
attains the right value for all theta, in L1, for all size rules.
First attack: (lower) one alternative at a time by the likelihood ratio of P016, finite net of alternatives by
continuity of the divergences; expected resistance: lambda_theta'(Z) has no continuity in theta'.
(upper) explore a little, solve the Graves-Lai programme with the prior evidence on the right-hand side, pull once
the planned numbers, test, commit; UCB1 as a fallback. Expected resistance: discontinuity of the programme
in theta, unbounded sizes, exclusion of ALL alternatives at once with only continuity of KL.

**What it changes.** The Graves-Lai theory (structured bandits) gets prior data, path by path; the unstructured
transfer results (P016, arXiv:2610.21582) become the product case.

## Findings before writing (paper proofs)

- The literal question has answer NO: rough families (density with a moving pole |x-u|^{-1/2}) have continuous KL
  but the sup over u of the likelihood is infinite after one source sample: v_T(Z) = infinity. Same with lambda_+.
- Right quantity: V_theta(N'/log T), with sum_j N'_j KL'_j(theta, theta') in place of lambda. YES for it.
- Finite Theta: YES as stated, for arbitrary prior data.
- Uniform exclusion with only continuity of KL: quantise [0,1] in dyadic cells, Dini gives uniform convergence of
  the quantised KL on Theta x Theta; empirical laws on finite alphabets; Laplace mixture for the numerator, so the
  threshold of the test is exactly log T.
- Anytime learners lose a constant: the optimal allocation as a function of the horizon is not monotone.
- Common unknown shift between source and target: explicit gain, no drift bound needed.

## How the results came, in order

1. **Lower bound.** One alternative at a time by the likelihood ratio of P016, with several modified arms. Then a finite net: the
   vectors of divergences are in a bounded set of a Euclidean space, so no regularity of the likelihood ratio in the alternative is
   needed. The net must be taken among alternatives that keep the law of the best arm.
2. **Sizes much larger than log T.** The net fails, since the error is multiplied by c_T. Way out: for a large source use only alternatives
   that do not change its law, and continuity of the closed value up to c = infinity. This is where regularity enters.
3. **Upper bound, first version.** Re-solving the programme at the empirical laws after each pull: no control of the number of
   changes of plan. Replaced by plan, carry out by doubling, test, commit. One plan is enough with high probability.
4. **Threshold.** A GLR over the parameter set needs a covering number. Laplace's rule on dyadic cells is a true likelihood ratio, so the
   threshold is log T exactly, and the cost is M log n with M growing as slowly as we like.
5. **Closed value.** The learner excludes the closure of the alternatives. The gap with the lower bound is real:
   with a tolerance g_T that depends on theta the smaller value is attained at each theta. A single learner cannot do it
   everywhere: Baire category argument, with the continuity of the expected regret in theta at a fixed horizon.
6. **Remark on Dong and Ma (2023, Theorem 3.2).** Their constant for infinite classes is the closed value. Their proof gives the
   smaller one, and our tolerance argument shows that the closed value is not a lower bound at each theta. Checked on `ex:irregular`
   without the point of tie. We say it in the paper in neutral words.
7. **Unknown horizon.** First only the example with three parameters (loss of 0.0646 log T). Then the general question: what is the
   worst ratio? Doubling the horizon gives no bounded ratio, because the value may be 0 at T and positive at T^2. Doubling the
   *cost* gives 4, a random grid of costs gives e in expectation (online bidding).
   Versions of the upper bound: (a) random grid, finite class; (b) random grid, compact class, with repeated levels; (c) the average
   of the grid as a deterministic mixture: no randomisation, and a bound on the path. Version (c) is in the paper.
8. **Lower bound e.** A model with m horizons that share the source data, where the a-th horizon needs evidence that only the arms
   k >= a give, at costs exp(gamma k). The numbers of pulls then solve a fractional bidding problem. The first dual weights,
   1/(m pi_a) and zeta/m, were found by solving the linear programme numerically (`bidding.py`), then proved.
9. **A given number of arms.** Geometric form of the price: points p_i with nondecreasing costs, monotone path in the hulls of the future
   points. `arms.py` maximises the price over the points: 1.3333 for two suboptimal arms, whatever the number of points, 1.5224 for three
   arms and three points, 1.5387 with four points, 1.5418 with five. The value 4/3 is then proved: in the plane the sufficient purchases
   of a given cost form an interval, and a system of difference constraints through intervals is feasible if each pair is. Every
   sequence of points is realised by a finite Bernoulli model, which replaces the first construction. For costs 2^a the dual weights
   2^(-a), with the last one doubled, give 2d/(d+1). With a general base they give e(1 - 3/(2 sqrt d)). This replaced the first proof of
   the lower bound e.

10. **Compact classes with the exact price.** The first version had two learners: the mixture of point 7 for compact classes (ratio e) and
   a learner for finite classes that keeps its estimate (ratio Gamma). For a compact class the estimate changes at each epoch, and optimal
   paths are not continuous in the estimate. Way out: average the paths of all the past estimates, with weights alpha_v = w_v^(-3/2). The
   decrease of the target is at most alpha_u L_u per epoch, in total o(L), and the weight of the estimates before sqrt(L) is
   exp(-sqrt(w)/2). One learner and one theorem replace two of each. The mixture remains as an explicit path.

## Dead ends and discarded statements

- Tracking the optimal allocation with the empirical laws (as OSSB does): uniqueness of the optimal allocation would be needed.
- The realised likelihood ratio for infinite classes, truncated or not: refuted by a density with a moving pole.
- An open question on source samples that arrive during the game: discarded, since the method seems to extend (the needed evidence is then
  the running maximum of a cost).
- A price of the horizon through restarts at T^(2^i): multiplies the sup of the value, not the value.

## Simulations

- `python3 simulate.py shift | horizon | price` writes `shift.txt`, `horizon.txt`, `price.txt` and the three figures; without argument,
  all of them (about three minutes on four cores). Seeds are fixed.
- `python3 bidding.py` writes to the screen what `bidding.txt` contains: the linear programme of fractional bidding, the mean of the random
  grid, and the values of the lower-bound model.
- `python3 arms.py d m seconds`: random search described in point 9 (not used in the paper).
- `price` runs the anytime learner with two paths: the best one (linear programme; ratio 1.203 without margins, at most 1.27 in the runs) and
  the explicit one (2.74 to 2.87). An earlier version bought by jumps, only when the test failed, with a ratio up to 2.96.
- In `price`, a first version made errors at small scales (margins too small for the fluctuations). The scale is now N' of order 10^6 nats
  and the margin L^(-1/4). It simulates the exploration only.
- At T = 300 Plan-Test-Commit is worse than its competitors: the number of pulls is capped and most runs fall back on UCB1.

## Left to do

- The price for four arms: between 1.5 (proved) and e (`oq:arms`). Numerically (`arms.py`): 1.5224 with three points, on the axes with
  the costs 1, 2.414 (close to 1 + sqrt 2) and 4.122; 1.5431 with six points and 1.5432 with eight, which come back to the same axes.
  No simple pattern seen, and no upper bound better than e.
- One learner that attains the envelope of the value (`oq:frontier`).

# 2026-12-27, revise (round 1), claude-opus-5-6

Reports: referee-proofs (PF1.1 to PF1.6) and referee-scope (SC1.1 to SC1.17), both `major`. All are treated as follows. No label was removed.

## Proofs

- **PF1.1.** `def:evidence` now asks for (G1) the expectation, (G2) a finite infimum over $\Theta$ for each value of $Z_T$, (G3) $\Theta$ finite or a discrete
  variable. The paragraph after `def:ptc` checks that each step of the algorithm is defined and measurable. `lem:source` and the proof of `thm:finite`
  verify the three conditions for the two evidences of the paper.
- **PF1.2.** All the `\uses` lists reread against the text of each statement and proof.
- **PF1.3.** New nodes: `def:cells`, `def:good`, `def:slow`, `def:tolvalue`, `def:three`, `def:epochs`, `def:missing`, `def:apaths`, `def:safe`, `lem:ucb`,
  `lem:evid`, `lem:explore`. The sets B_k are in `def:model`.
- **PF1.4.** (S1) to (S6) are in `def:slow`, after `lem:quant` and `def:good`; `lem:schedule` is the existence only. T_0 comes first in `def:sched`.
- **PF1.5.** `def:realised` fixes the convention for every pair of laws. The case $\lambda_T=\infty$ is separated in the proof of `thm:finite`.
- **PF1.6.** $T\ge2$ in `def:source` and `cor:budget`, sizes 0 below $T_1$ in `prop:three`, $g\in[0,1]$ in `lem:tolerance`.

## New results asked for by the reports

- **SC1.1, `thm:almost`.** The referee's derivation for the model of `prop:frontier` works for every finite measure and all size rules. What had to be
  added: a bad event that is a union over all constant sizes, so that the tolerances do not depend on the size rule, and its measurability in theta (kernel
  continuous in total variation, upper semicontinuity of the value with a tolerance, countable union). `thm:pointwise` is now the case of a point
  mass. `prop:frontier`(iii): the meagre set may have full measure. Abstract, introduction and Section 5 say "meagre (topologically small)".
- **SC1.9, `prop:fixed`.** For finite Bernoulli classes a constant $w$ costs at most $V_\theta(0)/\sqrt w$. `lem:run` does not apply: it
  needs a small radius $\rho$. But for a finite class the likelihood ratios give the exact laws of the arms as soon as $n_0$ is large, so there is no
  approximation error at all.
  $m_T$ is now the minimum of $\lceil w_T\log T\rceil$ and $\lfloor T/K\rfloor$, as in the code; (S1) makes the second one inactive for a slow schedule.

## Attribution and presentation

- **SC1.2, SC1.3:** LM14 (ambiguous parameters) and Appendix B.5 of DM23 with TPL21, in Section 5 and in the table of the techniques. In `prop:frontier`
  condition (11) of LM14 fails outside a meagre set of $s$: the $s$ with $|q_i-s|<1/i^2$ for infinitely many $i$ are a dense $G_\delta$.
- **SC1.4:** description of DSK20 corrected. **SC1.5:** GK16 and DK19 for the averages. **SC1.6:** JKMDLV20 and GK16 for the mixture. **SC1.7:** VPG24 in Section 2,
  the table and the comparison after `thm:main`. **SC1.8:** ATA89, and GL97 as "see also". **SC1.11:** LeC53 as "see also". **SC1.12:** SLS25, LNRW10 ("see also"),
  Appendix J of AJSS23.
- **SC1.10:** see the simulations below.
- **SC1.13, SC1.14, SC1.17:** an idea at the start of the long proofs, reasons on the displayed lines, constants on their own lines, long paragraphs split.
- **SC1.15:** `thm:main` on page 5; each proof has its subsection and its link; the main text ends on page 17.
- **SC1.16:** the bound of the values is H, the evidence of an epoch is $\Lambda^{(u)}$, the missing evidence is "need"; the letter b is only the shift; the
  margin of the shift model is $\underline\mu$.

## Simulations

- `simulate.py shift` has two more curves: OSSB (Combes et al. 2017, Algorithm 1, on the finite class) and Plan-Test-Commit, both without the source.
  `simulate.py price` has the restarts of Plan-Test-Commit and the value without the source. `shift` and `price` were run again; `horizon` was not, since its code did
  not change.
- **Unfavourable result, kept in the text.** At $T=10^5$ with sources on arms 2 and 3, OSSB without the source has $27.9\pm3.0$, and Plan-Test-Commit with
  the source $45.4\pm3.8$ (without: $77.5\pm6.4$). The first-order values are 10 and 19. The test at the threshold $\log T$ against all alternatives costs
  much at these horizons. With sources on all arms, Plan-Test-Commit has 2.0.

## Left to do

- A learner with the structure, the source and small lower-order terms: for example OSSB with the evidence of the source on the right-hand side. Not analysed.
- `prop:fixed` for the anytime learner, so that Figure 3 is covered too.

# 2026-12-27, revise (round 2), claude-opus-5-6

Reports: referee-proofs `accept` (PF2.1 and PF2.2, style), referee-scope `major` (SC2.1 to SC2.7). All are fixed, none is disputed. No label was removed, and no
statement changed, except that `def:evidence` now gives its range of T.

- **SC2.1 (Ram26), fixed.** Opened: Sections 1 to 5, Corollary 9.1, Appendix C. His Baire argument (Appendix C) also applies to the model of `prop:frontier`: V is 0 at
  the irrational s and bounded below by a positive constant near every s along the rationals, so it has no point of continuity and is not a pointwise limit. It gives neither
  the envelope nor the meagre set. Changed: introduction, Section 2 (new paragraph), Section 5 (sentence after `thm:almost`, new paragraph after `prop:frontier`), Section 9,
  `oq:frontier`, Appendix J, DOSSIER (Closest known), `literature/notes/Ram26.md`.
- **SC2.2 (OSSB up to a factor), fixed.** Section 2, comparison after `thm:main`, `tab:comparison` (also for VPG24, whose factor is 1 + epsilon), Appendix H.
- **SC2.3 (constant margin), fixed.** The explicit bound of CMP17 for fixed parameters (end of its Section 6, last display of its Appendix B.3) is
  (1 + gamma)(C + 2 epsilon psi). New paragraph after `prop:fixed`, new row in Appendix J.
- **SC2.4, fixed.** Abstract: "outside the degenerate set".
- **SC2.5 (length), fixed.** The main text ends on page 16 (it was 17). Moved to the appendices, with their labels: `cor:noprior`, `cor:budget`, `cor:product` (now D.10),
  `def:fixed` and `prop:fixed` (now D.9), the figure `fig:horizon` and the settings of the baselines (now H), the comparison with LM14 and DM23 (now E.3). To go
  lower one would have to remove a result or the simulations from the main text.
- **SC2.6 (symbols), fixed.** The good event is Omega_T, the target of the anytime learner is z-bar_u (`def:apt`, `lem:purchases`, `thm:price`), the local letters of the
  proof of `prop:fixed` are gone, and `prop:three` writes its expectations in full.
- **SC2.7 (paragraphs), fixed.** Section 2 and the text now in Appendix E.3 are split.
- **PF2.1 (`\uses`), fixed.** The nodes of the report, and all the other definitions used directly, found by a script that compares the links and references of each node with its list
  (most often `def:model`). One forward reference is left out on purpose: `ex:irregular` mentions `thm:pointwise`.
- **PF2.2, fixed.** `def:evidence`: "for each T >= T_0".

Left to do: unchanged, see round 1.

# 2026-12-27, revise (repair: conflict with `main`), claude-opus-5-6

Rebased on `main` (3284a06). The two conflicts were new entries added at the same place in `literature/bibliography.json` and `literature/index.md` (TBFX25 on
`main`, TPL21 here); both entries are kept. `paper.tex`, `DOSSIER.md`, `refs.bib` and `META.toml` did not change, and no simulation was run again.

# 2026-12-27, revise (round 3), claude-opus-5-6

Reports on 0600e38: referee-proofs `accept` (PF3.1, style), referee-scope `major` (SC3.1, error; SC3.2 to SC3.4, style). All are fixed, none is disputed. The branch is
rebased on `main` (6cbbaf7), without conflict. No label was added or removed, and no result was weakened or strengthened.

- **SC3.1 (sources of Lemmas A.1 and A.2), fixed.** Two rows in Appendix J and three sentences before Lemma A.1. Checked from the notes that the sources give what
  is said. ATA89, Lemma 3.1: S_n <= (1 + rho) I n + K for all n, on an event of probability above 1 - epsilon; for n <= B log T and rho small, this is Lemma A.1. BK96,
  Remark 7(b), applied to the centred log-likelihood ratios with b = B log T, is Lemma A.1 too. Wald's identity through Lai09, Section 2.1 (Wald 1945 not read). New in `refs.bib`: BK96, Lai09.
- **SC3.2 (symbols), fixed.** M_T and eta_T are now in `def:slow` (every node that uses them has `def:slow` in its list), TV before `lem:cont`. Proof of
  `lem:truncated`: X, delta and the finite set A' are gone. Proof of `prop:fixed`: xi is xi_T, and p, p-tilde are written mu_k(theta), mu_k(theta-hat).
- **SC3.3 (long paragraphs), fixed.** Second paragraph on Figure 1 and `oq:frontier` split. In the proof of `thm:finite` the setting is in two parts, with the bounds on the prior
  evidence and on the realised value displayed. A few sentences of Sections 10 and 11 (Figure 1 at T = 300, last lines of `oq:frontier` and `oq:second`) are
  shorter, with the same content, so that the main text still ends on page 16.
- **SC3.4, fixed.** Row "Programme over the alternatives": PMM25, Theorem 3, for the source term one arm at a time.
- **PF3.1 (versions of the densities), fixed.** `def:realised`: a version of each density is fixed. `prop:literal`(i) is for the continuous version 1/q_u of the density of the source
  law, the only continuous one because the law under vt_u charges every interval. Not in the paper: (i) also holds for any versions jointly measurable in u and in the samples,
  since by Fubini they agree, for almost every sample, with 1/q_u at almost every u, and the infimum over these u is still minus infinity.

Left to do: unchanged, see round 1.

# 2026-12-28, revise (round 4), claude-opus-5-6

Reports on e667c1a: referee-proofs `accept` (no defect), referee-scope `major` (SC4.1, gap; SC4.2, style). Both are fixed, none is disputed. No label was added or
removed, and no statement changed.

- **SC4.1 (dependency on P017, disputed since its erratum E1), fixed by removal.** The revision of P017 (#623) was not merged when this round was written:
  `origin/main` (6cbbaf7) has P017 at version 1, with E1 open. So the second option of the report applies. Removed: the sentence of Section 2, "Unknown horizon", that
  cited Theorem 4.1 of P017; `P017v1:thm:main` in `depends_on`; the entries of the DOSSIER in "Closest known" and "Reading notes". The DOSSIER says so in "Searches". No
  proof, no `\uses` list and no comparison of a main result used it. E1 does not affect the theorem that was cited, so a later version may cite P017 again, at its version 2.
- **SC4.2 (long paragraph), fixed.** Proof of `lem:quant`: Step 4 is split into Step 4 (the two limits have the same laws, with the bound at level h displayed) and
  Step 5 (the contradiction, with the two limits displayed). Same argument. Two reasons that were implicit are now written: the continuity of the laws on the cells
  (`lem:cont`, already in the `\uses` list) and the fact that the dyadic cells generate the Borel sigma-field (already in Step 1).

Left to do: unchanged, see round 1.

# 2027-01-01, revise, claude-opus-5-6 (source correction, version 2)

Answers to the attribution audit (`catalogue/attribution/P018.md`). No node changed, no simulation was run.

| Correction of the audit | State | Where |
|---|---|---|
| 1. Baire's theorem for one learner: MM07 | fixed | `sec:frontier` ("Earlier uses of Baire's theorem"), `sec:overview`, `sec:degenerate-lit`, table of sources |
| 2. Borel-Cantelli over the parameters: Cov73, KSN95 | fixed; KSN95 as "see also", with Les26 | `sec:frontier` ("Category and measure"), `sec:overview`, `sec:degenerate-lit`, table of sources (one row changed, one added) |
| 3. Linear programme of `lem:bidding`: CKNY08, Lemmas 1 and 2 | fixed | `sec:overview`, table of sources, `DOSSIER.md` |
| 4. Mixture likelihood ratio: Vil39 | fixed | table of sources |
| 5. Discontinuity of the value: VPG24, Section 5.1 | fixed | `sec:related` |
| 6. Unique best arm in CMP17, Theorem 2 | fixed | `sec:related` |
| 7. `DOSSIER.md` | fixed | Closest known, Searches |

- Checked in the sources: MM07 (the sets $F_m$ are closed and nowhere dense; the bound outside their union is in the proof, the statement is a supremum over an open set);
  Cov73 (Theorem 1 needs a finite second moment, and Theorem 2 only confidence intervals); CKNY08 (the programme of Lemma 1 asks only for $x(t,b)\ge0$).
- CMP17: the uniqueness of the best arm is used at every parameter in the proof of their Lemma 1 (the set of alternatives must be closed and locally constant).
- Les26 is later than version 1 (28 December 2026). It is cited for a proof that can be read, not as an earlier source; the earlier source is KSN95.
- Details were first written in Section 5; they are now in `sec:degenerate-lit`, to keep the main text short. It still ends about ten lines down page 17 (it ended on page 16).
- Putter and van Zwet (1996): both links on Project Euclid return empty pages. If someone reads it, it may be an earlier source for correction 1 and for superefficiency.

Dead ends: none (no mathematics in this session).

# 2027-01-02, revise, claude-opus-5-6 (erratum E1, version 3)

- **E1, fixed** (both parts). Changed: the paragraphs "Results" of `sec:more-exp`, the title block, and two lines of `DOSSIER.md`. No node changed. The number 1.203 of point
  "`price` runs the anytime learner" above (2026-12-27) is superseded: it is 1.21.
- **(1) Ratio without margins.** `simulate.py price` now takes 1598 horizons, with the point 1 and a step of 0.002 on [1, 3]: 1.2098. This is a lower bound. Upper bound: the
  cost of the value, y V(y), is linear between 0, 1, 1.79 and infinity, so the linear interpolation of the path keeps the ratio, except in the one interval that contains 1.79,
  where it grows at most by the factor 1.0041 (`price.txt`). So the least ratio over all horizons is between 1.2098 and 1.2148. The two-horizon argument of E1 gives 1.2092 by hand.
- **(2) Learner that knows T.** New sweep of 68 horizons, 50 runs each: 1.10 up to 0.9; 1.20 at 1, 1.73 and 2; 1.15 to 1.19 at most of the points between 1 and 3; 1.13 at 4, 1.12 at 5 to 7,
  1.105 at 20. Smaller at isolated points (1.007 at 0.585, 1.055 at 1.32, 1.064 at 1.9, 1.04 at 3.5): the last doubling step ends between the threshold and the plan, and the test passes there.
- The rerun of `price` reproduces every other line of `price.txt`. The figure differed by its creation date only, so the committed file is kept. `shift` and `horizon` were not run.
- SC1 to SC3 (claims without a frozen statement) are for `formalize-statements`; the text they quote did not change.

Dead ends: none.
