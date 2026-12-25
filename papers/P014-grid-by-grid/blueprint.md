# Blueprint of P014-grid-by-grid

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has 38 results to freeze (theorems, corollaries and lemmas, cited results excepted), the
lemmas of its appendices included. They are frozen over several statements pull requests (AGENTS.md
§6.1, at most about 800 lines of Lean each). The first one (this table's first version) adds the
learners: the algorithm `TwoAhead` (Definition `def:algo`), the informed learners (Definition
`def:informed`) and the uninformed learners (Definition `def:thinned`), with their checks. The second
one adds the classes of grids and the worst-case factors (Definitions `def:price` and `def:groups`),
Assumption `ass:level`, the constants (Definition `def:const`) and the benchmark for any batch lengths
(Definition `def:bench`). The third one adds the last definitions: the plans and Assumption `ass:plan`,
the learner `Prepare`, the learner that sees the grid up to a power, and the sub-grid. None of the three
freezes a statement. What the next ones add is in "Plan of the next pull requests" below.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:instance | definition | Incognita.BatchedBandits.unitLaws, Incognita.BatchedBandits.unitBandits, Bandits.gap, Incognita.BatchedBandits.minGap | reused from P006 and LML, except `minGap`, new (`Incognita/BatchedBandits/TwoAheadBound.lean`); $\mathcal P$ = `unitBandits α`, $\Delta_b$ = `gap ν b`, $\underline\Delta$ = `minGap ν` |
| def:kinf | definition | LMLExplore.Bandits.dInf | reused (LMLExplore), as in P006; $\mathcal K_{\inf}(Q,\mu)$ = `dInf unitLaws Q μ`, in `ℝ≥0∞` |
| def:learner | definition | Learning.Algorithm, Learning.trajMeasure, Learning.pullCount | reused (LML), as in P006 |
| def:grid | definition | Incognita.BatchedBandits.Grid, Incognita.BatchedBandits.Grid.ratio, Incognita.BatchedBandits.Grid.logEnd, Incognita.BatchedBandits.Grid.batchOf | reused from P006 |
| def:infomodel | definition | Incognita.BatchedBandits.IsBatched, Incognita.BatchedBandits.InfoModel | reused from P006 |
| def:consistent | definition | Incognita.BatchedBandits.IsConsistentAtBatchEnds | reused from P006 |
| def:algo | definition | Incognita.BatchedBandits.twoAhead, Incognita.BatchedBandits.TwoAhead.next, Incognita.BatchedBandits.TwoAhead.IsInput, Incognita.BatchedBandits.TwoAhead.leader, Incognita.BatchedBandits.TwoAhead.kinfHat, Incognita.BatchedBandits.TwoAhead.IsRejected, Incognita.BatchedBandits.TwoAhead.target, Incognita.BatchedBandits.TwoAhead.IsBelowTarget, Incognita.BatchedBandits.TwoAhead.margin, Incognita.BatchedBandits.bestSampled, Incognita.BatchedBandits.empKinf | new (`Incognita/BatchedBandits/EmpiricalArms.lean`, `TwoAhead.lean`); modelling decisions 1 to 6 |
| def:informed | definition | Incognita.BatchedBandits.ta3, Incognita.BatchedBandits.ta2, Incognita.BatchedBandits.Grid.levelThree, Incognita.BatchedBandits.Grid.levelTwo, Incognita.BatchedBandits.Grid.informedNet | new (`Incognita/BatchedBandits/TwoAheadLearners.lean`); modelling decision 7 |
| def:thinned | definition | Incognita.BatchedBandits.taThinned, Incognita.BatchedBandits.ta0, Incognita.BatchedBandits.ta0Adaptive, Incognita.BatchedBandits.lastRatio, Incognita.BatchedBandits.levelOn, Incognita.BatchedBandits.Grid.factorThin, Incognita.BatchedBandits.Grid.factorSeq, Incognita.BatchedBandits.Grid.factorPrefix, Incognita.BatchedBandits.Grid.factorStep, Incognita.BatchedBandits.Grid.factorLevel, Incognita.BatchedBandits.Grid.factorNet, Incognita.BatchedBandits.Grid.endFrom | new (`Incognita/BatchedBandits/TwoAheadLearners.lean`); modelling decisions 8 to 10 |
| def:price | definition | Incognita.BatchedBandits.gridClass, Incognita.BatchedBandits.worstFactor, Incognita.BatchedBandits.priceFactor | new (`Incognita/BatchedBandits/GridClasses.lean`); modelling decision 11 |
| def:groups | definition | Incognita.BatchedBandits.groupedGridClass, Incognita.BatchedBandits.groupPriceFactor, Incognita.BatchedBandits.Grid.IsLongEnd, Incognita.BatchedBandits.Grid.longRank, Incognita.BatchedBandits.Grid.longEnd, Incognita.BatchedBandits.Grid.groupIndex | new (`Incognita/BatchedBandits/GridClasses.lean`); modelling decisions 11 and 12 |
| thm:horizon | (next pull requests) | Incognita.BatchedBandits.SeesUpToPower | only the notion "sees up to the power $Y$", new (`Incognita/BatchedBandits/GridClasses.lean`); modelling decision 13 |
| ass:level | assumption | Incognita.BatchedBandits.TwoAhead.LevelFits | new (`Incognita/BatchedBandits/TwoAheadBound.lean`); modelling decision 14 |
| def:const | definition | Incognita.BatchedBandits.TwoAhead.series, Incognita.BatchedBandits.TwoAhead.kappaBar, Incognita.BatchedBandits.TwoAhead.zetaBar, Incognita.BatchedBandits.TwoAhead.rhoBar, Incognita.BatchedBandits.TwoAhead.leaderConst, Incognita.BatchedBandits.TwoAhead.devConst, Incognita.BatchedBandits.TwoAhead.devRate, Incognita.BatchedBandits.TwoAhead.remainder, Incognita.BatchedBandits.TwoAhead.instanceRemainder | new (`Incognita/BatchedBandits/TwoAheadBound.lean`); modelling decision 14 |
| def:bench | definition | Incognita.BatchedBandits.benchmark, Incognita.BatchedBandits.Grid.IsWindow, Incognita.BatchedBandits.Grid.windowRanks, Incognita.BatchedBandits.Grid.windowLevel, Incognita.BatchedBandits.sharingValue, Incognita.BatchedBandits.sharingSet | new (`Incognita/BatchedBandits/Benchmark.lean`); modelling decisions 15 and 16 |
| def:plan | definition | Incognita.BatchedBandits.IsPlan, Incognita.BatchedBandits.Grid.IsHurried | new (`Incognita/BatchedBandits/Plan.lean`); modelling decision 17 |
| ass:plan | assumption | Incognita.BatchedBandits.Grid.PlanFits, Incognita.BatchedBandits.Grid.fullSpeed | new (`Incognita/BatchedBandits/Plan.lean`); modelling decision 17 |
| def:prepare | definition | Incognita.BatchedBandits.prepare, Incognita.BatchedBandits.Prepare.next, Incognita.BatchedBandits.Prepare.Input, Incognita.BatchedBandits.Prepare.gridInput, Incognita.BatchedBandits.Prepare.Input.net, Incognita.BatchedBandits.Prepare.Input.hurriedNet, Incognita.BatchedBandits.Prepare.Input.reference, Incognita.BatchedBandits.Prepare.Input.played, Incognita.BatchedBandits.Prepare.Input.kinfHat, Incognita.BatchedBandits.Prepare.Input.IsRejected, Incognita.BatchedBandits.Prepare.Input.request, Incognita.BatchedBandits.Prepare.Input.missing, Incognita.BatchedBandits.Prepare.Input.IsTurn, Incognita.BatchedBandits.Prepare.Input.arm, Incognita.BatchedBandits.Prepare.Input.Follows, Incognita.BatchedBandits.LastRounds.IsBefore, Incognita.BatchedBandits.LastRounds.roundsAfter, Incognita.BatchedBandits.LastRounds.IsTurn | new (`Incognita/BatchedBandits/LastRounds.lean`, `Prepare.lean`); modelling decisions 18 to 20 |
| def:horizonlearner | definition | Incognita.BatchedBandits.prepareHorizon, Incognita.BatchedBandits.horizonNext, Incognita.BatchedBandits.horizonInput, Incognita.BatchedBandits.Grid.UsesRequests, Incognita.BatchedBandits.Grid.longIndex, Incognita.BatchedBandits.Grid.horizonPlan, Incognita.BatchedBandits.Grid.horizonTerm, Incognita.BatchedBandits.Grid.horizonSpeed, Incognita.BatchedBandits.Grid.sightBound, Incognita.BatchedBandits.Grid.LongEndLE | new (`Incognita/BatchedBandits/HorizonLearner.lean`); modelling decision 21 |
| def:subgrid | definition | Incognita.BatchedBandits.Grid.subGrid, Incognita.BatchedBandits.Grid.keptRank, Incognita.BatchedBandits.Grid.keptStep, Incognita.BatchedBandits.Grid.farRank, Incognita.BatchedBandits.Grid.criticalRank, Incognita.BatchedBandits.Grid.IsCritical, Incognita.BatchedBandits.Grid.skipWidth | new (`Incognita/BatchedBandits/SubGrid.lean`); modelling decision 22 |
| def:Q | definition | Incognita.BatchedBandits.tiltedMeasure, Incognita.BatchedBandits.logLikelihoodRatio | reused from P012 (`Incognita/BatchedBandits/TiltedMeasure.lean`), at the rank $\ell+1$; $S(\nu)$ is P012's `allLawsConstant ν` |

### Checks of the definitions

| Definition | Checks |
|---|---|
| `bestSampled` | `bestSampled_spec` (a well-sampled arm of largest mean, the first one), `bestSampled_of_forall_lt` (no well-sampled arm: all the arms), `Incognita.P014.leader_eq_bestSampled` (P012's `BSP.leader` is the case of the threshold $\lceil U_\ell/2\rceil$) |
| `empKinf` | `empKinf_eq_dInf` (it is the paper's infimum at the empirical law), `empKinf_of_one_le` ($+\infty$ at level 1), `Incognita.P014.empKinf_eq_imedKinf` (at the cutoff `n`, it is P004's `imedKinf` for rewards at most 1) |
| `TwoAhead.IsInput` | witnesses `Incognita.P014.isInput_levelThree`, `isInput_levelTwo` (for $X\ge1$), `isInput_factorLevel` (for all factors): the four learners satisfy the conditions of Definition `def:algo` |
| `TwoAhead.IsRejected`, `TwoAhead.target` | the two remarks after Definition `def:algo`: `kinfHat_pos_of_isRejected`, `target_of_kinfHat_eq_top`; exclusion `not_isRejected_leader` |
| `TwoAhead.next`, `twoAhead` | the three cases of the rule: `next_of_lt`, `next_of_exists`, `next_of_forall_not`; `isBatched_twoAhead` |
| `Grid.levelThree`, `Grid.levelTwo` | `levelThree_t` ($h_\ell=\log t_{\ell+2}$), `levelTwo_t` ($h_\ell=X\log t_{\ell+1}$) |
| `Grid.informedNet` | `Incognita.P014.informedNet_spec` (the conditions of Definition `def:algo`), `informedNet_log` (at the level $\log t$, it is `Grid.netSize 2` cut to $\lfloor B_\ell/(2K)\rfloor$) |
| `Grid.factorNet` | `factorNet_one` (for factors equal to 1, it is `Grid.netSize 2` of the thinned grid) |
| `lastRatio` | `lastRatio_eq_ratio` (on the ends of a grid, it is the growth ratio `Grid.ratio`) |
| `Grid.endFrom` | `le_endFrom`, `endFrom_eq` (for $t_k<m\le t_{k+1}$ it is $t_{k+1}$), `thinSeq_succ_succ_eq_endFrom` (the search in the recursion of P011's `Grid.thinSeq`) |
| `Grid.factorSeq`, `Grid.factorThin` | the recursion of Definition `def:thinned`: `factorSeq_one`, `factorSeq_succ`; `factorThin_eq_self` (a grid with long batches is not thinned), `isFiner_factorThin` |
| `taThinned` | `isBatched_taThinned`: batched on `g`, not only on the thinned grid |
| `gridClass` | witness `doublyExp_mem_gridClass`; exclusion `sequential_notMem_gridClass`; `gridClass_mono` |
| `groupedGridClass` | `gridClass_subset_groupedGridClass` (the paper's remark, hence a witness); `groupedGridClass_mono` |
| `Grid.longEnd`, `Grid.groupIndex` | `Grid.groupIndex_spec` ($k(\ell)\ge1$ and $r_{k(\ell)}\ge t_\ell$); `eventually_longEnd_groupIndex_add_two` (the paper's remark: on $\mathcal G_X$, $r_{k(\ell)+2}=t_{\ell+2}$ for large $\ell$) |
| `worstFactor`, `priceFactor` | `worstFactor_const`, `worstFactor_mono`, `priceFactor_mono` (non-decreasing in $X$) |
| `SeesUpToPower` | `InfoModel.seesUpToPower_one` (a learner of $\mathcal M_0$ sees up to the power 1), `SeesUpToPower.mono` |
| `minGap` | `exists_gap_eq_minGap` (attained), `minGap_le` |
| `TwoAhead.LevelFits` | witness `Incognita.P014.exists_levelFits_doublyExp`; exclusion `TwoAhead.not_levelFits_const`; `TwoAhead.LevelFits.mono` |
| `TwoAhead.series` and the constants | `TwoAhead.summable_series`, `TwoAhead.series_zero_one`, `TwoAhead.rates_pos` (the three series of the remainder converge) |
| `sharingValue` | `sharingValue_singleton` (one arm; the remark after Corollary `cor:logbatch`) |
| `Grid.IsWindow` | witnesses `Grid.isWindow_const`, `Grid.isWindow_logEnd` |
| `Grid.windowLevel` | `Grid.exists_windowLevel_eq` (the maximum is attained), `Grid.log_t_add_two_le_windowLevel` (the paper's remark), `Grid.windowLevel_eq_log_t_add_two` (long batches) |
| `benchmark` | `benchmark_of_forall_eq` (the paper's formula when only one arm is sub-optimal) |
| `IsPlan` | witnesses `Grid.isPlan_two` ($\psi_\ell=\log t_{\ell+2}$ with the full speed), `Grid.isPlan_horizon` (the sequences of Definition `def:horizonlearner`) |
| `Grid.IsHurried` | the two options after Theorem `thm:dichotomy`: `Grid.not_isHurried_two` (no end is hurried for $\psi_\ell=\log t_{\ell+2}$), `Grid.isHurried_one` (every end is, for $\psi_\ell=\log t_{\ell+1}$) |
| `Grid.PlanFits` | witnesses `Grid.planFits_two` (every grid with $B_\ell/\log t_{\ell+2}\to\infty$), `Grid.planFits_two_doublyExp`; exclusion `Grid.not_planFits_const`; `Grid.PlanFits.mono` |
| `LastRounds.IsTurn` | `IsTurn.unique` (one arm at a time), `exists_isTurn_iff` (the last $\sum_c m_c$ rounds), `card_isTurn` ($c$ is pulled $m_c$ times), `IsTurn.lt_of_isBefore` (one after the other, in the order of `IsBefore`) |
| `Prepare.Input.net`, `hurriedNet` | `mul_net_le`, `hurriedNet_le_net`, `net_eq_informedNet` (for $\gamma_\ell\psi_\ell=h_{\ell-1}^2$ it is the net of the informed learners) |
| `Prepare.Input.IsRejected`, `request` | the remarks after Definition `def:prepare`: `kinfHat_pos_of_isRejected`, `request_of_kinfHat_eq_top`; exclusion `not_isRejected_reference`; `request_le_net` |
| `Prepare.Input.arm` | `arm_of_isTurn`, `arm_of_lt` (the played arm first); exclusion `not_isTurn_played`; `sum_missing_le` (the requests take at most half of the batch, so (d) can always be followed) |
| `prepare`, `Prepare.Input.Follows` | `isBatched_prepare`; `ae_follows_prepare` (`Prepare` follows its rules from rank 1 almost surely) |
| `Grid.longIndex` | `Grid.longIndex_spec` ($r_k<t\le r_{k+1}$ for $t=n+1$) |
| `Grid.horizonPlan` | `Grid.exists_horizonPlan_eq` (the maximum is one of the $\psi^\circ_i$), `Grid.isPlan_horizon` |
| `horizonInput`, `Grid.UsesRequests`, `prepareHorizon` | `played_horizonInput` (the played arm is the reference), `Grid.UsesRequests.longEnd_lt` ($t\ge r_{k+1}/2$ when (d) is used), exclusion `Grid.not_usesRequests` ($r_{k+1}=+\infty$), `isBatched_prepareHorizon` (on every grid) |
| `Grid.subGrid` | `Grid.isFiner_subGrid`, `Grid.subGrid_t_one`, `Grid.add_skipWidth_le` ($\tilde t_{k+1}\ge\tilde t_k+\varphi(\tilde t_k)$), `Grid.subGrid_eq_self` (every end critical: every end kept) |
| `Grid.skipWidth`, `Grid.farRank` | `Grid.skipWidth_le` ($\varphi(t)\le(\log t)^2$), `Grid.farRank_eq_endFrom` (the search of the thinned grids) |

`non_vacuity` is empty in the catalogue entries: no frozen statement uses these definitions yet. The
statements pull requests that use them add the witnesses.

## Modelling decisions

1. **Rounds.** LML numbers the rounds from 0: the paper's round $t$ is the round `n = t - 1`, and the
   policy at `n` sees the history of the rounds `0, …, n - 1`. The paper's $N_c(t-1)$ is
   `pullCount' n h c` and $N_c(t_\ell)$ is `HY.count h (g.t ℓ) c`. **Levels keep the paper's rounds**:
   `lev t` is $\mathrm{lev}_t$, the level used at the round `n` is `lev (n + 1)`, and
   $h_\ell$ = `lev (g.t ℓ)`. The paper's round $t$ is in batch `g.batchOf (t - 1)`.
2. **Order of the arms.** "An order of the arms is fixed" is an equivalence `e : Fin K ≃ α`, an
   explicit argument of the learners, as for P000's `hy`. "The first arm" is the first in this order.
3. **Inputs.** `TwoAhead` is defined for all `lev : ℕ → ℝ` and `U : ℕ → ℕ`; the paper's conditions are
   the structure `TwoAhead.IsInput g lev U`, a hypothesis of the lemmas on the algorithm.
4. **Empirical laws.** The quantities at $t_\ell$ are P000's `HY.count`, `HY.pseudoMean 0` and
   `HY.pseudoKinf 0` (no pseudo-observation). `HY.pseudoKinf` is a supremum over dual parameters; it
   is the paper's infimum below level 1 only. `empKinf` is `HY.pseudoKinf 0` below level 1 and
   $+\infty$ from level 1 on, and `empKinf_eq_dInf` proves that it is `dInf unitLaws` at the
   empirical law for rewards in $[0,1]$, a positive count and a level $\mu\ge0$. The closest notion
   is P004's `Incognita.StochasticBandits.imedKinf`, the divergence in the index of IMED: also a dual
   supremum below level 1 and $+\infty$ from level 1 on, but of the whole history. `empKinf` adds the
   cutoff `r`, which `TwoAhead` needs ($t_\ell$, not the current round); at the cutoff `n` the two are
   equal for rewards at most 1, at every level (`Incognita.P014.empKinf_eq_imedKinf`).
5. **Candidates.** If no arm has $U_\ell$ pulls, the leader is the best empirical mean of *all* the
   arms (`bestSampled`), as in the paper. P012's `BSP.leader` and P000's `HY.reference` are the same
   notion with a threshold built in (half of a net size) and, for the second, LML's `argmax` instead
   of the first maximiser; `bestSampled` takes the cutoff and the threshold as arguments. `BSP.leader`
   is `bestSampled` at the cutoff $t_\ell$ and the threshold $\lceil U_\ell/2\rceil$
   (`Incognita.P014.leader_eq_bestSampled`); with `BSP.pseudoMean_leader_eq_reference`, at the net
   sizes of BSP this arm has the empirical mean of `HY.reference 0`.
6. **Rejection and targets.** $N_c\,\hat K_\ell(c)\ge h_\ell$ is an inequality in `ℝ≥0∞`. In the target,
   the quotient uses `toReal`: it is $0$ if $\hat K_\ell(c)=+\infty$, the paper's convention, and a
   rejected arm has $\hat K_\ell(c)>0$.
7. **Informed learners.** The learner for imposed grids of the paper is the family
   `fun g ↦ ta3 e g`. $\lfloor B_{\ell+1}/(2K)\rfloor$ is the division of natural numbers. $X\ge1$ is
   a hypothesis of the statements, not of the definition of `ta2`. The closest notion to the nets
   `Grid.informedNet` is P000's `Grid.netSize`, the net of HY and BSP: `netSize 2` is $U_1=1$ and
   $U_{\ell+1}=\lceil(\log t_\ell)^2\rceil$, with no level as argument and no cut to the batch length.
   At the level $\log t$, `informedNet` is this net with the cut (`Grid.informedNet_log`).
8. **Factors.** $y_k$, a function of $s_1,\dots,s_k$, is `y k : (Fin k → ℕ) → ℝ`, whose argument `i`
   is $s_{i+1}$. $y_k\ge1$ is not required by the definition (`isInput_factorLevel` holds without it).
   The factor `lastRatio` of `ta0Adaptive` is the growth ratio $x_k$ of P006, `Grid.ratio`, on the
   ends of a grid (`lastRatio_eq_ratio`); applied to `g.factorThin lastRatio hK`, this says that the
   factors of $\mathsf{TA}_0$ are the ratios of its own thinned grid. It is a separate definition
   because a factor must be a function of the finite sequence $(s_1,\dots,s_k)$: the thinned grid is
   still being built when the factor is read.
9. **The thinned grid, the levels and the nets are defined together** in the paper. In Lean the level
   is first a function of an arbitrary sequence of ends (`levelOn y s k t`), then the ends are defined
   by recursion on finite prefixes (`factorPrefix`), and `factorSeq_succ` is the paper's recursion
   with the level of the full sequence. P011's thinned grid `Grid.thinSeq` has the same search: each
   step of `factorSeq` and of `thinSeq` is `Grid.endFrom` of a lower bound, $s_k+2KU_{k+1}$ for the
   first (`factorSeq_succ`) and $\lceil\tilde t_k^{\,y}\rceil$ for the second
   (`thinSeq_succ_succ_eq_endFrom`). The exponent of `thinSeq` is constant and it has no levels,
   whereas the factors and the levels of `factorSeq` depend on the past ends. The nets
   `Grid.factorNet` are $\lceil\mathrm{lev}_{s_k}^2\rceil$ where P000's `Grid.netSize 2` is
   $\lceil(\log t_\ell)^2\rceil$; if all the factors are 1, they are `netSize 2` of the thinned grid
   (`Grid.factorNet_one`).
10. **Levels before $s_1$.** The paper defines $\mathrm{lev}_t$ for $t\ge s_1$. In Lean, for $t<s_1$, it is
    the level at $s_1$; no statement reads it, since `TwoAhead` uses its levels from the round
    $s_1+1$ on.
11. **Upper limits and suprema.** $\limsup_\ell x_\ell\le X$ is taken in `EReal`, where it is $+\infty$ for
    unbounded ratios. The factors $\varrho$ and $\varrho^\circ$ are in `ℝ≥0∞`, since they may be infinite
    (Corollary `cor:three`); the real sequence inside is nonnegative, so `ENNReal.ofReal` changes
    nothing. The factors are defined for every family of learners; the consistency on the class,
    which the paper puts in the definition, is a hypothesis of the statements.
12. **The ends $r_k$.** They are numbered from 1 with `Nat.nth` on the ranks. If there are fewer than $k$
    of them, `longRank g k` and `longEnd g k` are 0; the class $\mathcal G^\circ_X$ asks for infinitely many.
    $r_k^+$ is `g.t (g.longRank k + 1)`.
13. **Seeing up to a power.** "The same ends in $[1,t^Y]$" compares the sets of ends, not their ranks. That
    each $\pi^g$ is batched on $g$, a part of "learner for imposed grids", is a field of the structure.
14. **Assumption `ass:level` and the constants** take numbers as arguments: the smallest gap
    $\underline\Delta$, the best mean, $\mathcal K_a$. `TwoAhead.instanceRemainder ν a X` is $\mathcal R(\nu,a,X)$.
    $X\ge1$, $i_0\ge1$ and `TwoAhead.IsInput` are separate hypotheses of the statements.
15. **One linear program for three nodes.** $\Gamma_\ell(\vartheta)$, $v(\nu)$ of Corollary `cor:logbatch` and $F(n,m)$ of
    Lemma `lem:sharing` are the minimum of $\sum_a w_a\kappa_a$ under $\kappa\ge lo$ and
    $\sum_a\max(m_i(a)-\kappa_a,0)\le D_i$: this is `sharingValue`, with one constraint for the last two. A
    minimum is written as an infimum in `ℝ`, which is 0 if no $\kappa$ satisfies the constraints. That the
    minimum of $\Gamma_\ell$ is attained is a claim of Lemma `lem:bench`, to be frozen with it.
16. **$\beta_\ell(\vartheta)$** is a supremum in `ℝ` over a finite set, not empty when $\vartheta_{\ell+1}\ge0$, hence a
    maximum (`Grid.exists_windowLevel_eq`).
17. **Plans.** `IsPlan ψ γ` does not mention the grid, since the conditions of Definition `def:plan` do not
    depend on it. The sequences are monotone on the ranks $\ell\ge1$ only. In `Grid.PlanFits`, $k_0\ge1$
    and `IsPlan` are separate hypotheses.
18. **Inputs of the rules (a)-(d).** They take a structure `Prepare.Input`: the ends as a sequence
    `ℕ → ℕ`, the plan, the set of ranks treated as hurried, and $k_0$. `Prepare` on $g$ uses
    `Prepare.gridInput g ψ γ k₀`; the learner of Definition `def:horizonlearner` uses the ends $r_k$,
    which are not a grid when there are finitely many of them, and the empty set of hurried ranks.
19. **The last rounds.** Rule (d) fixes the arm of each round. With $r=t_{\ell+1}-n$ rounds left at the
    round `n`, this one included, the arm $c$ is pulled when $r$ is in $(A_c, A_c+m_c]$, where $m_c$ is
    the number of pulls of $c$ and $A_c$ the number of pulls of the arms after $c$ in the order
    "decreasing empirical mean, then `e`". If no arm is concerned, the played arm is pulled. The pulls
    always fit in the batch (`Prepare.Input.sum_missing_le`), so this is the only reading.
20. **Following `Prepare` from a rank** is a condition on a trajectory (`Prepare.Input.Follows`); a
    statement on a learner asks for it almost surely. The first clause is "every arm has at least one
    pull at $t_{k_0}$".
21. **The learner that sees up to a power.** $r_j=+\infty$ is `g.longEnd j = 0`, and `Grid.LongEndLE` is
    false then. If there is no $r_1$, the arms are pulled in turn forever. $Y>1$, $Z>1$ are hypotheses of
    the statements.
22. **The sub-grid** is built by recursion on the ranks in $g$ of the kept ends, with `sInf` for "the
    smallest". The existence of $u'$ is a condition of `Grid.keptStep`, since `sInf ∅ = 0`. The conditions
    on $g$ (bounded ratios) and on $\vartheta$ are hypotheses of the statements.

## Back-translations

No statement is frozen yet. The definitions, read back from Lean alone:

- `TwoAhead.next e g lev U n h`: if `n < t_1`, the arm of index `n mod K`. Otherwise let `ℓ` be the
  number of ends that are at most `n` (at least 1), `b` the arm of largest empirical mean on the
  rounds `< t_ℓ` among the arms pulled at least `U ℓ` times there (among all the arms if there is
  none), `m` this mean, and for each arm `c`, `K(c)` the divergence of its empirical law at the level
  `m`. The arm pulled is the first arm `c ≠ b` that was pulled, in the rounds `< n`, fewer times than
  its target; the target is `U (ℓ+1)` if `N_c K(c) < lev t_ℓ`, and otherwise the minimum of
  `U (ℓ+1)` and `⌈(1 + (lev t_ℓ)^(-1/3)) lev (n+1) / K(c)⌉ + 2`. If there is no such arm, it is `b`.
- `ta3 e g`: this rule with `lev t = log t_{j+2}` for `t_{j-1} < t ≤ t_j`, `U 1 = 1` and
  `U (ℓ+1) = max 1 (min ⌈(log t_{ℓ+2})²⌉ ⌊(t_{ℓ+1} - t_ℓ)/(2K)⌋)`. `ta2 e X g`: the same with
  `lev t = X log t_{j+1}` and the net computed from it.
- `taThinned e y g`: this rule on the grid `s` with `s_1 = t_1`, `s_{k+1}` the first end of `g` that
  is at least `s_k + 2K⌈(lev s_k)²⌉`, with `U (k+1) = ⌈(lev s_k)²⌉` and, for `s_k < t ≤ s_{k+1}`,
  `k ≥ 1`, `lev t` the largest of `1` and `y_j(s_1, …, s_j)² log min(t, s_{j+1})`, `1 ≤ j ≤ k`;
  `lev s_1 = max 1 (y_1(s_1)² log s_1)`. `ta0 e X`: all the factors are `X`. `ta0Adaptive e`:
  `y_1 = 1` and `y_k = log s_k / log s_{k-1}`.
- `priceFactor π ν a X`: the supremum, over the grids `g` with `limsup x_ℓ ≤ X` and
  `(t_ℓ - t_{ℓ-1}) / log t_ℓ → ∞`, of the upper limit of `𝒦_a E[N_a(t_ℓ)] / log t_{ℓ+2}`, the
  expectation being under `π g` run on the bandit `ν`.
- `groupPriceFactor π ν a X`: the same over the grids with `limsup x_ℓ ≤ X`, infinitely many ends
  `r_k` (those with `t_{ℓ+1} - t_ℓ > log t_ℓ`), `(r_k⁺ - r_k) / log r_k → ∞` and
  `(r_{k+1} - r_k⁺) / log r_k⁺ → 0`, with `log r_{k(ℓ)+2}` in the denominator, `k(ℓ)` being the least
  `k ≥ 1` with `r_k ≥ t_ℓ`.
- `TwoAhead.LevelFits g lev U Δ X i₀`: for every `ℓ ≥ i₀`, `h_{ℓ+1} ≤ X h_ℓ`,
  `h_ℓ ≥ (1 - Δ/8) log t_{ℓ+2}`, `U_{ℓ+1} ≥ 7 h_{ℓ+1} / Δ²`, `2 K U_{ℓ+1} ≤ t_{ℓ+1} - t_ℓ`, and
  `lev t_{ℓ+1} ≤ (1 + 2 / U_{ℓ+1}) lev v` for `t_ℓ < v ≤ t_{ℓ+1}` with `v + K U_{ℓ+1} ≥ t_{ℓ+1}`.
- `benchmark g ν θ ℓ`: the infimum of `∑ Δ_a κ_a` over the arms with `Δ_a > 0`, for `κ_a ≥ 0` with
  `∑ max(β_j / 𝒦_a - κ_a, 0) ≤ t_j - t_ℓ` for every `j ≥ ℓ`; `β_j` is the largest `log t_{q+1}` with
  `q ≥ j + 1` and `t_q ≤ t_{j+1} + θ_{j+1} log t_{j+1}`.
- `Grid.PlanFits g ψ γ k₀`: for every `ℓ ≥ k₀`, `ψ_ℓ ≥ log t_{ℓ+1}` and
  `γ_ℓ ≤ 1 + log t_{max(ℓ-2,1)}`; `(t_ℓ - t_{ℓ-1}) / ψ_ℓ → ∞`; `γ_ℓ → ∞`.
- `prepare e g ψ γ`: at a round `n < t_1`, the arm of index `n mod K`. For `t_ℓ ≤ n < t_{ℓ+1}`,
  `ℓ ≥ 1`: let `V_1 = 1` and `V_j = max 1 (min ⌈γ_j ψ_j⌉ ⌊(t_j - t_{j-1})/(2K)⌋)`. The reference is the
  arm of largest empirical mean on the rounds `< t_ℓ` among the arms with at least `V_ℓ` pulls there
  (among all the arms if there is none). The played arm is the reference if `ℓ = 1` or
  `ψ_{ℓ-1} ≥ log t_{ℓ+1}`, and otherwise the arm of largest empirical mean. An arm `c` other than the
  reference is rejected if `N_c q_c ≥ ψ_ℓ`, `q_c` being the divergence of its empirical law at the mean
  of the reference. An arm that is not rejected requests `V_{ℓ+1}`; a rejected arm requests
  `min V_{ℓ+1} ⌈(1 + ψ_ℓ^(-1/3)) ψ_{ℓ+1} / q_c⌉`, and at least
  `min V_{ℓ+1} ⌈γ_{ℓ+1} log t_{ℓ+2}⌉` if `ψ_ℓ < log t_{ℓ+2}`. Each arm other than the played arm is
  pulled as many times as its request exceeds its count at `t_ℓ`; these pulls are the last ones of the
  batch, arm after arm by decreasing empirical mean, the first arms first in case of ties. The played
  arm is pulled at the other rounds.
- `Prepare.Input.Follows (gridInput g ψ γ k₀) e ω`: in `ω`, every arm is pulled before `t_{k₀}`, and at
  every round of the batches `ℓ + 1`, `ℓ ≥ k₀`, the arm is the one above, with `ℓ = k₀` in the place of
  `ℓ = 1` in the rule of the played arm.
- `prepareHorizon e Y Z g`: with `r_1 < r_2 < …` the ends with `t_{ℓ+1} - t_ℓ > log t_ℓ`, and `k` the
  number of them that are at most `n`: the arm of index `n mod K` if `k = 0`. Otherwise the rule above
  on the ends `r`, without hurried ends, if `r_{k+1}` exists, `r_{k+1} ≤ (n+1)^Y / 2` and
  `n + 1 > r_{k+1} - (r_{k+1} - r_k)/2`; and the reference in the other cases. Here
  `γ_k = 1 + log r_{max(k-2,1)}`, and `ψ_k` is the largest, for `1 ≤ i ≤ k`, of `log r_{i+2}` if
  `r_{i+2} ≤ T_i = (r_i/2)^Y / 2`, else `Z log r_{i+1}` if `r_{i+1} ≤ T_i`, else `Z² log r_i`.
- `Grid.subGrid g θ`: the grid with first end `t_1`, where the end after `t_m` is found so: `u` is the
  first end after `t_m` with `u ≥ t_m + φ(t_m)`; `u'` is the first end from `u` on, `u` included, with
  `t_{j+1} ≥ t_j + φ(t_j)`; the next end is `u'` if it exists and `u' ≤ u + 2 φ(u)`, and `u`
  otherwise. `φ(t) = (log t / 5) min(log t, θ_ℓ)`, `ℓ` being the least rank with `2 t_ℓ ≥ t`.

## Plan of the next pull requests

All the definitions are in the library, except the grid of `cor:logbatch`, which comes with its statement.

1. `thm:short`, `cor:critical`, `thm:dichotomy`, `cor:infinite`, `cor:liminf`, `lem:change`,
   `lem:typical`;
2. `lem:bench`, `thm:allgrids`, `cor:logbatch`, `lem:subgrid`;
3. `thm:main`, `thm:conv`, `thm:price`, `thm:adapt`, `cor:three`, `thm:groups`, `thm:units`,
   `thm:horizon`, `lem:member`;
4. `thm:explicit`, `cor:uniform` and the lemmas on `TwoAhead`: `lem:service`, `lem:leader`,
   `lem:decomp`, `lem:targets`, `lem:tail`, `lem:kdev`, `lem:asym`, `lem:informed`, `lem:thinned`;
5. the lemmas on `Prepare` (`lem:prep-service`, `lem:prep-leader`, `lem:prep-counts`,
   `lem:prep-bad`, `lem:prep-path`), `lem:sharing` and `lem:sees`.

Shapes already chosen for them: `liminf u ≥ L` is `∀ c < L, ∀ᶠ ℓ in atTop, c < u ℓ` and `limsup u ≤ L`
is `∀ c > L, ∀ᶠ ℓ in atTop, u ℓ < c`, as in P000, P011 and P012; the `limsup` that enter a supremum
over grids are taken in `EReal` or `ℝ≥0∞`; the sub-grid $(r_k)$ of `thm:groups` is a grid `r` with
`g.IsFiner r`; a learner that follows `Prepare` from a
rank $k_0$ is one with `∀ᵐ ω, (Prepare.gridInput g ψ γ k₀).Follows e ω` under each bandit.

## Open problems

None so far: no node defined in the three first pull requests was found ambiguous or false.
