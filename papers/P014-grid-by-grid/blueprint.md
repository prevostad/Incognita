# Blueprint of P014-grid-by-grid

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has 38 results to freeze (theorems, corollaries and lemmas, cited results excepted), the
lemmas of its appendices included. They are frozen over several statements pull requests (AGENTS.md
§6.1, at most about 800 lines of Lean each). The first one (this table's first version) adds the
learners: the algorithm `TwoAhead` (Definition `def:algo`), the informed learners (Definition
`def:informed`) and the uninformed learners (Definition `def:thinned`), with their checks. It freezes
no statement. What the next ones add is in "Plan of the next pull requests" below.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:instance | definition | Incognita.BatchedBandits.unitLaws, Incognita.BatchedBandits.unitBandits, Bandits.gap | reused from P006 and LML; $\mathcal P$ = `unitBandits α`, $\Delta_b$ = `gap ν b` |
| def:kinf | definition | LMLExplore.Bandits.dInf | reused (LMLExplore), as in P006; $\mathcal K_{\inf}(Q,\mu)$ = `dInf unitLaws Q μ`, in `ℝ≥0∞` |
| def:learner | definition | Learning.Algorithm, Learning.trajMeasure, Learning.pullCount | reused (LML), as in P006 |
| def:grid | definition | Incognita.BatchedBandits.Grid, Incognita.BatchedBandits.Grid.ratio, Incognita.BatchedBandits.Grid.logEnd, Incognita.BatchedBandits.Grid.batchOf | reused from P006 |
| def:infomodel | definition | Incognita.BatchedBandits.IsBatched, Incognita.BatchedBandits.InfoModel | reused from P006 |
| def:consistent | definition | Incognita.BatchedBandits.IsConsistentAtBatchEnds | reused from P006 |
| def:algo | definition | Incognita.BatchedBandits.twoAhead, Incognita.BatchedBandits.TwoAhead.next, Incognita.BatchedBandits.TwoAhead.IsInput, Incognita.BatchedBandits.TwoAhead.leader, Incognita.BatchedBandits.TwoAhead.kinfHat, Incognita.BatchedBandits.TwoAhead.IsRejected, Incognita.BatchedBandits.TwoAhead.target, Incognita.BatchedBandits.TwoAhead.IsBelowTarget, Incognita.BatchedBandits.TwoAhead.margin, Incognita.BatchedBandits.bestSampled, Incognita.BatchedBandits.empKinf | new (`Incognita/BatchedBandits/EmpiricalArms.lean`, `TwoAhead.lean`); modelling decisions 1 to 6 |
| def:informed | definition | Incognita.BatchedBandits.ta3, Incognita.BatchedBandits.ta2, Incognita.BatchedBandits.Grid.levelThree, Incognita.BatchedBandits.Grid.levelTwo, Incognita.BatchedBandits.Grid.informedNet | new (`Incognita/BatchedBandits/TwoAheadLearners.lean`); modelling decision 7 |
| def:thinned | definition | Incognita.BatchedBandits.taThinned, Incognita.BatchedBandits.ta0, Incognita.BatchedBandits.ta0Adaptive, Incognita.BatchedBandits.lastRatio, Incognita.BatchedBandits.levelOn, Incognita.BatchedBandits.Grid.factorThin, Incognita.BatchedBandits.Grid.factorSeq, Incognita.BatchedBandits.Grid.factorPrefix, Incognita.BatchedBandits.Grid.factorStep, Incognita.BatchedBandits.Grid.factorLevel, Incognita.BatchedBandits.Grid.factorNet, Incognita.BatchedBandits.Grid.endFrom | new (`Incognita/BatchedBandits/TwoAheadLearners.lean`); modelling decisions 8 to 10 |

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

## Plan of the next pull requests

Drafts of the next definitions, which compile and have no `sorry`, are in `Exploration/P014/`
(outside the library, to be moved to `Incognita/BatchedBandits/` with `git mv`):

- `GridClasses.lean`: Definitions `def:price` (`gridClass`, `worstFactor`, `priceFactor`) and
  `def:groups` (`Grid.longEnd`, `Grid.groupIndex`, `groupedGridClass`, `groupPriceFactor`), and the
  learners that see up to a power of the current end (`SeesUpToPower`), with checks;
- `TwoAheadBound.lean`: Assumption `ass:level` (`TwoAhead.LevelFits`) and Definition `def:const`;
- `LevelFitsCheck.lean`: the witness that Assumption `ass:level` holds on the doubly exponential grid.

Order:

1. these definitions, and the remaining ones: `def:plan`, `ass:plan`, `def:prepare`,
   `def:horizonlearner`, `def:bench`, `def:subgrid`, `def:Q` (the last one with the existing
   `tiltedMeasure`);
2. `thm:short`, `cor:critical`, `thm:dichotomy`, `cor:infinite`, `cor:liminf`, `lem:change`,
   `lem:typical`;
3. `lem:bench`, `thm:allgrids`, `cor:logbatch`, `lem:subgrid`;
4. `thm:main`, `thm:conv`, `thm:price`, `thm:adapt`, `cor:three`, `thm:groups`, `thm:units`,
   `thm:horizon`, `lem:member`;
5. `thm:explicit`, `cor:uniform` and the lemmas on `TwoAhead`: `lem:service`, `lem:leader`,
   `lem:decomp`, `lem:targets`, `lem:tail`, `lem:kdev`, `lem:asym`, `lem:informed`, `lem:thinned`;
6. the lemmas on `Prepare` (`lem:prep-service`, `lem:prep-leader`, `lem:prep-counts`,
   `lem:prep-bad`, `lem:prep-path`), `lem:sharing` and `lem:sees`.

Shapes already chosen for them: `liminf u ≥ L` is `∀ c < L, ∀ᶠ ℓ in atTop, c < u ℓ` and `limsup u ≤ L`
is `∀ c > L, ∀ᶠ ℓ in atTop, u ℓ < c`, as in P000, P011 and P012; the `limsup` that enter a supremum
over grids are taken in `EReal` or `ℝ≥0∞`; the sub-grid $(r_k)$ of `thm:groups` is a grid `r` with
`g.IsFiner r`; $S(\nu)$ is P012's `allLawsConstant ν`; the learner `Prepare` followed from a rank
$k_0$ is a condition on a run (every arm pulled at $t_{k_0}$, then the arm of the rule at each round).

## Open problems

None so far: no node of Definitions `def:algo`, `def:informed` and `def:thinned` was found ambiguous
or false.
