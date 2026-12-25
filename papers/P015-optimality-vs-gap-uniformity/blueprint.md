# Blueprint of P015-optimality-vs-gap-uniformity

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has 29 results to freeze (theorems, corollaries, propositions and lemmas, cited results excepted),
the lemmas of its appendices included. They do not fit in one statements pull request (AGENTS.md §6.1, at
most about 800 lines of Lean each). The first one adds all the definitions, with their checks, and
freezes nothing. The next ones are described in "Plan of the next pull requests".

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:family | definition | MeasureTheory.Measure.expFamily, MeasureTheory.Measure.natParam, MeasureTheory.Measure.expFamilyMeans, MeasureTheory.Measure.expFamilyDiv | reused (LMLExplore), with the statistic `id`; modelling decision 1 |
| def:instance | definition | Incognita.BatchedBandits.meanBandit, Incognita.BatchedBandits.meanClass, Bandits.gap | new (`Incognita/BatchedBandits/MeanBandit.lean`), over P009's `expFamilyBandit`; `gap` is reused (LML); modelling decision 2 |
| def:learner | definition | Learning.Algorithm, Learning.trajMeasure, Learning.pullCount, Bandits.regret | reused (LML), as in P006 |
| def:grid | definition | Incognita.BatchedBandits.Grid, Incognita.BatchedBandits.Grid.ratio, Incognita.BatchedBandits.Grid.logEnd, Incognita.BatchedBandits.Grid.batchOf | reused from P006; "a grid of $\mathcal G_x$" is `Tendsto g.ratio atTop (𝓝 x)` |
| def:infomodel | definition | Incognita.BatchedBandits.IsBatched, Incognita.BatchedBandits.InfoModel | reused from P006; $\mathcal M_0$ is `InfoModel 0` |
| def:uniform | definition | Incognita.BatchedBandits.IsConsistentAtBatchEnds, Incognita.BatchedBandits.IsGapUniform | (a) reused from P006; (b) new (`Incognita/BatchedBandits/GapUniform.lean`); modelling decision 3 |
| def:costs | definition | Incognita.BatchedBandits.tiltCost, Incognita.BatchedBandits.pathCost | new (`Incognita/BatchedBandits/MeanBandit.lean`); modelling decision 4 |
| def:tilt | definition | Incognita.BatchedBandits.batchTiltedMeans, Learning.Environment.banditSeq | new (`Incognita/BatchedBandits/MeanBandit.lean`), used with LML's `Environment.banditSeq`; modelling decision 5 |
| ass:key | assumption | - | hypotheses of the statements that use it; no definition |
| def:nap | definition | Incognita.BatchedBandits.nap, Incognita.BatchedBandits.NAP.next, Incognita.BatchedBandits.NAP.IsBelowTarget, Incognita.BatchedBandits.NAP.target, Incognita.BatchedBandits.NAP.net, Incognita.BatchedBandits.NAP.plan, Incognita.BatchedBandits.NAP.planNum, Incognita.BatchedBandits.NAP.planDen, Incognita.BatchedBandits.NAP.planCap, Incognita.BatchedBandits.NAP.budget, Incognita.BatchedBandits.NAP.separation, Incognita.BatchedBandits.NAP.evidence, Incognita.BatchedBandits.NAP.effSize, Incognita.BatchedBandits.NAP.dispersion, Incognita.BatchedBandits.NAP.leader, Incognita.BatchedBandits.NAP.batchMean, Incognita.BatchedBandits.NAP.batchCount, Incognita.BatchedBandits.NAP.batchInd, Incognita.BatchedBandits.NAP.roundPow | new (`Incognita/BatchedBandits/NAP.lean`); modelling decisions 6 to 9 |
| def:schedule | definition | Incognita.BatchedBandits.nap | the same learner, with sequences of parameters; modelling decision 6 |
| ass:schedule | assumption | Incognita.BatchedBandits.NAP.IsSchedule | new (`Incognita/BatchedBandits/NAPSchedule.lean`): the conditions on the sequences; the other ones are hypotheses of the statements |
| def:rank-constants | definition | Incognita.BatchedBandits.NAP.driftRate, Incognita.BatchedBandits.NAP.ceiling, Incognita.BatchedBandits.NAP.net, Incognita.BatchedBandits.NAP.plan | $\gamma$ and $R_\ell$ are new (`Incognita/BatchedBandits/NAPSchedule.lean`); $\kappa=1+\omega/4$ is written out; the two nets and the two plans are `net` and `plan` at the parameters of `target` |
| def:noise | definition | Incognita.BatchedBandits.NAP.information | new (`Incognita/BatchedBandits/NAP.lean`); $D_\ell(u)$; the noise $Z_\ell$ is its value at the means of the instance |
| def:capped | definition | Incognita.BatchedBandits.NAP.IsPlanCapped | new (`Incognita/BatchedBandits/NAPSchedule.lean`); modelling decision 10 |
| def:poor | definition | - | one inequality, written out in the two statements that use it |
| ass:gap | assumption | - | hypotheses of the statements that use it; no definition |
| def:recursion | definition | Incognita.BatchedBandits.NAP.recMap, Incognita.BatchedBandits.NAP.recPoint | new (`Incognita/BatchedBandits/NAPSchedule.lean`); modelling decision 11 |
| def:calm | definition | - | $z_\ell$ and "$\eta$-calm" are one expression and one inequality, written out in `lem:path`, their only use |

### Checks of the definitions

| Definition | Checks |
|---|---|
| `meanBandit` | `integral_id_meanBandit` (the mean of $c$ is $\mu_c$), `gap_meanBandit` ($\Delta_c=\mu_\star-\mu_c$), `meanBandit_gaussianReal` (the Gaussian case is LMLExplore's `gaussianBandit μ 1`), `isMarkovKernel_meanBandit` |
| `meanClass` | `meanClass_eq_expFamilyClass` (P009's class, at the natural parameters of the means); witness `meanBandit_mem_meanClass` |
| `tiltCost`, `pathCost` | `tiltCost_pos` (the remark after Definition `def:costs`), `tiltCost_gaussianReal` |
| `batchTiltedMeans` | the three lines of Definition `def:tilt`: `batchTiltedMeans_of_lt`, `batchTiltedMeans_of_batchOf_eq`, `batchTiltedMeans_of_le`; the law $\mathbb Q_\ell$: `trajMeasure_batchTiltedMeans_iSup` (for $\rho=\mu_\star$ it is P012's `tiltedMeasure` at the index $\ell+1$) |
| `IsGapUniform` | `IsGapUniform.isConsistentAtBatchEnds` (the remark after Definition `def:uniform`); witness `isGapUniform_const`; exclusion `not_isGapUniform_const`; `IsGapUniform.mono_degree` |
| `NAP.batchCount`, `NAP.batchMean` | `NAP.batchCount_eq_sub` (difference of the counts at the two ends), `NAP.batchMean_one` |
| `NAP.dispersion` | `NAP.dispersion_one` (no dispersion after one batch) |
| `NAP.leader` | `NAP.leader_eq_bestSampled` (P014's `bestSampled` for the net size 0, hence also `TwoAhead.leader` with the nets 0) |
| `NAP.net` | `NAP.natCast_lt_net_iff` (the paper's comparison with the index of IMED) |
| `NAP.plan` | `NAP.plan_equation` (the equation after (`eq:plan`)), `NAP.plan_of_budget_nonpos` ($0/0=0$), `NAP.plan_of_separation_le` ($c/0=\infty$) |
| `NAP.roundPow` | `NAP.roundPow_le_iff` (it is the smallest power of 2 that is at least $t$) |
| `NAP.next` | the three cases of Algorithm `alg:nap`: `NAP.next_of_lt`, `NAP.next_of_exists`, `NAP.next_of_forall_not` |
| `nap` | `isBatched_nap`, `infoModel_nap` (the two sentences of Definitions `def:nap` and `def:schedule` on the information model), `nap_policy` |
| `NAP.IsSchedule` | witness `NAP.isSchedule_const` (the hypotheses of Theorem `thm:upper`); exclusion `NAP.not_isSchedule_const`; `NAP.IsSchedule.mul_le` |
| `NAP.ceiling` | `NAP.net_two_mul_t_succ` (the first formula of the proof of Lemma `lem:net`) |
| `NAP.IsPlanCapped` | `NAP.IsPlanCapped.plan_eq`, `NAP.plan_eq_of_not_isPlanCapped` |
| `NAP.recMap`, `NAP.recPoint` | `NAP.recMap_recPoint` ($z^\star$ is a fixed point of $F$) |

`non_vacuity` is empty in the catalogue entries: no frozen statement uses the definitions yet. The pull
requests that freeze the statements fill it.

## Modelling decisions

1. **The family.** The paper's $\nu_\circ$ is a measure `ρ` on `ℝ`, the law of mean $m$ is
   `ρ.expFamily id (ρ.natParam id m)`, $\psi'(\Theta)$ is `ρ.expFamilyMeans id` and
   $\mathrm{kl}(m,m')$ is the real `ρ.expFamilyDiv id m m'`, equal to `klDiv` of the two laws
   (LMLExplore's `Measure.klDiv_expFamily_natParam`). LMLExplore takes for $\Theta$ the interior of all
   the natural parameters, where the paper takes any open interval on which $\psi''>0$: this loses nothing,
   since the paper's interval is contained in that interior and the laws are the same. The
   condition $\psi''>0$ is not a hypothesis: it follows from the existence of two distinct means
   (`Measure.not_ae_eq_const_of_mem_expFamilyMeans`). The set $\mathcal J$ is `Set.Icc j₀ j₁` with
   `j₀ < j₁` and `Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id`. The Gaussian case is `ρ = gaussianReal 0 1`
   and $\mathcal J=$ `Set.Icc 0 1`.
2. **Instances by their means.** The paper indexes the instances by the vector of means, P009 by the
   natural parameters. `meanBandit ρ μ` is P009's `expFamilyBandit` at `ρ.natParam id (μ c)`, so that the
   statements read as in the paper and P009's results apply. $\mu^{(m)}$ is `Function.update μ a m`.
   In the Gaussian statements the instance can be written `gaussianBandit μ 1` (`meanBandit_gaussianReal`).
3. **Uniformity.** `IsGapUniform alg g E β` is stated for a class `E` of kernels, as
   `IsConsistentAtBatchEnds`; the paper's class is `meanClass ρ J`. The constant is chosen after the exponent
   and before the instance, the arm and the batch. `gap ν c ^ (-2 * β)` is a real power, used for a positive
   gap only. The learner is not asked to be batched: this is a hypothesis of the statements.
4. **Costs of a path.** $\mathsf A(\xi)$ is $\mathsf B(\mu_a,\xi)$, so there is one function
   `tiltCost ρ β M r ξ`, with $M=\mu_\star$. `pathCost` takes the actions of a run as an argument
   (`IT.action` for the canonical process).
5. **Laws with a mean that changes with the round.** P012's `tiltedMeasure` has two stages and laws given as
   arms of a kernel; $\mathbb Q_\ell$ has three stages, and Lemma `lem:llr` compares two arbitrary sequences
   of means. Both are laws `trajMeasure alg (Environment.banditSeq ν)` of LML, with
   `ν n = meanBandit ρ (Function.update μ a (r n))`. `batchTiltedMeans` gives the means for
   $\mathbb Q_\ell$; no new measure is defined. When the mean of the tilted batch is $\mu_\star$ the last two
   stages are the same, and the law is `tiltedMeasure` (`trajMeasure_batchTiltedMeans_iSup`).
6. **One learner for NAP and scheduled NAP.** `nap e g β ω` takes two sequences, and the pair
   `(β ℓ, ω ℓ)` is used at $t_\ell$. `NAP(b, w)` is the case of constant sequences. For
   sequences that do not depend on the grid, the family is in $\mathcal M_0$ (`infoModel_nap`); a sequence chosen
   from the grid gives a batched learner (`isBatched_nap`). `β 0` and `ω 0` are not used. The conditions
   $\beta>1$ and $\omega\in(0,1]$ are hypotheses of the statements.
7. **Orders and rounds.** The fixed order of the arms is an equivalence `e : Fin K ≃ α`, so $K$ is the
   number of arms; it is used for the first batch, for the ties of the leader and for "the first such arm".
   The paper's round $t$ is the round $n=t-1$ of LML: `roundPow n` is the smallest power of 2 that is
   at least $n+1$, and $N_a(t-1)$ is `pullCount' n h a`.
8. **Statistics at a batch end.** They are functions of the history `h` of the rounds `< n`, with a cutoff at
   $t_\ell$, as for HY and TwoAhead: $N_c(t_\ell)$ is `HY.count h (g.t ℓ) c` and $\hat\mu_c(t_\ell)$ is
   `HY.pseudoMean 0 h (g.t ℓ) c`, with value 0 for an arm without pull. On a run they are read on
   `IT.hist (g.t ℓ) ω`. The dispersion is defined as the information against the empirical
   means, which is the paper's formula. The maximum over the arms in the evidence is a supremum in `ℝ`
   over a finite type. The index $j$ of the batches runs over `Finset.Icc 1 ℓ`.
9. **Nets and plans.** The round $s$ is a real number, since the paper uses $s=t_{\ell+1}/2$. The
   conventions $0/0=0$ and $c/0=\infty$ of (`eq:plan`) are written out, because $c/0=0$ in Lean: the plan
   is 0 when the numerator is 0, the second term when only the denominator is 0, and the minimum
   otherwise. As in the paper, the level $(1+\omega)x_\ell$ of the first plan is multiplied by
   $x_\ell$ again in the budget, which gives the factor $x^2$.
10. **Capped plans.** `IsPlanCapped e g ℓ h a r lam` is about the plan computed at $t_\ell$, and so is the
    paper's definition at the rank $\ell+1$. "Its second term and not the first one" means that the second
    term is smaller than the first one, which is $+\infty$ when only the denominator is 0. In case of equality the plan
    is not capped: it is then also its first term, which is what Lemma `lem:spring` needs.
11. **The recursion.** The degree $\beta\in(x,\infty]$ is an element of `ℝ≥0∞`, and the case $\beta=\infty$ is
    written out as in the paper. The number $f=1/(4x^3)$ is written out in the statements.

## Back-translations

No frozen statement yet.

## Plan of the next pull requests

1. The lower bounds (10 results): Theorems `thm:lower` and `thm:price`, Corollaries `cor:incompatible` and
   `cor:hy`, Propositions `prop:key` and `prop:threshold`, Lemmas `lem:family`, `lem:llr`, `lem:gaussmin` and
   `lem:middle`.
2. The guarantees of NAP and the two lemmas on the recursion (6 results): Theorems `thm:main`, `thm:upper`
   and `thm:boundary`, Corollary `cor:minimax`, Lemmas `lem:fixed-point` and `lem:recursion`.
3. The lemmas of the upper bound (13 results): `lem:constants`, `lem:dispersion`, `lem:noise`, `lem:service`,
   `lem:spring`, `lem:poor`, `lem:alt`, `lem:leader`, `lem:net`, `lem:onestep`, `lem:unroll`, `lem:path`,
   `lem:noisy`. They may need two pull requests.

Points to settle there:

* An upper limit at least $L$ is written `∀ c < L, ∃ᶠ ℓ in atTop, c < …`, and a lower limit at least $L$ is
  written `∀ c < L, ∀ᶠ ℓ in atTop, c < …`: `limsup` and `liminf` in `ℝ` have junk values for
  unbounded sequences.
* The symbols $o(\log t_\ell)$ and "for $\ell$ large" of Definition `def:rank-constants` depend only on the
  grid, $K$ and the two pairs of parameters. The statements must quantify the sequence $\delta_\ell\to0$ and
  the rank $\ell_0$ before the instance and the outcome, and state how they depend on the pairs.
* "For every outcome" is "for almost every run" in Lean: the canonical space also contains runs that do not
  follow the rule of NAP, and `trajMeasure` gives them the probability 0.

## Open problems

None.
