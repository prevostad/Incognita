# Blueprint of P018-structured-prior-data

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has about forty results to freeze, the lemmas of its appendices included. They do not fit in
one statements pull request (AGENTS.md §6.1). The first one added the definitions of the model, of the
value, of the evidence, of the schedules and of the price of `d` goods, with their checks. The second one
freezes the results on the value and the lower bounds: twelve results, in eighteen statements. The third
one freezes the results on UCB1, the evidence, the schedules and the goods, the robust plan, and the four
other results that need no definition of the paper's learners: fourteen results, in seventeen statements. The next ones are described in "Plan of the
next pull requests"; they also define the objects marked *planned* below.

The names of definitions without a namespace are in `Incognita.TransferBandits`. The frozen statements
are in `Incognita.Statements.P018`, one file each; the proof of `<name>` will be `Incognita.P018.<name>`,
and its witness is `Incognita.P018.<name>_satisfiable`, in `Incognita/P018/Witnesses.lean`.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:model | definition | `StructuredModel`, `StructuredModel.targetKL` (`κ_k`), `StructuredModel.sourceKL` (`κ'_j`), `StructuredModel.suboptimalAt` (`𝓑_k`), `StructuredModel.uniqueOptimal` (`Θ_1`); reused: LML's `Bandits.gap`, `Bandits.bestArm`, `unitBandits` (P003) | `Incognita/TransferBandits/StructuredModel.lean`; decisions 1, 2 |
| ass:model | assumption | `StructuredModel.HasContinuousDivergences` | `StructuredModel.lean`; decision 1 |
| def:game | definition | `onlineRegret`; reused from P016: `PriorDataAlgorithm`, `priorGame`; stack model `priorStackMeasure`, `priorStackHist` | `Incognita/TransferBandits/StructuredGame.lean`; decision 4 |
| def:source | definition | `sizeRatio` (`c_T`), `StructuredModel.sourcePrior`; reused from P003: `SourceSpace`, `sourceLaw`, `sourceCount`, `IsSizeRule`, `IsSourceStrategy` | `StructuredGame.lean`; decision 4 |
| def:cons | definition | `StructuredModel.IsConsistentLearner` | `StructuredGame.lean`; decision 4 |
| def:value | definition | `StructuredModel.alternatives`, `StructuredModel.closedAlternatives`, `StructuredModel.information`, `StructuredModel.programme`, `StructuredModel.value`, `StructuredModel.closedValue`; reused: the cost `Incognita.BatchedBandits.allocationCost` (P012) | `StructuredModel.lean`; decision 2 |
| def:regular | definition | `StructuredModel.IsRegular` | `StructuredModel.lean` |
| lem:value | definition | `StructuredModel.valueBound` (`H_θ`) | `StructuredModel.lean`; `Δ_min` is `Incognita.BatchedBandits.minGap` |
| lem:cont | definition | `StructuredModel.divergenceBound` (`κ̄`) | `StructuredModel.lean` |
| def:tolvalue | definition | `StructuredModel.toleranceSet`, `StructuredModel.toleranceValue` | `StructuredModel.lean`; decision 3 |
| def:envelope | definition | `StructuredModel.valueEnvelope` | `StructuredModel.lean`; decision 3 |
| def:realised | definition | `StructuredModel.realisedValue`; reused from P016: `priorLogRatio` (`λ_T`) | `StructuredGame.lean`; decision 5 |
| def:cells | definition | `dyadicCell`, `cellLaw`, `cellFreq`, `cellDist` | `Incognita/TransferBandits/LaplaceEvidence.lean`; decision 6 |
| def:laplace | definition | `laplaceEvidence`; reused: LMLExplore's `LMLExplore.laplacePredictor` | `LaplaceEvidence.lean`; decision 6 |
| def:evidence | definition | `IsPriorEvidence`, `StructuredModel.sourceEvidence` | `Incognita/TransferBandits/EvidenceSchedule.lean`; decision 7 |
| def:sched | definition | `Schedule`, `initialPulls` (`n_0`), `cappedPulls`, `Schedule.maxPulls` (`m_T`), `Schedule.slack` (`ξ_T`) | `EvidenceSchedule.lean`; decision 8 |
| def:good | definition | `goodStacks` | `EvidenceSchedule.lean`; decision 9 |
| lem:quant | definition | `StructuredModel.IsCellPrecision` | `EvidenceSchedule.lean`: the conclusions (a) and (b), which (S2) also uses; decision 9 |
| def:slow | definition | `StructuredModel.IsSlowSchedule` | `EvidenceSchedule.lean`; decision 9 |
| def:ptc | definition | `StructuredModel.suboptimalBy` (`𝓑^g_k`) | `StructuredModel.lean`; the learner itself (alg:ptc) is *planned* |
| def:fixed | definition | `Schedule.constant` | `EvidenceSchedule.lean`: the schedule; the learner is that of alg:ptc |
| def:goods | definition | `purchaseSet` (`P_i`), `IsPurchasePath`, `purchasePrice` (`Γ`), `priceOfGoods` (`Γ_d`) | `Incognita/TransferBandits/PurchasePrice.lean`; decision 10 |
| def:three | definition | `bernoulliSourceModel`, `threeScenarioMean`, `threeScenarioModel` | `Incognita/TransferBandits/StructuredExamples.lean`; decision 11 |
| prop:shift | definition | `CommonShiftParam`, `commonShiftModel` | `StructuredExamples.lean`: the model of the statement; decision 11 |
| def:epochs, def:missing, def:apaths, def:apt, def:safe | definition | - | *planned*, with the anytime learner |
| lem:regular | lemma | `regular_of_dense` | frozen |
| lem:cont | lemma | `mean_tv_kl` (the two inequalities), `model_continuous` (the other claims) | frozen; decision 12 |
| lem:value | lemma | `information_ge` (a), `value_attained` (b), `value_convex` (c), `value_continuous` (d) | frozen; decision 2 |
| lem:usc | lemma | `value_semicontinuous` | frozen |
| lem:change | lemma | `change_of_measure` | frozen; decision 13 |
| lem:exchange | lemma | `exchange_prior` (a), `exchange_source` (b) | frozen; decisions 13, 14 |
| lem:truncated | lemma | `lower_truncated` | frozen; decision 14 |
| lem:lower | lemma | `lower_source` ((a) and (b)) | frozen; decision 14 |
| lem:lower-finite | lemma | `lower_finite` | frozen; decision 14 |
| lem:agree | lemma | `values_agree` | frozen; decision 14 |
| cor:product | corollary | `product_value` | frozen; decision 15 |
| prop:shift | proposition | `shift_regular` (first claim and (i)), `shift_value` ((ii)-(iv)) | frozen; decisions 11, 15 |
| lem:ucb | lemma | `ucb_regret` | frozen; decision 16 |
| lem:laplace | lemma | `laplace_lower` (a), `laplace_exp` (b) | frozen; decisions 6, 17 |
| lem:quant | lemma | `cell_precision` | frozen; decision 9 |
| lem:schedule | lemma | `slow_schedule` | frozen; decision 9 |
| lem:evid | lemma | `evidence_ge` | frozen; decision 18 |
| lem:source | lemma | `source_prior_evidence` (first claim), `source_evidence_ge` (second claim) | frozen; decisions 7, 18 |
| lem:plan | lemma | `robust_plan` | frozen; decision 24 |
| lem:bidding | lemma | `fractional_bidding` | frozen; decision 19 |
| lem:goods | lemma | `goods_values` | frozen; decision 10 |
| lem:paths | lemma | `monotone_purchases` | frozen; decision 19 |
| thm:generic | theorem | `generic_lower` | frozen; decisions 3, 20 |
| prop:frontier | proposition | `no_uniform_learner` | frozen; decision 21 |
| thm:price | theorem | `price_upper` (i), `price_lower` (ii), `goods_values` (iii) | frozen; decisions 10, 22 |
| prop:three | proposition | `three_scenarios` | frozen; decisions 11, 23 |
| lem:cont | proved | `Incognita.P018.mean_tv_kl` | in `Incognita/P018/ModelContinuity.lean`, as in the paper: LMLExplore's bound of a difference of integrals by the total variation, and its Pinsker inequality |
| lem:cont | proved | `Incognita.P018.model_continuous` | in `Incognita/P018/ModelContinuity.lean`, as in the paper; near `θ ∈ Θ_1` its best arm stays the only optimal arm (`Incognita.P018.eventually_forall_mean_lt`) |
| lem:value | proved | `Incognita.P018.information_ge` | (a), in `Incognita/P018/Value.lean`, as in the paper |
| lem:value | proved | `Incognita.P018.value_attained` | (b), in `Incognita/P018/Value.lean`, as in the paper; the minimiser is in a box that depends neither on `𝒟` nor on `c` (`Incognita.P018.exists_mem_box_programme_eq`) |
| lem:value | proved | `Incognita.P018.value_convex` | (c), in `Incognita/P018/Value.lean`. The sublevel sets in `c` are projections of closed sets along the compact box, in place of subsequences (for convenience) |
| lem:value | proved | `Incognita.P018.value_continuous` | (d), in `Incognita/P018/ValueContinuity.lean`. The margin of `x + ε` is that of the paper; the information is jointly lower semicontinuous in `(θ, c, ϑ)`, products `∞ · 0` included, and the compact set `𝒟` replaces the subsequences (for convenience). The common step with `lem:usc` is `Incognita.P018.eventually_programme_lt` |
| lem:usc | proved | `Incognita.P018.value_semicontinuous` | in `Incognita/P018/ValueContinuity.lean`, from `Incognita.P018.eventually_programme_lt`. That `c` is finite and `g ≤ 1` is not used |
| lem:regular | proved | `Incognita.P018.regular_of_dense` | in `Incognita/P018/ValueContinuity.lean`, as in the paper |
| cor:product | proved | `Incognita.P018.product_value` | in `Incognita/P018/ProductValue.lean`, as in the paper (`Incognita.P018.forall_alternatives_iff_of_product`). Compactness and `K ≥ 2` are not used |
| lem:change | proved | `Incognita.P018.change_of_measure` | in `Incognita/P018/ChangeOfMeasure.lean`, on the stacks: every arm may change its law (`Incognita.P018.infinitePi_stackHist_change_all`), where [INC-P016] changes one arm. That `θ ∈ Θ_1` and `T ≥ 1` is not used |
| lem:exchange | proved | `Incognita.P018.exchange_prior` | (a), in `Incognita/P018/Exchange.lean`, as in the paper; the bound at one horizon is `Incognita.P018.measure_exchange_le` |
| lem:exchange | proved | `Incognita.P018.exchange_source` | (b), in `Incognita/P018/Exchange.lean`, from (a) with `δ/2` and the law of large numbers of the sources (`Incognita.P018.tendsto_sourcePrior_lt_priorLogRatio`) |
| lem:truncated | proved | `Incognita.P018.lower_truncated` | in `Incognita/P018/LowerSource.lean`, as in the paper: a violated constraint (`Incognita.P018.exists_alternative_lt`), a finite net of the alternatives (`Incognita.P018.exists_finite_net`), a union bound |
| lem:lower | proved | `Incognita.P018.lower_source` | (a) and (b), in `Incognita/P018/LowerSource.lean`. For (b), a compactness argument on `[0, ∞]^𝒥` gives the level `B` (`Incognita.P018.exists_level_value_le`), in place of a distance and the uniform continuity (for convenience) |
| thm:main, thm:pointwise, thm:almost, thm:finite | theorem | - | not frozen yet: plan, item 1 |
| prop:literal, prop:fixed | proposition | - | not frozen yet: plan, item 1 |
| lem:risk, lem:run, lem:tolerance | lemma | - | not frozen yet: plan, item 1 |
| cor:noprior, cor:budget | corollary | - | not frozen yet: plan, item 1 |
| lem:explore, lem:epochs, lem:cost, lem:purchases | lemma | - | not frozen yet: plan, item 2 |

### Checks of the definitions

They are in the files of the definitions.

| Definition | Checks |
|---|---|
| `StructuredModel` | witness `threeScenarioModel`; `commonShiftModel_target_mean`, `commonShiftModel_source_mean` (the laws have the means of the paper) |
| `StructuredModel.uniqueOptimal` | witness `zero_mem_uniqueOptimal_threeScenarioModel`; `gap_threeScenarioModel` |
| `StructuredModel.value` | `StructuredModel.value_eq_gravesLai`: without sources, at `θ ∈ Θ_1`, it is the Graves–Lai constant of P007 |
| `StructuredModel.programme` | `ofReal_allocationCost` (its cost, that of P012, in `ℝ≥0∞`); `StructuredModel.programme_empty`, `programme_mono`, `programme_antitone` |
| `StructuredModel.toleranceValue` | `toleranceValue_zero` (at `g = 0` it is `V̄_θ`), `toleranceValue_le_value` |
| `StructuredModel.valueEnvelope` | `valueEnvelope_eq_limsup` (an upper limit along `Θ_1`), `value_le_valueEnvelope` |
| `StructuredModel.IsConsistentLearner` | `isConsistentLearner_sourcePrior_iff`: for source data it is P016's class `IsConsistentUnder` on the pairs `(ν_θ, ν'_θ)` |
| `StructuredModel.realisedValue` | `realisedValue_zero`: for `λ_T = 0` and `T ≥ 2` it is `V_θ(0) log T` |
| `onlineRegret` | `onlineRegret_eq_sum_gap`, `integral_onlineRegret` |
| `dyadicCell` | `dyadicCell_eq_iff`, `dyadicCell_zero`: the cells are the intervals of the paper; `coe_dyadicCell_eq_sub_cellIdx`: they are TauCeti's cells `unitInterval.cellIdx`, reflected by `x ↦ 1 - x` |
| `cellFreq` | `measureReal_empiricalFiniteMeasure_dyadicCell`: the masses of TauCeti's empirical law `empiricalFiniteMeasure` of the cells |
| `laplaceEvidence` | `laplaceEvidence_eq_coe` (the formula of the paper), `laplaceEvidence_eq_log_predictorLikelihoodRatio` (the logarithm of LMLExplore's likelihood ratio), `laplaceEvidence_eq_top`, `laplaceEvidence_ne_bot` |
| `IsPriorEvidence` | witness `isPriorEvidence_zero` |
| `Schedule` | witness `Schedule.constant` |
| `StructuredModel.IsSlowSchedule` | `IsSlowSchedule.maxPulls_eq` (the consequence stated in (S1)); witness `Incognita.P018.exists_isSlowSchedule_pointModel` |
| `purchasePrice`, `priceOfGoods` | `purchasePrice_of_monotone`, `priceOfGoods_one` (`Γ_1 = 1`), `one_le_priceOfGoods` |

In the catalogue entries, `non_vacuity` lists the witnesses of the frozen statements that use the
definition, directly or through another definition.

Most witnesses use one model, `pairModel`: two arms and two sources, `θ ∈ {0, 1}²`, the arm `false` and its
source of law `Ber(1/4 + θ_false/2)`, the arm `true` and its source of law `Ber(1/2)`. Its parameter
`(0, 0)` has an alternative, so the constraints are not empty. The learner is P016's KL-UCB. For the common
shift, `μ = (1/4, 1/2)`, `b = 0`, `μ̲ = 1/8` and `b̄ = 1`.

The witnesses that need a slow schedule use `pointModel`: one parameter, two arms and one source, all the
laws equal to the Dirac mass at `0`. The good event is then sure, and
`w_T = (log log log T)^{1/3}` with cells of level 1 is a slow schedule
(`exists_isSlowSchedule_pointModel`); two logarithms would not be enough, since (S6) lets `log log T`
double. This only shows that the hypotheses are compatible: the existence for every model is Lemma
`lem:schedule`. For the statements on all the consistent learners, the witness is that such a learner
exists, for every model and any prior data: KL-UCB, which ignores them (`isConsistentLearner_klucb`).
For `goods_values`, `price_lower` and `no_uniform_learner` the hypotheses are nearly empty, and so are the
witnesses.

## Modelling decisions

1. **Parameters, arms, sources.** `Θ`, `α` (the arms, the paper's `[K]`) and `ι` (the sources, `𝒥`) are
   types. That `Θ` is a nonempty compact metric space, that `α` and `ι` are finite and that `K ≥ 2` are
   hypotheses of the statements. `ι` may be empty. The first optimal arm `k⋆` is LML's `bestArm`; for
   `θ ∈ Θ_1` it is the only arm of gap 0. Assumption `ass:model` asks that the divergences are
   finite and continuous, in `ℝ≥0∞`.
2. **Programme.** The divergences are Mathlib's `klDiv`, in `ℝ≥0∞`, and the programme is an infimum in
   `ℝ≥0∞`, with `0 · ∞ = 0` and `inf ∅ = ∞`: these are the conventions of the paper. The variables `x_k`
   are finite (`ℝ≥0`). They are indexed by all the arms, and the coordinate `k⋆` never matters: the
   information leaves it out, and its cost is `0`. The cost is P012's `allocationCost`, a sum over all the
   arms, in which the gap of `k⋆` is `0`.
3. **Tolerance and envelope.** The two cases of `𝓑^g_k` are one conjunction, and `suboptimalBy_zero` and
   `suboptimalBy_of_pos` give the paper's cases. The envelope is the inf-sup of the paper. "Meagre in
   `Θ_1`" is Mathlib's `IsMeagre` for a set of the subtype `Θ_1`.
4. **Game.** The game is P016's `priorGame`: the space of the prior data may depend on the horizon, and the
   external randomisation is in the kernels of the learner. A learner is a sequence indexed by `T`, and an
   anytime learner is a constant sequence. Consistency is about the regret, as in the paper; for source
   data it is equivalent to P016's class, which is about the numbers of pulls.
5. **Realised value.** The function `λ_T` is an argument of `realisedValue`. In Theorem `thm:finite` it is
   P016's `priorLogRatio (P T θ) (P T ϑ) z`. Proposition `prop:literal` chooses particular versions of the
   densities, which `priorLogRatio` cannot express.
6. **Cells and evidence.** The cells are indexed from 0 by `Fin (2^h)`, and the observations from 0. The map
   `dyadicCell h` is defined on `ℝ`; points outside `[0, 1]` go to the first or last cell. TauCeti
   has the dyadic cells of `[0, 1]` (`unitInterval.cellIdx (2^h)`), closed on the left; the cells of
   `def:cells` are closed on the right, so `dyadicCell` is a separate definition, and
   `coe_dyadicCell_eq_sub_cellIdx` gives the relation. Through it, step 1 of the proof of Lemma `lem:quant`
   can use TauCeti's `iSup_dyadicFiltration` and `tendsto_ae_condExp_dyadicFiltration`. The evidence
   is in `EReal` and is never `⊥`. Laplace's rule is LMLExplore's `laplacePredictor`, and the evidence is
   the logarithm of `predictorLikelihoodRatio` when the law charges the cells observed. Otherwise this
   real ratio is `0` (`x / 0 = 0`), where the evidence of the paper is `∞`: hence `EReal`. Lemma
   `lem:laplace` can use `supermartingale_predictorLikelihoodRatio` and
   `exp_mul_toReal_klDiv_le_mul_predictorLikelihoodRatio_laplacePredictor`.
7. **Prior evidence.** `IsPriorEvidence` is about one horizon; the statements ask for it at every `T ≥ T_0`.
   In (G3), "a variable with countably many values" is a measurable map to `ℕ`.
8. **Schedules.** The horizon `T` of a schedule is a real number, as in the paper, because the epochs of the
   anytime learner use `T = e^{L_u}`. The functions are total and constrained for `T ≥ T_0` only.
9. **Good event and slow schedules.** `goodStacks` is the condition on the stacks of one family of laws. The
   event `Ω_T` is this condition for the arms and for the sources; for other prior data only the arms are
   kept. (S4) is about the event with both, under the product of the law of the source space and of the law
   of the stacks of the arms. `IsCellPrecision` is shared by Lemma `lem:quant` and (S2).
10. **Price of goods.** `purchasePrice` and `priceOfGoods` are in `ℝ≥0∞`. The paper says that the least `β`
    exists, by compactness; the definition is the infimum and claims nothing. `Γ_{K-1}` is
    `priceOfGoods (Fintype.card α - 1)`.
11. **Examples.** Real means are projected on `[0, 1]`; the lemmas on the means show that the projection does
    nothing. In the three-scenario model the parameters `θ, ϑ_1, ϑ_2` and the arms `1, 2, 3` are `0, 1, 2`.
    In the common-shift model the set `𝒥 ⊂ [K]` is a `Set α`, and the sources are its elements.
12. **Total variation.** Mathlib's `tvDist P Q` is the total mass of `|P - Q|`, twice the paper's distance:
    the inequalities are written with `tvDist / 2`.
13. **Densities.** `λ_T(ϑ)` is P016's `priorLogRatio (P θ) (P ϑ)`, in `EReal`, `⊤` on the singular part. It is
    one version of the density; another one changes the events of these lemmas on a `ℙ_θ`-null set only.
    The change of measure is on the space of the stacks, as in P016's statement of the same name; the
    online randomisation is there explicit, and the learner is given by its choice functions.
14. **Regret against value.** The regret is real and the value is in `[0, ∞]`. The value is at most `H_θ`, by
    `lem:value`(b), so the lower bounds for source data use its `toReal`. The realised value may be `∞` on
    a null set, so `lower_finite` compares in `[0, ∞]`, with `ε log T` on the side of the regret, and
    `values_agree` writes `|a - b|` as `(a - b) + (b - a)` with the truncated subtraction. A probability
    that tends to `0` is a limit in `[0, ∞]` along the integers `T`.
15. **Quotients in `[0, ∞]`.** In `cor:product` and `prop:shift` the divergences in the denominators are
    positive and finite, so the quotients are those of the reals, and `sup ∅ = 0` is that of `[0, ∞]`.
16. **UCB1.** It is P006's `ucbAlg e`, where `e` is the order of the arms. The constant is chosen before
    `e`, `T` and `n`. The lemma does not use `ass:model`, so the statement does not assume it.
17. **Laplace evidence.** In (a), `p̂` is TauCeti's `empiricalFiniteMeasure` of the cells observed, and the
    inequality is in `EReal`. In (b), "all independent" is: the `ζ_{l,i}` are independent, and `ϖ` is
    independent of their family. `𝓕_n` is the σ-field generated by the map
    `ω ↦ (ϖ, (ζ_{l,i})_{l, i < n_l})`. The measurability of `E` and of `τ` on `E` follows from the hypothesis
    on `𝓕_n`, and is not assumed.
18. **On the good event.** "On `Ω_T`" is: at every point of the space whose stacks are in `goodStacks`, and
    not almost surely. The stacks are real numbers, with no hypothesis that they are in `[0, 1]`, since
    `goodStacks` and the evidence only read their cells. In `source_evidence_ge` the sizes are any function
    of the source space, which is "for arbitrary sizes".
19. **Bidding and purchases.** Goods, stages and exponents are indexed from 0 by `Fin d`, so `π_a` is
    `γ ^ (a + 1)`. The minima are written as infima; the statements do not claim that they are attained.
    In `monotone_purchases` the interval `I` is an order-connected set of integers.
20. **Upper limits.** The upper limits of a ratio `E_θ[R_T]/log T` are in `[0, ∞]`: a consistent learner may
    have an unbounded ratio, and a real `limsup` would then be a junk value.
21. **Frontier.** The model is `∃`, with the arms `Bool` and no source (`Empty`). The open subset
    `{θ_s}` is the range of an open embedding of `[0, 1]` in `Θ`, with values in `Θ_1`, which is open. "Every
    set `𝓜` as in (ii)" is: every meagre set outside which the two inequalities of (ii) hold for the
    learner of (iii).
22. **Unknown horizon.** In (i) the learner is chosen before the size rules and `θ`; the positive part is
    the truncated subtraction, and the mean a lower integral. In (ii) the source is `Unit`, the model is a
    `bernoulliSourceModel` on a finite `Θ`, and the paper's `σ` is `s`. The upper limit over the horizons
    with `V_θ(c_T) ≥ s` is along `atTop ⊓ 𝓟 {T | s ≤ v T}`. It supposes that there are infinitely many
    such horizons, which the paper leaves implicit; the statement claims it. The model does satisfy
    `ass:model`, which holds in the whole paper, and the statement claims it too.
23. **Three scenarios.** `ϱ_2` and `ϱ_3` are `r 1` and `r 2`. The upper limit is in `EReal`, since the
    difference may be negative or unbounded. The learner is consistent for the sizes of the proposition.
24. **Robust plan.** The constraint is written with `information`, at the sizes `min (c j) w`, plus the term
    of `k⋆`. The variables are indexed by all the arms, as in decision 2, and only those of the arms
    `k ≠ k⋆` are bounded by `X_ε`.

## Back-translations

The frozen statements, read from Lean alone. In all of them, `M` is a structured model: a type `Θ` of
parameters and, for each `θ`, laws on `[0, 1]` for the arms and for the sources. There are `K ≥ 2` arms and
finitely many sources, possibly none; `Θ` is a compact metric space; and all the divergences
`κ_k(θ, ϑ)`, `κ'_j(θ, ϑ)` are finite and continuous in the pair (except in the two statements on the common
shift, where this is proved). `Θ_1` is the set of the `θ` for which every arm but `k⋆` has a positive gap.
"Consistent" is: for every `ϑ ∈ Θ` and `α > 0`, the mean regret under `ϑ` is `o(T^α)`. "None" means no
difference but those of form, listed in the docstrings and in the decisions above. That `Θ` is nonempty is
never a hypothesis: it follows from `θ ∈ Θ`, and `mean_tv_kl`, `model_continuous`,
`value_semicontinuous`, `cell_precision`, `slow_schedule`, `source_prior_evidence`, `generic_lower` and
`price_upper` hold for an empty `Θ` too.

- `regular_of_dense`: let `θ ∈ Θ_1`. If, for every set `S` of sources, each point of `𝓐̄_θ` with
  `κ'_j(θ, ·) = 0` on `S` is a limit of points of `𝓐_θ` with the same property, then `V_θ(c) = V̄_θ(c)` for
  every `c ∈ [0, ∞]^𝒥`. The same conclusion holds if `𝓐_θ = 𝓐̄_θ`, and if `Θ` is finite. Differences with
  `lem:regular`: none.
- `mean_tv_kl`: for all `θ, ϑ` and `k`, the means of the arm `k` differ by at most half of the total mass of
  `|ν_{θ,k} - ν_{ϑ,k}|`, which is at most `√(κ_k(θ, ϑ)/2)`. Differences with the first sentence of
  `lem:cont`: none.
- `model_continuous`: as `ϑ → θ`, the laws of each arm and of each source under `ϑ` tend in total variation
  to those under `θ`; the mean of each arm and the best mean are continuous in `θ`; for each `k`, the set of
  the `θ` for which `k` has a positive gap is open, and so is `Θ_1`; `1` plus the supremum of all the
  divergences is finite. Differences with the rest of `lem:cont`: the maximum over `Θ × Θ` is a supremum.
- `information_ge`: let `θ ∈ Θ_1` and `ϑ ∈ 𝓐̄_θ`. The sum of `κ_k(θ, ϑ)` over the arms `k ≠ k⋆` is at least twice
  the square of the smallest positive gap under `θ`. Differences with `lem:value`(a): none.
- `value_attained`: let `θ ∈ Θ_1` and `𝒟 ⊆ 𝓐̄_θ`. The function `c ↦ W_θ(𝒟; c)` on `[0, ∞]^𝒥` is nonincreasing
  for the coordinatewise order. For every `c`, `W_θ(𝒟; c) ≤ H_θ`, and some finite `x ≥ 0` satisfies all the
  constraints of `𝒟`, has the cost `W_θ(𝒟; c)`, and has `x_k ≤ H_θ/Δ_min` for `k ≠ k⋆`. Differences with
  `lem:value`(b): none.
- `value_convex`: under the same hypotheses, `W_θ(𝒟; ·)` is convex on `[0, ∞)^𝒥` and lower semicontinuous on
  `[0, ∞]^𝒥`. Differences with `lem:value`(c): none.
- `value_continuous`: if moreover `𝒟` is closed, `W_θ(𝒟; ·)` is continuous on `[0, ∞]^𝒥`. Differences with
  `lem:value`(d): none.
- `value_semicontinuous`: let `c ∈ [0, ∞)^𝒥` and `g ∈ [0, 1]`. On `Θ_1`, the functions `θ ↦ Φ^g_θ(c)` and
  `θ ↦ V̄_θ(c)` are upper semicontinuous, and `V_θ(c) ≤ V^♯_θ(c) ≤ V̄_θ(c)`. Differences with `lem:usc`: none.
- `change_of_measure`: let `θ ∈ Θ_1`, `ϑ ∈ Θ`, `T ≥ 1`. The prior data have the law `P ϑ` under `ϑ`, an
  independent variable has the law `Q`, and the stacks of the arms are independent of them; the arm of
  each round is a measurable function of the prior data, of this variable and of the past. For every
  measurable set `E` of values of (prior data, variable, history of `T` rounds) and every real `z`, the
  probability under `θ` that these data are in `E` and that `λ_T(ϑ)` plus the log-likelihood ratios of the
  rewards received is at most `z` is at most `e^z` times the probability of `E` under `ϑ`. Differences with
  `lem:change`: none.
- `exchange_prior`: let `θ ∈ Θ_1`, `ϑ ∈ 𝓐_θ`, `δ ∈ (0, 1)`, `B > 0`, any prior data and a consistent learner.
  The probability under `θ` that `λ_T(ϑ) + ∑_{k≠k⋆} κ_k(θ, ϑ) N_k(T) ≤ (1 - δ) log T` and that
  `N_k(T) ≤ B log T` for each `k ≠ k⋆` tends to `0`. Differences with `lem:exchange`(a): none.
- `exchange_source`: the same with source data whose sizes are size rules, and a set `S` of sources with
  `κ'_j(θ, ϑ) = 0`: `λ_T(ϑ)` is replaced by `∑_{j∉S} κ'_j(θ, ϑ) N'_j(T)`, and `N'_j(T) ≤ B log T` is added for
  each `j ∉ S`. Differences with `lem:exchange`(b): none.
- `lower_truncated`: let the sizes be size rules, `θ ∈ Θ_1`, `B > 0`, `ε > 0` and a consistent learner. The
  probability under `θ` that `R_T < (V_θ(c) - ε) log T` tends to `0`, where `c_j` is `N'_j(T)/log T` if this
  is at most `B` and `∞` otherwise. Differences with `lem:truncated`: none.
- `lower_source`: let the sizes be size rules, `θ ∈ Θ_1`, `ε > 0` and a consistent learner. For every `B > 0`,
  the probability under `θ` that `R_T < (V_θ(c_T) - ε) log T` and all the ratios `c_{T,j}` are at most `B`
  tends to `0`. If `θ` is regular, the probability of the first event alone tends to `0`. Differences with
  `lem:lower`: none.
- `lower_finite`: let `Θ` be finite, any prior data, `θ ∈ Θ_1`, `ε > 0` and a consistent learner. The
  probability under `θ` that `R_T + ε log T < v_T` tends to `0`, where `v_T` is the least cost of an `x ≥ 0`
  with `∑_{k≠k⋆} x_k κ_k(θ, ϑ) + λ_T(ϑ) ≥ log T` for every `ϑ ∈ 𝓐_θ`. Differences with `lem:lower-finite`:
  none.
- `values_agree`: let `Θ` be finite, source data whose sizes are size rules, and `θ ∈ Θ_1`. The mean under `θ`
  of `|v_T/log T - V_θ(c_T)|` tends to `0`. Differences with `lem:agree`: none.
- `product_value`: let `Θ` be a product over the arms of compact metric spaces, with one source for each arm,
  such that the laws of the arm `k` and of the source `k` are equal under two parameters with the same
  coordinate `k`. For `θ ∈ Θ_1` and `c ∈ [0, ∞)^K`, `V_θ(c)` is the sum over `k ≠ k⋆` of `Δ_k` times the
  supremum of `(1 - c_k κ'_k(θ, ϑ))_+/κ_k(θ, ϑ)` over the `ϑ` with `μ_k(ϑ) > μ⋆(θ)`. Differences with
  `cor:product`: none.
- `shift_regular`: let `μ̲ ∈ (0, 1/2)`, `b̄ > 0` and a set `𝒥` of arms. In the common-shift model all the
  divergences are finite and continuous. If `θ = (μ, b) ∈ Θ_1` has all the `μ_k` and `μ_k + b` in
  `(μ̲, 1 - μ̲)`, `|b| < b̄` and `b - Δ_k ≠ -b̄` for each `k ≠ k⋆`, then `θ` is regular. Differences with
  the first claim and (i) of `prop:shift`: none.
- `shift_value`: for such a `θ`, without the last condition: `V_θ(0) = ∑_{k≠k⋆} Δ_k/kl(μ_k, μ_{k⋆})`; if `𝒥` is
  the set of the arms `k ≠ k⋆`, the value at infinite sizes is the least of the
  `Δ_k/kl(μ_k, μ_k + Δ_min)`, `k ≠ k⋆`, when `b - Δ_min > -b̄`, and `0` when `b - Δ_min < -b̄`; if `𝒥` is the
  set of all the arms, it is `0`. Differences with `prop:shift`(ii)-(iv): none.
- `ucb_regret`: for any structured model (the divergences are arbitrary) and any `θ`, there is a constant `C`
  such that, for every order of the arms and all `T ≥ 3` and `1 ≤ n ≤ T`, the mean regret of UCB1 after `n`
  rounds is at most `C log T`. Differences with `lem:ucb`: none.
- `laplace_lower`: let `h ≥ 1`, `n ≥ 1`, `y_1, …, y_n ∈ [0, 1]` and a law `P` on `[0, 1]`. The Laplace evidence
  of the `y_i` against `P` on the `2^h` cells is at least `n` times the divergence from the law of the
  cells under `P` of their empirical law, minus `2^h log(n + 1)`. Differences with `lem:laplace`(a): none.
- `laplace_exp`: let a finite family of sequences of laws `P_l` on `[0, 1]`, and `ϖ`, all the variables being
  independent; `E` and `τ` such that `E ∩ {τ = n}` depends only on `ϖ` and on the first `n_l` variables of
  each sequence `l`. The mean over `E` of the exponential of the sum over `l` of the evidence of the first
  `min(τ_l, m)` variables against `P_l` is at most `1`. Differences with `lem:laplace`(b): none.
- `cell_precision`: for every `η > 0`, from some level `h_0` on, each level `h` has a `ρ > 0` such that, for
  every arm and every source: a probability vector on the cells within `ρ` of the law of the cells under
  `θ'` has a divergence from that under `ϑ` of at least the true divergence minus `η`; and if the laws of the
  cells under `θ'` and `θ''` are within `2ρ`, the divergences from any `ϑ`, and for the arms the means,
  differ by at most `η`. Differences with `lem:quant`: none.
- `slow_schedule`: every such model has a slow schedule. Differences with `lem:schedule`: none.
- `evidence_ge`: let the schedule be slow, `θ ∈ Θ` and `T ≥ T_0` real. Then
  `w_T^{-3} m_T + 2^{h_T} log(m_T + 1) ≤ 3 log T/w_T²`. If the frequencies of the cells of the stacks of the
  arms are within `ρ_T` of their laws under `θ` for all sizes from `n_0` to `m_T`, then for each arm `k`,
  each `ϑ` and each such size `n`, the evidence of the first `n` rewards against `ϑ` is at least
  `n κ_k(θ, ϑ)` minus the left side above. The same holds for the sources. Differences with `lem:evid`: none.
- `source_prior_evidence`: let the sizes be size rules, any schedule and an integer `T ≥ T_0`. The evidence
  of the source data satisfies (G1), (G2) and (G3). Differences with the first claim of `lem:source`: none.
- `source_evidence_ge`: let the schedule be slow, `θ ∈ Θ` and `s_T = |𝒥| (3 + 2κ̄)/w_T²`. Then `s_T → 0`, and for
  every integer `T ≥ T_0`, any sizes, and any source samples in the good event, the evidence of the source
  data against each `ϑ` is at least `(∑_j min(c_{T,j}, w_T) κ'_j(θ, ϑ)) log T - s_T log T`. Differences with
  the second claim of `lem:source`: none.
- `robust_plan`: let `θ ∈ Θ_1` and a closed set `𝒟` in the closure of the set of the parameters where `k⋆(θ)` has a
  positive gap; let `𝒟_0` be the part of `𝒟` where `κ_{k⋆}(θ, ·) = 0`. For every `ε > 0` there are positive
  `w_ε`, `X_ε`, `ζ_ε` such that, for all `w ≥ w_ε` and `c ∈ [0, ∞]^𝒥`, some `x ≥ 0` with `x_k ≤ X_ε` for `k ≠ k⋆`
  costs at most `W_θ(𝒟_0; c) + ε` and has, for every `ϑ ∈ 𝒟`, `w κ_{k⋆}(θ, ϑ) + ∑_{k≠k⋆} x_k κ_k(θ, ϑ) +
  ∑_j min(c_j, w) κ'_j(θ, ϑ) ≥ 1 + ζ_ε`. Differences with `lem:plan`: none.
- `fractional_bidding`: let `d ≥ 1`, `γ > 1`, `β > 0` and a nonnegative `d × d` array `q_k(a)`, nondecreasing in
  `a`, with `∑_{k≥a} q_k(a) ≥ 1` and `∑_k γ^k q_k(a) ≤ β γ^a` for each `a`. Then `β` is at least
  `d inf_{n≥1}(γ^n/n)/((γ - 1)d + 1)`. Differences with `lem:bidding`: none.
- `goods_values`: `Γ_1 = 1`, `Γ_2 = 4/3`, and for `d ≥ 1`, `Γ_d ≤ Γ_{d+1}` and
  `max(2d/(d + 1), e(1 - 3/(2√d))) ≤ Γ_d ≤ e`. Differences with `lem:goods` and `thm:price`(iii): none.
- `monotone_purchases`: let `d ≥ 1`, positive weights `δ_k`, an interval `I` of integers, and nonempty closed
  convex subsets `S_u` of `[0, ∞)^d`, `u ∈ I`, nonincreasing in `u` and stable by the addition of nonnegative
  vectors. There are `z_u ∈ S_u`, nondecreasing in `u ∈ I`, of weighted cost at most `Γ_d` times the infimum
  of the costs over `S_u`. Differences with `lem:paths`: none.
- `generic_lower`: let the sizes be deterministic with `n_j(T)/log T → c_j` finite, and a consistent learner.
  The set of the `θ ∈ Θ_1` where the upper limit of `E_θ[R_T]/log T` is less than `V^♯_θ(c)` is meagre in `Θ_1`.
  Differences with `thm:generic`: none.
- `no_uniform_learner`: there are a model with two arms and no source, with finite and continuous divergences,
  and an open embedding `s ↦ θ_s` of `[0, 1]` in `Θ`, with values in `Θ_1`, such that: for irrational `s`,
  `V_{θ_s} = 0` and some consistent learner has `E_{θ_s}[R_T]/log T → 0`; for every consistent learner, outside
  a meagre set of `s`, `V̄_{θ_s}` is positive and at most the upper limit of `E_{θ_s}[R_T]/log T`; one consistent
  learner has `E_{θ_s}[R_T]/log T → 0` for almost every `s`, and for it every such meagre set has a complement
  of measure `0`. Differences with `prop:frontier`: none.
- `price_upper`: there is one learner, the same for all the horizons, such that for all size rules it is
  consistent and, for `θ ∈ Θ_1`, the mean under `θ` of `(R_T/log T - Γ_{K-1} V̄_θ(c_T))_+` tends to `0`.
  Differences with `thm:price`(i): none.
- `price_lower`: for `K ≥ 2` arms and `β < Γ_{K-1}`, there are a finite model with Bernoulli laws and one
  source, with finite and continuous divergences, a `θ ∈ Θ_1`, deterministic sizes and `s > 0`, such that
  `V_θ(c_T) ≥ s` for infinitely many `T` and every consistent learner that is the same for all the horizons
  has an upper limit of `E_θ[R_T]/(V_θ(c_T) log T)`, along these `T`, of at least `β`. Differences with
  `thm:price`(ii): two claims that the paper leaves implicit (decision 22).
- `three_scenarios`: in the three-scenario model, with the sizes `⌈log T_i/κ'_1(θ, ϑ_2)⌉` for
  `T_i ≤ T < T_{i+1}`, `T_i = 2^{4^i}`, and `0` for `T < T_1`, every consistent learner that is the same for all
  the horizons has an upper limit of `E_θ[R_T]/log T - V_θ(c_T)` of at least
  `(1/(ϱ_3 - ϱ_2) + 2/ϱ_2)⁻¹`, and this number is larger than `0.06`. Differences with `prop:three`: none.

## Plan of the next pull requests

1. The learner `Plan-Test-Commit` (alg:ptc) and its results: Lemmas `lem:risk`, `lem:run` and `lem:tolerance`,
   Theorems `thm:main`, `thm:pointwise`, `thm:almost` and `thm:finite`, Propositions
   `prop:literal` and `prop:fixed`, and Corollaries `cor:noprior` and `cor:budget`. They may need two pull
   requests.
2. The anytime learner (def:epochs, def:missing, def:apaths, def:apt, def:safe) and its results: Lemmas
   `lem:explore`, `lem:epochs`, `lem:cost` and `lem:purchases`.

Points to settle there:

* The regret is real and the value is in `ℝ≥0∞`. A limit such as `E_θ[(R_T/log T - V_θ(c_T))_+] → 0` can be
  written as a lower integral in `ℝ≥0∞`, with the truncated subtraction.
* UCB1 is `Incognita.BatchedBandits.ucbAlg`; the learner also restarts it without memory in the middle of a
  game, which needs the counts of the current phase only.
* The choices of alg:ptc (estimate, plan) are made "by a fixed rule". The learner can be defined from any
  selection that satisfies the conditions of the algorithm, or the statements can hold for all of them.

## Open problems

None so far.
