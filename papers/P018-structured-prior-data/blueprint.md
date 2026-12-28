# Blueprint of P018-structured-prior-data

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has about forty results to freeze, the lemmas of its appendices included. They do not fit in
one statements pull request (AGENTS.md §6.1). The first one adds the definitions of the model, of the
value, of the evidence, of the schedules and of the price of `d` goods, with their checks, and freezes
nothing. The next ones are described in "Plan of the next pull requests"; they also define the objects
marked *planned* below.

All the names without a namespace are in `Incognita.TransferBandits`.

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
| def:ptc | definition | `StructuredModel.suboptimalBy` (`𝓑^g_k`) | `StructuredModel.lean`; the learner itself (alg:ptc) is *planned*, third pull request |
| def:fixed | definition | `Schedule.constant` | `EvidenceSchedule.lean`: the schedule; the learner is that of alg:ptc |
| def:goods | definition | `purchaseSet` (`P_i`), `IsPurchasePath`, `purchasePrice` (`Γ`), `priceOfGoods` (`Γ_d`) | `Incognita/TransferBandits/PurchasePrice.lean`; decision 10 |
| def:three | definition | `bernoulliSourceModel`, `threeScenarioMean`, `threeScenarioModel` | `Incognita/TransferBandits/StructuredExamples.lean`; decision 11 |
| prop:shift | definition | `CommonShiftParam`, `commonShiftModel` | `StructuredExamples.lean`: the model of the statement; decision 11 |
| def:epochs, def:missing, def:apaths, def:apt, def:safe | definition | - | *planned*, fourth pull request |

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
| `StructuredModel.IsSlowSchedule` | `IsSlowSchedule.maxPulls_eq` (the consequence stated in (S1)); a witness is Lemma `lem:schedule`, to freeze |
| `purchasePrice`, `priceOfGoods` | `purchasePrice_of_monotone`, `priceOfGoods_one` (`Γ_1 = 1`), `one_le_priceOfGoods` |

`non_vacuity` is empty in the catalogue entries: no frozen statement uses the definitions yet. The pull
requests that freeze the statements fill it.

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
   `Θ_1`" will be Mathlib's `IsMeagre` for a set of the subtype `Θ_1`.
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
    exists, by compactness; the definition is the infimum and claims nothing. `Γ_{K-1}` will be
    `priceOfGoods (Fintype.card α - 1)`.
11. **Examples.** Real means are projected on `[0, 1]`; the lemmas on the means show that the projection does
    nothing. In the three-scenario model the parameters `θ, ϑ_1, ϑ_2` and the arms `1, 2, 3` are `0, 1, 2`.
    In the common-shift model the set `𝒥 ⊂ [K]` is a `Set α`, and the sources are its elements.

## Back-translations

No frozen statement yet.

## Plan of the next pull requests

1. The value and the lower bounds, which need no new definition: Lemmas `lem:regular`, `lem:cont`,
   `lem:value`, `lem:usc`, `lem:change`, `lem:exchange`, `lem:truncated`, `lem:lower`, `lem:lower-finite` and
   `lem:agree`, Corollaries `cor:noprior`, `cor:budget` and `cor:product`, Proposition `prop:shift`.
2. The evidence, the schedules and the goods, which need no new definition either: Lemmas `lem:laplace`,
   `lem:quant`, `lem:schedule`, `lem:evid`, `lem:source`, `lem:bidding`, `lem:goods` and `lem:paths`, and
   Lemma `lem:ucb`.
3. The learner `Plan-Test-Commit` (alg:ptc) and its results: Lemmas `lem:plan`, `lem:risk`, `lem:run` and
   `lem:tolerance`, Theorems `thm:main`, `thm:pointwise`, `thm:almost`, `thm:generic` and `thm:finite`,
   Propositions `prop:frontier`, `prop:literal` and `prop:fixed`. They may need two pull requests.
4. The anytime learner (def:epochs, def:missing, def:apaths, def:apt, def:safe) and its results: Lemmas
   `lem:explore`, `lem:epochs`, `lem:cost` and `lem:purchases`, Theorem `thm:price` and Proposition `prop:three`.

Points to settle there:

* The regret is real and the value is in `ℝ≥0∞`. A limit such as `E_θ[(R_T/log T - V_θ(c_T))_+] → 0` can be
  written as a lower integral in `ℝ≥0∞`, with the truncated subtraction.
* UCB1 is `Incognita.BatchedBandits.ucbAlg`; the learner also restarts it without memory in the middle of a
  game, which needs the counts of the current phase only.
* The choices of alg:ptc (estimate, plan) are made "by a fixed rule". The learner can be defined from any
  selection that satisfies the conditions of the algorithm, or the statements can hold for all of them.

## Open problems

None so far.
