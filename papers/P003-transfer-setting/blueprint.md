# Blueprint of P003-transfer-setting

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:laws | definition | `Incognita.TransferBandits.unitBandits` | laws on `[0,1]`: probability measures on `ℝ` concentrated on `[0,1]`; `KL` is Mathlib's `InformationTheory.klDiv`; `kl(p,q)` is `klDiv (Ber((1:ℝ),0,p)) (Ber((1:ℝ),0,q))`; `δ_x` is `Measure.dirac x` |
| def:instance | definition | `Incognita.TransferBandits.unitBandits` | an instance is a Markov kernel `Kernel α ℝ` of `unitBandits α`; means `(ν a)[id]`; "suboptimal" is `∃ b, (ν a)[id] < (ν b)[id]` |
| def:source-space | definition | `Incognita.TransferBandits.SourceSpace`, `sourceMeasure`, `boxRestrict`, `boxSigma` | `Ω' = (ℕ → I) × (α → ℕ → ℝ)`, stacks from index `0` |
| def:size-rule | definition | `Incognita.TransferBandits.IsSizeRule`, `IsSourceStrategy` | |
| def:source-data | definition | `Incognita.TransferBandits.Source`, `sourceData`, `sourceLaw`, `sourceMean` | pairs (sizes, kept values, `0` outside the box) |
| def:learner | definition | `Incognita.TransferBandits.TransferAlgorithm`, `TransferAlgorithm.ofAlgorithm` | bandit algorithms are LML's `Learning.Algorithm Unit α ℝ` |
| def:game | definition | `Incognita.TransferBandits.stepKernel`, `onlineKernel`, `gameMeasure`, `sourceCount`, `onlineCount` | |
| def:drift | definition | `Incognita.TransferBandits.DriftBound`, `TwoSidedDriftBound`, `meanBand` | |
| def:consistency | definition | `Incognita.TransferBandits.IsConsistent`, `IsConsistentOnUnit` | |
| thm:main | frozen | (a) `Incognita.Statements.P003.divergence_decomposition`; (b) `Incognita.Statements.P003.lookahead_divergence` | proofs: `Incognita.P003.divergence_decomposition`, `Incognita.P003.lookahead_divergence`; look-ahead map `Incognita.TransferBandits.lookahead` |
| cor:fundamental | frozen | `Incognita.Statements.P003.fundamental_inequality` | proof: `Incognita.P003.fundamental_inequality` |
| def:prior-game | definition | `Incognita.TransferBandits.PriorStrategy`, `PriorStrategy.state`, `PriorStrategy.counts` | |
| def:stopped-game | definition | `Incognita.TransferBandits.PriorStrategy.histSigma`, `PriorStrategy.IsStoppingTime`, `PriorStrategy.stoppedCounts` | |
| lem:prior-game | frozen | (a) `Incognita.Statements.P003.constSize_isSizeRule`; (b) `Incognita.Statements.P003.priorCounts_isSizeRule` | constant map `Incognita.TransferBandits.constSize` |
| lem:lookahead | frozen | `Incognita.Statements.P003.lookahead_not_isSizeRule` | |
| prop:stopped-games | frozen | (a) `Incognita.Statements.P003.stoppedCounts_isSizeRule`; (b) `Incognita.Statements.P003.two_arms_sizeRule_eq_stoppedCounts`; (c) `Incognita.Statements.P003.cyclicSize_not_stoppedCounts` | cyclic map `Incognita.TransferBandits.cyclicSize` |
| lem:learner-exclusion | frozen | `Incognita.Statements.P003.learner_exclusion` | |
| prop:drift | frozen | (a) `Incognita.Statements.P003.drift_of_twoSided`; (b) `…drift_of_mem_meanBand`; (c) `…drift_meanBand_inclusions`; (d) `…drift_all_pairs`; (e) `…drift_witness_exclusion` | |
| prop:classes | frozen | (a) `Incognita.Statements.P003.isConsistent_anti`; (b) `Incognita.Statements.P003.isConsistent_one` | |
| prop:witness | frozen | `Incognita.Statements.P003.ofAlgorithm_isConsistent` (first sentence); `Incognita.Statements.P003.ucb_isConsistentOnUnit` (UCB); `Incognita.Statements.P003.exists_isConsistent` ("`𝒞_L ≠ ∅`") | UCB is LML's `Bandits.ucbAlgorithm K c` |
| prop:exclusion | frozen | `Incognita.Statements.P003.followSource_not_isConsistent` | `π^tr` is `Incognita.TransferBandits.TransferAlgorithm.followSource`; superseded by `followSource_not_isConsistent_v2` (SC1: sizes `0` allowed) |
| prop:exclusion (SC1) | frozen | `Incognita.Statements.P003.followSource_not_isConsistent_v2` | correction SC1: the sizes of the second claim are positive on every arm; witness `Incognita.P003.followSource_not_isConsistent_v2_satisfiable`; proof: `Incognita.P003.followSource_not_isConsistent_v2` |
| cite:GMS19-Lemma1 | lemma | (added by prove): `Incognita.klDiv_bernoulliMeasure_integral_le` | `Incognita/ForLML/InformationTheory/KullbackLeibler/Bernoulli.lean`; from LMLExplore's `klBer_integral_le_klDiv` (data processing to the Bernoulli law of the mean) and Mathlib's `klDiv_map_le` |
| lem:kl-neg | frozen | `Incognita.Statements.P003.kl_neg` | proof: `Incognita.P003.kl_neg` (pointwise bound `Incognita.P003.mul_ofReal_max_neg_log_le`); witness `Incognita.P003.kl_neg_satisfiable`; not used by the Lean proof of prop:source-kl, which uses instead the integrability of the log-likelihood ratio when `KL(ν'_k, ν₂'_k) < ∞` (Mathlib's `klDiv_ne_top_iff`) and treats `KL = ∞` separately (formalisation.tex, flem:source-kl-top) |
| lem:source-law | frozen | `Incognita.Statements.P003.source_law` | proof: `Incognita.P003.source_law` (`g_n(x)` is the uniform measure of the section at `x` of the event `{N' = n}` of `𝒢_n`); witness `Incognita.P003.source_law_satisfiable`; `Incognita/TransferBandits/SourceLaw.lean` already proves the density form `Incognita.TransferBandits.sourceLaw_eq_withDensity` and `map_boxRestrict_sourceMeasure`, `pi_pi_eq_withDensity` (from Tau Ceti's `TauCeti.pi_withDensity`), `sourceMeasure_preimage_boxRestrict`, `sourceData_eq_of_eq`, `measurable_sourceDensity` |
| lem:wald | frozen | `Incognita.Statements.P003.wald_lintegral` (nonnegative part); `Incognita.Statements.P003.wald_integral` (integrable real part) | proofs: `Incognita.P003.wald_lintegral`, `Incognita.P003.wald_integral` (measurable modification of `φ`: `Incognita.P003.sum_range_ae_eq_of_ae_eq`); witnesses `wald_lintegral_satisfiable`, `wald_integral_satisfiable`; already proved in library generality in `Incognita/TransferBandits/Wald.lean` (`lintegral_sum_range_sizeRule`) and `SourceKL.lean` (`integrable_sum_range_sizeRule`, `integral_sum_range_sizeRule`) |
| prop:source-kl | frozen | `Incognita.Statements.P003.source_kl` | proof: `Incognita.P003.source_kl`; witness `Incognita.P003.source_kl_satisfiable`; already proved in library generality as `Incognita.TransferBandits.klDiv_sourceLaw` in `Incognita/TransferBandits/SourceKL.lean` (formalisation.tex, flem:source-kl-top and formal route to prop:source-kl) |
| lem:mixture | frozen | `Incognita.Statements.P003.mixture_over_source` | proof: `Incognita.P003.mixture_over_source`; witness `Incognita.P003.mixture_over_source_satisfiable`; `E_P[N'_k] = E_(ν')[N'_k]` is `Incognita.TransferBandits.lintegral_sourceCount_gameMeasure` (`SourceKL.lean`), the general identity is Mathlib's `Measure.lintegral_compProd`, and for `π^σ` and `f = N_k(T)` `Incognita.TransferBandits.integral_onlineCount_gameMeasure_ofAlgorithm` (`LMLHistory.lean`) |
| lem:lml-history | frozen | `Incognita.Statements.P003.lml_history_condDistrib` (first paragraph); `Incognita.Statements.P003.lml_history_isAlgEnvSeq` (second paragraph) | proofs: `Incognita.P003.lml_history_condDistrib` (induction on `T`, joint law of `H_T` and round `T` by `Measure.compProd_assoc'`); `Incognita.P003.lml_history_isAlgEnvSeq` (LML's conditional laws through `HasCondDistrib.comp_right`, the law of the history from `onlineKernel_ofAlgorithm_apply`); witnesses `lml_history_condDistrib_satisfiable`, `lml_history_isAlgEnvSeq_satisfiable`; identifies `onlineKernel` with LML's `trajMeasure`; `Incognita/TransferBandits/LMLHistory.lean` already has `onlineKernel_ofAlgorithm_apply`, `onlineKernel_ofAlgorithm`, and `OnlineKL.lean` has `onlineKernel_apply_eq_map_trajMeasure`, no clamping (decision 7) |
| lem:online-kl | frozen | `Incognita.Statements.P003.online_kl` | proof: `Incognita.P003.online_kl`; witness `Incognita.P003.online_kl_satisfiable`; `Incognita/TransferBandits/OnlineKL.lean` already proves `klDiv_onlineKernel_apply` (inner identity, every `s`) and `klDiv_gameMeasure_eq_add` (with the chain rule) |
| lem:prior-game (a) | proof | `Incognita.P003.constSize_isSizeRule` | `Incognita/P003/Drift.lean`, from `isSizeRule_constSize` |
| lem:prior-game (b) | proof | `Incognita.P003.priorCounts_isSizeRule` | `Incognita/P003/PriorGame.lean`; the case `τ ≡ T'` of prop:stopped-games (a) |
| prop:stopped-games (a) | proof | `Incognita.P003.stoppedCounts_isSizeRule` | `Incognita/P003/PriorGame.lean`; from `Incognita.TransferBandits.isSizeRule_of_eqOn_box` (a measurable size map whose event `{N' = n}` only reads the box of `n` is a size rule: `{N' = n}` is the preimage of itself under the `𝒢_n`-measurable map `ω ↦ ω̂`, box of `n` kept, `0` outside) and the lemmas `Incognita.TransferBandits.PriorStrategy.*` of `Incognita/TransferBandits/SizeRules.lean`: `measurable_state`, `sum_state_fst`, `measurable_stoppedCounts`, `stoppedCounts_eq_of_eqOn_box` (the game reads only the box of its counts) |
| prop:stopped-games (b) | proof | `Incognita.P003.two_arms_sizeRule_eq_stoppedCounts` | `Incognita/P003/TwoArms.lean`, the paper's proof (formalisation.tex, flem:stack-of-history, flem:separating): `exists_separating` (Step 1, Mathlib's `AnalyticSet.measurablySeparable` and `MeasurableSet.analyticSet_image`), `exists_stack_of_history`, `state_fst_eq_card`, `Incognita.TransferBandits.eq_of_boxRestrict_eq` (`SizeRules.lean`); the stopping time is `τ = ∑_k N'_k`, and `{τ = r} = {N' = C(r)}` is read on the randomisation and the history |
| prop:stopped-games (c), first part | lemma | `Incognita.P003.isSizeRule_cyclicSize`, `Incognita.P003.sum_cyclicSize_le` | `Incognita/P003/Cyclic.lean`; via `Incognita.TransferBandits.isSizeRule_of_eqOn_box`; the impossibility part of (c) is `Incognita.P003.cyclicSize_not_stoppedCounts` (next row) |
| prop:stopped-games (c) | proof | `Incognita.P003.cyclicSize_not_stoppedCounts` | `Incognita/P003/CyclicLaw.lean`, the paper's proof: `map_sourceMeasure_eval`, `map_fst_sourceMeasure` (the randomisation has the same law under every `ν'`), `state_fst_mono`, `state_one_fst_act`; Dirac instances `δ_1` on one arm, `δ_0` elsewhere |
| lem:lookahead | proof | `Incognita.P003.lookahead_not_isSizeRule` | `Incognita/P003/Exclusions.lean`; the event `{N^la = 𝟏_{a₁}}` is not in `𝒢_{𝟏_{a₁}}` (two points with the same box, `boxRestrict_eq_of_le_one`) |
| lem:learner-exclusion | proof | `Incognita.P003.learner_exclusion` | `Incognita/P003/Exclusions.lean`; same two points, same source data |
| prop:drift (a)–(e) | proof | `Incognita.P003.drift_of_twoSided`, `…drift_of_mem_meanBand`, `…drift_meanBand_inclusions`, `…drift_all_pairs`, `…drift_witness_exclusion` | `Incognita/P003/Drift.lean`; means in `[0,1]`: `Incognita.TransferBandits.mean_mem_Icc`, `Incognita.TransferBandits.abs_mean_sub_mean_le_one` (`Incognita/TransferBandits/Means.lean`); counterexamples are constant Dirac kernels |
| prop:classes (a)–(b) | proof | `Incognita.P003.isConsistent_anti`, `Incognita.P003.isConsistent_one` | `Incognita/P003/Drift.lean`; `meanBand_mono`, `meanBand_eq_of_one_le`, `isConsistent_of_le`, `isConsistent_iff_of_one_le`, all in `Incognita.TransferBandits` (`Incognita/TransferBandits/Means.lean`) |
| prop:witness | proof | `Incognita.P003.ofAlgorithm_isConsistent`, `Incognita.P003.ucb_isConsistentOnUnit`, `Incognita.P003.exists_isConsistent` | `Incognita/P003/SourceIgnoring.lean` (formalisation.tex, formal route to prop:witness); UCB via `Incognita.isConsistent_ucbAlgorithm_unit` (`Incognita/ForLML/Online/Bandit/Algorithms/Regret/UCB.lean`: LML's regret bound, Hoeffding's lemma, `log (n+1) ≤ 2 log n`) and `LMLExplore.Bandits.IsConsistent.isConsistentOnUnit`; `𝒞_L ≠ ∅` on any finite arm type via LMLExplore's KL-UCB (`Incognita.TransferBandits.Relations.isConsistentOnUnit_klucb`), since LML's UCB lives on `Fin K` |
| prop:exclusion | proof | `Incognita.P003.followSource_not_isConsistent` | `Incognita/P003/FollowSource.lean` (formalisation.tex, formal route to prop:exclusion); `ae_onlineKernel_followSource` (`π^tr` pulls `followSourceArm s` at every round), `integral_onlineCount_followSource_zero`; the Lean proof uses the deterministic sizes `0` (fallback arm) instead of the paper's sizes `1` |
| prop:exclusion (SC1) | proof | `Incognita.P003.followSource_not_isConsistent_v2` | `Incognita/P003/FollowSource.lean` (formalisation.tex, flem:followSource-one and formal route to prop:exclusion); `integral_onlineCount_followSource` (`E[N_a(T)] = T · P(π^tr chooses a)` under every size map), `followSourceArm_sourceData_one`, `measure_zero_le_sourceLaw_followSourceArm`; the paper's sizes `1`, with one Bernoulli arm `ν_b = Ber(1/2)` and `δ_0` elsewhere instead of the paper's two Bernoulli arms, and `c = 1`; the first claim is that of `followSource_not_isConsistent` |
| thm:main (a) | proof | `Incognita.P003.divergence_decomposition` | `Incognita/P003/Divergence.lean`, the paper's proof: `klDiv_gameMeasure_eq_add` (chain rule and lem:online-kl), `klDiv_sourceLaw` (prop:source-kl), `lintegral_sourceCount_gameMeasure` (lem:mixture) |
| cor:fundamental | proof | `Incognita.P003.fundamental_inequality` | `Incognita/P003/Divergence.lean`: `Incognita.klDiv_bernoulliMeasure_integral_le` (cite:GMS19-Lemma1) and thm:main (a) |
| thm:main (b) | proof | `Incognita.P003.lookahead_divergence` | `Incognita/P003/Lookahead.lean` (formalisation.tex, flem:lookahead-data and formal route to thm:main (b)); chain rule `klDiv_compProd_left` (Mathlib), tensorization `TauCeti.klDiv_prod_prod`, `LMLExplore.klBer_eq_zero_iff`, `LMLExplore.klBer_ne_top_iff` |
| def:source-space (SC2) | definition | `Incognita.TransferBandits.unitSourceSpace`, `unitSourceMeasure` | the paper's `Ω'` (stacks with values in `[0,1]`) and its law; decision 15 |
| def:size-rule (SC2) | definition | `Incognita.TransferBandits.IsUnitSizeRule` | size rules on the paper's `Ω'` |
| def:stopped-game (SC4) | definition | `Incognita.TransferBandits.PriorStrategy.IsUnitStoppingTime`, `PriorStrategy.unitStoppedCounts` | stopping times defined on the paper's `Ω'` |
| thm:main (a), prop:stopped-games (b), lem:lookahead (SC2) | frozen | `Incognita.Statements.P003.isUnitSizeRule_iff_exists_isSizeRule` | the size rules of the paper are the restrictions of the size rules on the real stacks; witness `Incognita.P003.isUnitSizeRule_iff_exists_isSizeRule_satisfiable` |
| lem:lookahead, thm:main (b) (SC2) | frozen | `Incognita.Statements.P003.lookahead_not_isUnitSizeRule` | witness `Incognita.P003.lookahead_not_isUnitSizeRule_satisfiable` |
| prop:stopped-games (b) (SC2) | frozen | `Incognita.Statements.P003.two_arms_unitSizeRule_eq_stoppedCounts` | witness `Incognita.P003.two_arms_unitSizeRule_eq_stoppedCounts_satisfiable` |
| lem:learner-exclusion (SC3) | frozen | `Incognita.Statements.P003.learner_exclusion_unit` | witness `Incognita.P003.learner_exclusion_unit_satisfiable` |
| prop:stopped-games (a) (SC4) | frozen | `Incognita.Statements.P003.unitStoppedCounts_isUnitSizeRule` | witness `Incognita.P003.unitStoppedCounts_isUnitSizeRule_satisfiable` |
| prop:stopped-games (c) (SC4) | frozen | `Incognita.Statements.P003.cyclicSize_not_unitStoppedCounts` | witness `Incognita.P003.cyclicSize_not_unitStoppedCounts_satisfiable` |
| thm:main (a), prop:stopped-games (b), lem:lookahead (SC2) | proof | `Incognita.P003.isUnitSizeRule_iff_exists_isSizeRule` | `Incognita/P003/UnitStacks.lean`; the truncation `ρ` of the stacks to `[0,1]` (`Incognita.TransferBandits.exists_unitRetraction`, `Incognita/TransferBandits/UnitRetraction.lean`) is measurable from `𝒢_n` to its trace, so `N ∘ ρ` is a size rule (`IsUnitSizeRule.comp_retraction`) |
| lem:lookahead, thm:main (b) (SC2) | proof | `Incognita.P003.lookahead_not_isUnitSizeRule` | `Incognita/P003/Exclusions.lean`; the two points of the paper's proof have their stacks in `[0,1]` (`two_points_mem_unitSourceSpace`); `lookahead_not_isSizeRule` now follows from it |
| prop:stopped-games (b) (SC2) | proof | `Incognita.P003.two_arms_unitSizeRule_eq_stoppedCounts` | `Incognita/P003/UnitStacks.lean`; `two_arms_sizeRule_eq_stoppedCounts` for `N ∘ ρ`, which has the same totals as `N` |
| lem:learner-exclusion (SC3) | proof | `Incognita.P003.learner_exclusion_unit` | `Incognita/P003/Exclusions.lean`; same two points; `learner_exclusion` now follows from it |
| prop:stopped-games (a) (SC4) | proof | `Incognita.P003.unitStoppedCounts_isUnitSizeRule` | `Incognita/P003/UnitStacks.lean`; from `stoppedCounts_isSizeRule` and `Incognita.TransferBandits.PriorStrategy.exists_isStoppingTime_of_unit` (the strategy that truncates its history, stopped at `τ ∘ ρ`, has the same stopped counts on the stacks with values in `[0,1]`) |
| prop:stopped-games (c) (SC4) | proof | `Incognita.P003.cyclicSize_not_unitStoppedCounts` | `Incognita/P003/UnitStacks.lean`; from `cyclicSize_not_stoppedCounts`, `PriorStrategy.exists_isStoppingTime_of_unit` and `map_val_unitSourceMeasure` |

## Modelling decisions

Conventions fixed here for the roadmap TransferBandits (its Definitions table; "Lean: same
conventions as the BatchedBandits roadmap"). Files: `Incognita/TransferBandits/Setting.lean`,
`Consistency.lean`, `Examples.lean`, `PriorGame.lean`; checks in `Checks.lean`; witnesses in
`Incognita/P003/Witnesses.lean`.

1. **Arms.** A finite type `α` (`[Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]`,
   so every set of arms is measurable), with `2 ≤ Fintype.card α` in every statement (the paper's
   "Fix `K ≥ 2`", def:instance). The statements whose objects need no measurability on the arms
   (the five `drift_*` statements and `constSize_isSizeRule`) omit `[MeasurableSingletonClass α]`:
   they are then more general, and remain true, since every pair of instances their proofs need
   can be taken constant in the arm. Never `Fin K`, except for LML's UCB, which LML defines on
   `Fin K`. Where the paper uses arms `1, 2, 3` by name, the statements take distinct arms
   `a₁, a₂, a₃`; where it uses the order of `[K]` (`π^tr`: "the smallest arm", "arm `1`"), the
   arms are a finite linear order.
2. **Laws on `[0,1]` and instances.** As in LML and LMLExplore: a law on `[0,1]` is a probability
   measure on `ℝ` concentrated on `Set.Icc 0 1`, and an instance is a Markov kernel
   `ν : Kernel α ℝ` with `∀ a, ∀ᵐ x ∂(ν a), x ∈ Set.Icc 0 1` (`unitBandits α`, the paper's
   `𝒫^K`). The mean `m(P)` is the Bochner integral `P[id]`. `KL` is Mathlib's `klDiv`, which the
   paper states equals its `KL` (def:laws and the remark after it); `kl(p, q)` is the divergence
   between Mathlib's `Ber((1 : ℝ), 0, p)` and `Ber((1 : ℝ), 0, q)` with `p q : I`.
3. **Indices from 0.** The value `X'_{k,j}` (`j ≥ 1`) is `ω.2 k (j - 1)`; the box `B(n)` is
   `{(k, j) | j < n k}`; the round `t ≥ 1` is the round `t - 1`; an online history of `T` rounds
   is `Fin T → α × ℝ`; a learner's kernel of index `n` is the paper's `π_{n+1}`.
4. **Source space.** `SourceSpace α = (ℕ → I) × (α → ℕ → ℝ)`: the randomisation `U'` with values
   in `unitInterval` and law `volume^{⊗ℕ}` (the uniform law), and the stacks, with law
   `⊗_{k,j} ν'_k` (`Measure.infinitePi`, nested). The stacks are real-valued (the LML convention),
   with laws concentrated on `[0,1]`; the paper's `Ω'` is the subset where the stacks lie in
   `[0,1]`, which has full measure.
5. **Box σ-algebras.** `𝒢_n = boxSigma n`, the σ-algebra generated by `ω ↦ (U', (X'_{k,j})_{j < n_k})`
   (`MeasurableSpace.comap` of the restriction to the box). A size rule (`IsSizeRule`) is a
   measurable `N' : SourceSpace α → α → ℕ` with `{N' = n} ∈ 𝒢_n` for every `n`. A source strategy
   is `ρ : ℕ → SourceSpace α → α → ℕ` with every `ρ T` a size rule; the paper indexes horizons
   from `1`; the value at `T = 0` plays no role (asymptotic statements), and every strategy of the
   paper extends to one.
6. **Source data.** The paper's `𝒮 = ⨆_n [0,1]^{B(n)}` (a sigma type) is represented by
   `Source α = (α → ℕ) × (α → ℕ → ℝ)`: `D = (N', x)` with `x k j = X'_{k,j}` for `j < N'_k` and `0`
   outside the box (`sourceData`). The map from the disjoint union to this representation is a
   measurable injection with a measurable inverse on its (measurable) range, so the laws of `D`,
   their divergences and the transfer learners (kernels on `𝒮`, extended by composition with the
   inverse) correspond; the masked coordinates are a function of the sizes and carry no
   information. This avoids dependent types in every later proof.
7. **Learners.** `TransferAlgorithm α`: for each round `n`, a Markov kernel from
   `Source α × (Fin n → α × ℝ)` to `α` (the paper's kernels from `𝒮 × ℋ_{t-1}`). Rewards are
   real-valued, as in LML; the paper's kernels on `([K] × [0,1])^{t-1}` extend to real histories
   by clamping (lem:lml-history does this), and every kernel on real histories restricts to
   `[0,1]`-histories, which have full measure, so the laws of the game agree. Bandit algorithms
   (`σ`) are LML's `Learning.Algorithm Unit α ℝ`; `π^σ = TransferAlgorithm.ofAlgorithm σ`.
8. **Law of the game.** Literal composition products, as in def:game: `stepKernel π ν n =
   π_n ⊗ₖ ν` (the reward drawn from `ν` at the action), `onlineKernel π ν T` the iterated product
   `Q^t = Q^{t-1} ⊗ (π_t ⊗ ν)` from the Dirac mass at the empty history (the history of `t + 1`
   rounds assembled by LML's `MeasurableEquiv.finSuccProd`), and
   `gameMeasure ν' N' ν π T = sourceLaw ν' N' ⊗ₘ onlineKernel π ν T`. LML's `trajMeasure` is not
   used for transfer learners: the paper defines `κ^T` as this product, and lem:lml-history
   (a `prove` task) identifies it with LML's law, so that LML's divergence decomposition
   (`Learning.IsAlgEnvSeq.klDiv_map_history_bandit`) applies. For a bandit algorithm `σ`, the law
   `Q^T_{σ,ν}` of def:consistency is LML's `trajMeasure σ (Environment.bandit ν)` (its first `T`
   rounds), which is what lem:lml-history says it is.
9. **Counts and expectations.** `N'_k` is `sourceCount k` on the source data (and `N' ω k` under
   `P'_{ν'}`), `N_k(T)` is `onlineCount k` on the online history (and LML's `pullCount IT.action k T`
   for bandit algorithms). In thm:main and cor:fundamental the expectations are lower integrals in
   `ℝ≥0∞`, where `0 * ∞ = 0` (the paper's convention); in the consistency notions they are Bochner
   integrals in `ℝ` of bounded counts, divided by `(T : ℝ) ^ c`, with `Tendsto … atTop (𝓝 0)`.
10. **Drift conditions and `𝒞_L`.** `L : α → ℝ`, positive in every statement (the paper's
    `L ∈ (0,∞)^K`). `𝒫_L = meanBand L` contains its pairs of `𝒫^K × 𝒫^K` only. `IsConsistent L π`
    is def:consistency verbatim: every pair of `𝒫_L`, every source strategy, every suboptimal arm,
    every `c > 0`. `IsConsistentOnUnit σ` is the paper's consistency of a bandit algorithm on
    `𝒫^K` (pull counts, not regret; LMLExplore's `IsConsistent` is regret-based, and
    `LMLExplore.Bandits.IsConsistent.isConsistentOnUnit` derives the first from the second).
11. **Prior games.** `PriorStrategy α`: one measurable map
    `(ℕ → I) × (Fin r → α × ℝ) → α` for every round `r : ℕ` (the game over `T'` rounds uses
    `r < T'`; the paper's family `(α_r)_{r ≤ T'}` extends arbitrarily). `state` computes the counts
    and the history recursively; the value observed at round `r` is the next unread value of the
    stack, `X'_{A'_r, C_{A'_r}(r)}` (0-based index `C_{A'_r}(r - 1)`). `𝓕'_r = histSigma g r`;
    a stopping time is `IsStoppingTime g T' τ`.
12. **Statements with several claims.** A node with items gets one theorem per item (prop:drift,
    prop:classes, prop:stopped-games, lem:prior-game, thm:main); a claim of a single item with
    several conclusions (thm:main (b), prop:drift (c)) is one conjunction. prop:witness has three
    sentences, one theorem each. lem:lookahead repeats a part of thm:main (b) and is frozen on its
    own, since it is a node.
13. **Not reused.** No existing object of LML, LMLExplore or Mathlib models a source phase, size
    rules (stopping points of a multiparameter filtration) or the class `𝒞_L`; LML's
    `IsAlgEnvSeq` could carry the source data as the observation of round `0`, but then the
    history of `0` rounds forgets it (thm:main includes `T = 0`), hence decision 8.
14. **Appendix B lemmas (`lem:kl-neg` through `lem:online-kl`).** Frozen with no new definitions:
    - `kl_neg` (`lem:kl-neg`): takes arbitrary probability measures `P ≪ Q` on a measurable space
      `Ω` (def:laws); `(log r)⁺` and `(log r)⁻` are `max (llr P Q x) 0` and `max (-llr P Q x) 0`
      integrated via `ENNReal.ofReal`; "the integral defining `KL(P, Q)` exists in `[0, ∞]`" is
      stated as `∫⁻ (log r)⁻ ≤ 1/e`, `∫⁻ (log r)⁻ ≤ ∫⁻ (log r)⁺`, and `∫⁻ (log r)⁺ - ∫⁻ (log r)⁻ =
      klDiv P Q` in `ℝ≥0∞`.
    - `source_law` (`lem:source-law`): the box slice `𝒮_n` is `(a : α) → Fin (n a) → ℝ` (real
      stacks, 0-based indices, decisions 3 and 4) with product measure
      `Measure.pi fun a ↦ Measure.pi fun _ : Fin (n a) ↦ ν' a`; the event `{n} × G` in `Source α`
      is `{s | s.1 = n ∧ (fun a (j : Fin (n a)) ↦ s.2 a j) ∈ G}` (which has the same
      `sourceLaw ν' N`-measure as the image of `{n} × G`, since `sourceData N` puts `0` outside
      the box); `g_n` has values in `ℝ≥0∞` with `g_n x ≤ 1`.
    - `wald_lintegral` and `wald_integral` (`lem:wald`): split into the nonnegative `ℝ≥0∞`
      sentence (measurable `φ : ℝ → ℝ≥0∞`) and the integrable real sentence (`Integrable φ (ν' k)`,
      concluding both `Integrable` of the random sum and the Bochner integral identity, with
      `E_{ν'}[N'_k]` written as `(∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν')).toReal`).
    - `lml_history_condDistrib` and `lml_history_isAlgEnvSeq` (`lem:lml-history`): split into the
      two paragraphs of the lemma so each keeps its own universe-polymorphic probability space `Ω`.
      By decisions 2, 7 and 8, `ν ∈ unitBandits α` already takes values in `ℝ` and `σ` is already
      an LML `Algorithm Unit α ℝ`, so no reward-clamping map `c` or inclusion `ι_t` is needed,
      `Q^T_{σ,ν}` is `onlineKernel (TransferAlgorithm.ofAlgorithm σ) ν T s`, and `j_T⁻¹` is
      `pairsHist`. Conditional laws use Mathlib's `HasCondDistrib`. In `lml_history_isAlgEnvSeq`,
      `ν ∈ 𝒫^K` is split into `[IsMarkovKernel ν]` and `∀ a, ∀ᵐ x ∂(ν a), x ∈ Set.Icc 0 1` so that
      `Environment.bandit ν` elaborates directly.
    - `source_kl`, `mixture_over_source`, `online_kl` follow the same conventions as
      `divergence_decomposition`. Statements that do not use `onlineCount` (`source_law`,
      `wald_lintegral`, `wald_integral`, `source_kl`, `lml_history_condDistrib`,
      `lml_history_isAlgEnvSeq`) omit `[MeasurableSingletonClass α]` (decision 1).
15. **The paper's own source space (SC2, SC3, SC4).** Decision 4 takes real stacks. This changes
    nothing in the statements about laws (`Ω'` has full measure), but it does change those that
    quantify over maps on `Ω'` pointwise: "not a size rule", "for every size rule", "for every
    stopping time", "for every `ω ∈ Ω'`". For them `Incognita/TransferBandits/UnitStacks.lean`
    defines the paper's `Ω'` as the subset `unitSourceSpace α` of `SourceSpace α`, and size rules,
    stopping times, stopped counts and the law on it. The σ-algebras `𝒢_n` and `𝓕'_r` of `Ω'` are
    the traces (`MeasurableSpace.comap Subtype.val`) of `boxSigma n` and `histSigma g r`: a
    σ-algebra generated on a subset by restricted maps is the trace of the one they generate. The
    law is `(sourceMeasure ν').comap Subtype.val`; it is a probability measure with image
    `sourceMeasure ν'` for `ν' ∈ 𝒫^K` (`isProbabilityMeasure_unitSourceMeasure`,
    `map_val_unitSourceMeasure`). Checks in `UnitStacksChecks.lean`. A paper strategy
    `α_r : [0,1]^ℕ × ([K] × [0,1])^{r-1} → [K]` is still a `PriorStrategy α`, since it extends to
    real histories by truncation and the game on `Ω'` reads only `[0,1]`-valued histories.
    Statements proved for every size rule on the real stacks apply to those of the paper by
    `isUnitSizeRule_iff_exists_isSizeRule`; lem:prior-game and the first part of
    prop:stopped-games (c) restrict from the real stacks (`IsSizeRule.isUnitSizeRule`).
    Proof idea for `prove`: with the truncation `c : SourceSpace α → Ω'` of the stacks, the
    extension of `N` is `N ∘ c`; for a stopping time `τ` of `g`, take `g'` = `g` on truncated
    histories and `τ ∘ c`: the state of `g'` at `ω` has the counts of `g` at `c ω`, and its
    truncated history is that of `g` at `c ω`.

## Back-translations

Read from the Lean alone (definitions unfolded), then compared with the paper's node.

- **`divergence_decomposition`** (thm:main (a)). For a finite type `α` of arms with at least two
  elements, a measurable `N : (ℕ → I) × (α → ℕ → ℝ) → (α → ℕ)` such that each event `{N = n}` is
  determined by the randomisation and the values `ω.2 a j`, `j < n a`, a transfer learner `π`, a
  horizon `T` and four Markov kernels `ν, ν', ν₂, ν₂'` whose laws are concentrated on `[0,1]`,
  if `∫⁻ N(·) a d(P'_{ν'}) < ∞` for every arm, then the KL divergence between the law
  `P'_{ν'}∘D⁻¹ ⊗ κ^T_{π,ν}` and `P'_{ν₂'}∘D⁻¹ ⊗ κ^T_{π,ν₂}` equals
  `∑_a E[sizes a] KL(ν' a, ν₂' a) + ∑_a E[pulls of a] KL(ν a, ν₂ a)`, expectations under the first
  law, in `ℝ≥0∞`. Differences: none of substance; `(ν̃, ν̃')` renamed `(ν₂, ν₂')`; the
  representations of decisions 4, 6, 7.
- **`lookahead_divergence`** (thm:main (b)). With `N^la(ω) a₁ = 1` if `ω.2 a₁ 1 > 1/2` and `2`
  otherwise, `0` on the other arms: `N^la` is measurable, bounded, not a size rule; for `p ≠ q` in
  `(0,1)`, any learner, horizon and target instance `ν ∈ 𝒫^K`, if `ν' ∈ 𝒫^K` with
  `ν' a₁ = Ber(p)`, `ν₂' a₁ = Ber(q)` and `ν₂' = ν'` elsewhere, the divergence of the two laws of
  the game (same target `ν`) is `2 kl(p,q)`, the right-hand side of eq:main is `(2 - p) kl(p,q)`,
  and `(2 - p) kl(p,q) < 2 kl(p,q)`. Differences: arm `1` is any arm `a₁`; the paper asks the
  `[0,1]` hypothesis of `ν'_2, …, ν'_K` only (for `ν'_{a₁} = Ber(p)` it holds anyway).
- **`fundamental_inequality`** (cor:fundamental). Under the hypotheses of
  `divergence_decomposition`, for every measurable `Z` on (source data, history) with values in
  `[0,1]`, `kl(E_P Z, E_{P₂} Z) ≤ ∑_a E_{P'_{ν'}}[N a] KL(ν' a, ν₂' a) + ∑_a E_P[pulls of a]
  KL(ν a, ν₂ a)`, where `kl(x, y)` is the divergence between Bernoulli laws and the integrals are
  sent to `[0,1]` by `projIcc` (the identity there). Differences: none.
- **`constSize_isSizeRule`** (lem:prior-game (a)). A constant map is a size rule. Same.
- **`priorCounts_isSizeRule`** (lem:prior-game (b)). For every prior strategy and `T'`, the counts
  after `T'` rounds form a size rule, and each is at most `T'`. Same.
- **`lookahead_not_isSizeRule`** (lem:lookahead). The look-ahead map is measurable, bounded, and
  not a size rule. Same.
- **`stoppedCounts_isSizeRule`** (prop:stopped-games (a)). For a stopping time `τ ≤ T'` of the
  prior game (`{τ = r}` determined by the randomisation and the first `r` rounds), the counts after
  `τ` rounds form a size rule with total at most `T'`. Same.
- **`two_arms_sizeRule_eq_stoppedCounts`** (prop:stopped-games (b)). With exactly two arms, a size
  rule whose total is bounded is, at every point, the stopped counts of some prior strategy with a
  stopping time of the game over `sSup (range (total))` rounds. Same (the supremum is attained).
- **`cyclicSize_not_stoppedCounts`** (prop:stopped-games (c)). With three distinct arms among at
  least three, the cyclic map is a size rule with total at most `3`, and no `T'`, prior strategy
  and stopping time give stopped counts whose law under `P'_{ν'}` equals that of the cyclic map for
  every `ν' ∈ 𝒫^K`. Same.
- **`learner_exclusion`** (lem:learner-exclusion). For the sizes `1` on `a₁` and `0` elsewhere,
  no measurable real function of the source data equals `ω.2 a₁ 1` at every point, and no transfer
  learner's first kernel, on the source data and the empty history, is `δ_{a₁}` when
  `ω.2 a₁ 1 > 1/2` and `δ_{a₂}` otherwise, at every point. Difference: `f` is real-valued rather
  than `[0,1]`-valued, because the Lean stacks are real-valued (with `[0,1]`-valued `f` the claim
  would be trivially true at points where `ω.2 a₁ 1 ∉ [0,1]`); the content, `D` does not determine
  `X'_{1,2}`, is the same.
- **`drift_of_twoSided`**, **`drift_of_mem_meanBand`**, **`drift_meanBand_inclusions`**,
  **`drift_all_pairs`**, **`drift_witness_exclusion`** (prop:drift (a)–(e)). Read literally, with
  the sets of pairs restricted to `𝒫^K × 𝒫^K` and inclusions written as implications. Same.
- **`isConsistent_anti`** (prop:classes (a)). For positive `L ≤ L'`, the set of learners of
  `𝒞_{L'}` is contained in that of `𝒞_L`. Same.
- **`isConsistent_one`** (prop:classes (b)). `𝒞_L = 𝒞_𝟏` for `L ≥ 𝟏`; a learner is in `𝒞_L` for
  every positive `L` iff it is in `𝒞_𝟏`; and it is in `𝒞_𝟏` iff the condition of def:consistency
  holds for every pair of `𝒫^K × 𝒫^K`. Same.
- **`ofAlgorithm_isConsistent`** (prop:witness). If an LML bandit algorithm has
  `E[N_a(T)]/T^c → 0` on every `[0,1]` instance, every suboptimal arm and every `c > 0`, its
  source-ignoring learner is in `𝒞_𝟏` and in every `𝒞_L`. Same.
- **`ucb_isConsistentOnUnit`** (prop:witness). LML's `ucbAlgorithm K c` with `K ≥ 2` and
  `c > 1/2` is consistent on `𝒫^K` in that sense. Same (LML's UCB, as the paper says).
- **`exists_isConsistent`** (prop:witness). For every positive `L`, some transfer learner is in
  `𝒞_L`. Same.
- **`followSource_not_isConsistent`** (prop:exclusion). On a finite linear order of arms (at
  least two), the learner that always pulls the smallest arm maximising the source empirical means
  (when every arm has a source value; otherwise the smallest arm) is in no `𝒞_L`, and some
  `ν ∈ 𝒫^K`, constant sizes `n`, suboptimal arm `a` and `c > 0` give
  `E[N_a(T)]/T^c ↛ 0` for the game with source `ν' = ν` and sizes `n`. Superseded (SC1): the
  sizes `n` may be `0`, and then `π^tr` receives no source data and is the constant learner of the
  smallest arm, which is not the paper's claim.
- **`followSource_not_isConsistent_v2`** (prop:exclusion, correction SC1). On a finite linear
  order `α` of arms with at least two elements (and measurable singletons), the learner
  `followSource`, which at every round deterministically pulls the smallest arm maximising the
  source empirical means when every arm has at least one source value, and the smallest arm
  otherwise, satisfies: (1) for every `L : α → ℝ` with `L a > 0` for all `a`, it is not in
  `IsConsistent L`; (2) there are a kernel `ν` with laws on `[0,1]`, sizes `n : α → ℕ` with
  `n k ≥ 1` for every arm `k`, an arm `a` whose mean is below that of some arm `b`, and `c > 0`
  such that `T ↦ E[N_a(T)] / T^c` does not tend to `0`, where the expectation is under the game
  with source law `ν`, the constant size rule `n` at every horizon, target `ν` and learner
  `followSource`. Differences with the paper's node: "deterministic source sizes" is read, as the
  paper's proof uses it, as sizes known in advance and positive on every arm, so that `π^tr`
  receives source data on every arm and follows it (with `n = 0` the claim would be about a
  constant learner, SC1); a deterministic strategy is written as the constant size rule
  `constSize n` at every horizon; arms and arm `1` as in decision 1. Otherwise the same.
- **`kl_neg`** (`lem:kl-neg`). For probability measures `P ≪ Q` on a measurable space `Ω`, writing
  `llr P Q` for `x ↦ log (P.rnDeriv Q x).toReal`: (1) `∫⁻ x, ENNReal.ofReal (max (-llr P Q x) 0) ∂P
  ≤ ENNReal.ofReal (1 / Real.exp 1)`, (2) that integral is at most
  `∫⁻ x, ENNReal.ofReal (max (llr P Q x) 0) ∂P`, and (3) the difference of the positive-part and
  negative-part `ℝ≥0∞`-integrals equals `klDiv P Q`. Differences with the paper's node:
  "so the integral defining `KL(P, Q)` exists in `[0, ∞]`" is spelled out explicitly as the
  nonnegativity inequality (2) and the equality (3) with Mathlib's `klDiv P Q` (as noted after
  def:laws); `log (dP/dQ)` is Mathlib's `llr P Q` (equal `P`-a.e. since `P ≪ Q`).
- **`source_law`** (`lem:source-law`). For a finite arm type `α` with at least two elements, a
  size rule `N` and `n : α → ℕ`, there is a measurable `g : ((a : α) → Fin (n a) → ℝ) → ℝ≥0∞`
  bounded by `1` (independent of `ν'`) such that for every `ν' ∈ unitBandits α` and every
  measurable `G ⊆ (a : α) → Fin (n a) → ℝ`, the `sourceLaw ν' N`-measure of
  `{s | s.1 = n ∧ (fun a j ↦ s.2 a j) ∈ G}` equals `∫⁻ x in G, g x` against the product measure
  `Measure.pi fun a ↦ Measure.pi fun _ : Fin (n a) ↦ ν' a`. Differences: stacks are real-valued
  and `0`-indexed (decisions 3, 4); `{n} × G` is represented in `Source α` by restricting the
  coordinates inside the box (decision 6); `g` has codomain `ℝ≥0∞` bounded by `1`.
- **`wald_lintegral`** (`lem:wald`, first sentence). For a finite arm type `α` with at least two
  elements, a size rule `N`, `ν' ∈ unitBandits α`, an arm `k` and a measurable `φ : ℝ → ℝ≥0∞`,
  `∫⁻ ω, ∑ j ∈ Finset.range (N ω k), φ (ω.2 k j) ∂(sourceMeasure ν') =
  (∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν')) * ∫⁻ x, φ x ∂(ν' k)`. Differences: `0`-based stack
  indices and real-valued stacks (decisions 3, 4).
- **`wald_integral`** (`lem:wald`, second sentence). Under the same setting, if
  `∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞` and `φ : ℝ → ℝ` is integrable under `ν' k`, then
  `ω ↦ ∑ j ∈ Finset.range (N ω k), φ (ω.2 k j)` is integrable under `sourceMeasure ν'` and its
  Bochner integral equals `(∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν')).toReal * ∫ x, φ x ∂(ν' k)`.
  Differences: `0`-based real stacks; `Integrable φ (ν' k)` encodes `ν' k`-a.e. measurability and
  `∫ |φ| dν'_k < ∞`; "with finite terms" is expressed by `Integrable` of the random sum together
  with the Bochner-integral identity.
- **`source_kl`** (`prop:source-kl`). For a finite arm type `α` with at least two elements, a size
  rule `N`, `ν', ν₂' ∈ unitBandits α` with `∫⁻ ω, (N ω a : ℝ≥0∞) ∂(sourceMeasure ν') < ∞` for
  every arm `a`, `klDiv (sourceLaw ν' N) (sourceLaw ν₂' N) = ∑ a, (∫⁻ ω, (N ω a : ℝ≥0∞)
  ∂(sourceMeasure ν')) * klDiv (ν' a) (ν₂' a)` in `ℝ≥0∞`. Differences: `ν̃'` renamed `ν₂'`;
  conventions of decisions 1–6 and 9.
- **`mixture_over_source`** (`lem:mixture`). For a finite arm type `α` with at least two elements
  and measurable singletons, a measurable size map `N`, a transfer learner `π`,
  `ν, ν' ∈ unitBandits α` and `T : ℕ`: (1) for every measurable `f : Source α × (Fin T → α × ℝ) →
  ℝ≥0∞`, `∫⁻ p, f p ∂(gameMeasure ν' N ν π T) = ∫⁻ s, (∫⁻ h, f (s, h) ∂(onlineKernel π ν T s))
  ∂(sourceLaw ν' N)`; (2) for every arm `a`, `∫⁻ p, (sourceCount a p.1 : ℝ≥0∞) ∂(gameMeasure …) =
  ∫⁻ ω, (N ω a : ℝ≥0∞) ∂(sourceMeasure ν')`; (3) for every arm `a`,
  `∫⁻ p, (onlineCount a p.2 : ℝ≥0∞) ∂(gameMeasure …) = ∫⁻ s, (∫⁻ h, (onlineCount a h : ℝ≥0∞)
  ∂(onlineKernel π ν T s)) ∂(sourceLaw ν' N)`. Differences: conventions of decisions 1–9.
- **`lml_history_condDistrib`** (`lem:lml-history`, first paragraph). For a finite arm type `α`
  with at least two elements, an LML bandit algorithm `σ : Algorithm Unit α ℝ`, `ν ∈ unitBandits α`,
  a probability space `(Ω, P)` and sequences `A : ℕ → Ω → α`, `Y : ℕ → Ω → ℝ` such that for every
  `t`, `A t` has conditional distribution `σ.policy t (pairsHist ·, ())` given
  `H_t = fun i : Fin t ↦ (A i, Y i)` and `Y t` has conditional distribution `ν` at the last action
  given `(H_t, A t)`: for every `T` and `s : Source α`, `P.map H_T =
  onlineKernel (TransferAlgorithm.ofAlgorithm σ) ν T s`. Differences: `0`-based rounds; no
  reward clamping `c` or inclusion `ι_T` because `σ` and `ν` already operate on `ℝ` (decisions 2,
  7, 8); conditional laws stated with `HasCondDistrib`.
- **`lml_history_isAlgEnvSeq`** (`lem:lml-history`, second paragraph). For a finite arm type `α`
  with at least two elements, `σ : Algorithm Unit α ℝ`, a Markov kernel `ν : Kernel α ℝ`
  concentrated on `[0, 1]`, and an LML algorithm-environment sequence `(O, A, Y)` of `σ` against
  `Environment.bandit ν` on a probability space `(Ω, P)`: `(A, Y)` satisfies the two
  `HasCondDistrib` conditions of `lml_history_condDistrib`, and for every `T` and `s : Source α`,
  `P.map (history O A Y T) = (onlineKernel (TransferAlgorithm.ofAlgorithm σ) ν T s).map pairsHist`.
  Differences: same as `lml_history_condDistrib`; `j_T⁻¹` is `pairsHist`; `ν ∈ 𝒫^K` is split into
  `[IsMarkovKernel ν]` and `∀ a, ∀ᵐ x ∂(ν a), x ∈ Set.Icc 0 1` to elaborate `Environment.bandit ν`.
- **`online_kl`** (`lem:online-kl`). For a finite arm type `α` with at least two elements and
  measurable singletons, a measurable size map `N`, a transfer learner `π`,
  `ν, ν₂, ν' ∈ unitBandits α` and `T : ℕ`,
  `∫⁻ s, klDiv (onlineKernel π ν T s) (onlineKernel π ν₂ T s) ∂(sourceLaw ν' N) =
  ∑ a, (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T)) * klDiv (ν a) (ν₂ a)`.
  Differences: `ν̃` renamed `ν₂`; conventions of decisions 1–9.

In the next six, `Ω'` is the set of the points `(u, x) : (ℕ → I) × (α → ℕ → ℝ)` with every `x a j` in
`[0,1]` (decision 15).

- **`isUnitSizeRule_iff_exists_isSizeRule`** (thm:main (a), prop:stopped-games (b), lem:lookahead;
  correction SC2). For a finite type `α` with at least two elements and a map `N : Ω' → (α → ℕ)`:
  `N` is measurable with every `{N = n}` in the trace on `Ω'` of the σ-algebra of the randomisation
  and the values `x a j`, `j < n a`, if and only if `N` is the restriction to `Ω'` of a map on all
  of `(ℕ → I) × (α → ℕ → ℝ)` with the same two properties there. Differences: not a sentence of the
  paper; it says that "size rule" in the paper and in the frozen statements on real stacks is the
  same notion. SC2 asks for the direct implication; the converse is added.
- **`lookahead_not_isUnitSizeRule`** (lem:lookahead, thm:main (b); SC2). For an arm `a₁`, the map on
  `Ω'` equal to `1` at `a₁` if `x a₁ 1 > 1/2`, `2` at `a₁` otherwise, and `0` at the other arms, is
  measurable, bounded, and not a size rule on `Ω'`. Same (arm `1` is any arm).
- **`two_arms_unitSizeRule_eq_stoppedCounts`** (prop:stopped-games (b); SC2). With exactly two arms,
  for a size rule `N` on `Ω'` whose total is bounded, there are a prior strategy and a map
  `τ : Ω' → ℕ`, at most the supremum of the totals over `Ω'`, with each `{τ = r}` in the trace on
  `Ω'` of the σ-algebra of the randomisation and the first `r` rounds, such that the counts after
  `τ ω` rounds are `N ω` for every `ω ∈ Ω'`. Same.
- **`learner_exclusion_unit`** (lem:learner-exclusion; SC3). For the sizes `1` on `a₁` and `0`
  elsewhere, no measurable real function of the source data equals `x a₁ 1` at every point of `Ω'`,
  and no transfer learner's first kernel, on the source data and the empty history, is `δ_{a₁}`
  when `x a₁ 1 > 1/2` and `δ_{a₂}` otherwise, at every point of `Ω'`. Difference: `f` is
  real-valued on the whole type of source data, which excludes in particular the paper's
  `f : 𝒮 → [0,1]`.
- **`unitStoppedCounts_isUnitSizeRule`** (prop:stopped-games (a); SC4). For a prior strategy and a
  stopping time `τ : Ω' → ℕ`, `τ ≤ T'`, of its game on `Ω'`, the counts after `τ` rounds form a size
  rule on `Ω'` with total at most `T'`. Same.
- **`cyclicSize_not_unitStoppedCounts`** (prop:stopped-games (c); SC4). With three distinct arms
  among at least three, the cyclic map on `Ω'` is a size rule on `Ω'` with total at most `3`, and no
  `T'`, prior strategy and stopping time `τ : Ω' → ℕ` give stopped counts whose law under the
  measure induced by `P'_{ν'}` on `Ω'` equals that of the cyclic map for every `ν' ∈ 𝒫^K`. Same.

## Open problems

None: every result of the paper (main text and Appendix B) is now frozen. Two points for the
reviewer and for `prove`:

- `ucb_isConsistentOnUnit` freezes the paper's claim that LML's UCB with `c > 1/2` is consistent
  on rewards in `[0,1]`. LML's `Bandits.UCB.regret_le_of_gt_two` bounds the regret of
  `ucbAlgorithm K c` by `O(log n)` for `σ²`-sub-Gaussian rewards and `c > 2σ²`; rewards in `[0,1]`
  are `1/4`-sub-Gaussian, so the threshold is `c > 1/2`, the paper's. The step from regret to pull
  counts is `LMLExplore.Bandits.IsConsistent.isConsistentOnUnit` (in `TransferBandits/Relations.lean`).
- `lem:lml-history`, which the proofs of thm:main (a), prop:witness and prop:exclusion need, is
  the bridge between `onlineKernel` and LML's `trajMeasure`; it is a `prove` task. Done
  (2026-11-18, prove): `onlineKernel_ofAlgorithm_apply` for source-ignoring learners, and, for a
  general transfer learner at a fixed source data `s`, `onlineKernel_apply_eq_map_trajMeasure`
  (the learner at `s` is an LML algorithm); no clamping is needed since both sides are kernels on
  real histories (decision 7).
