# Blueprint of P021-price-of-unknown-drift

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has 58 results to freeze (the cited results excepted) and 30 definitions, the assumption
included. They do not fit in one statements pull request (AGENTS.md §6.1). The first one added the definitions
of the core (Sections 3 to 5): the instances, the drift, the regret exponent, the profiles, the class of
robust learners, the constant, the assumption on the sizes and the learner Robust-Transfer, with their
checks. The second one froze thm:main, cor:levels, lem:constant and cor:count. The third one freezes the other
results of Appendices B to F, from prop:paid to cor:complete. The next ones are in "Plan of the next pull
requests" below.

Proofs of lem:constant: `Incognita/P021/Constant.lean`. Proofs of cor:levels and cor:count: `Incognita/P021/ConstantFormulas.lean`.
Proof of thm:main (i), with its form in expectation: `Incognita/P021/Exchange.lean` (prop:exchange), `Incognita/P021/FiniteAlternatives.lean` (lem:finite) and `Incognita/P021/LowerBound.lean`.
Proofs of lem:uniform and lem:typical: `Incognita/P021/Deviations.lean`. Proof of lem:moment: `Incognita/P021/DivergenceMoment.lean`.
Proof of lem:best: `Incognita/P021/BestArm.lean`. In its Step 4 the expectation is bounded without the series: the number of rounds is at most `T` and at most `e^{W/(1-b)}`, so at most `T^b e^W`.

The names of definitions without a namespace are in `Incognita.TransferBandits`. The frozen statements are in
`Incognita.Statements.P021`, one file each, with their witnesses in `Incognita/P021/Witnesses.lean`.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:laws | definition | reused: `Incognita.TransferBandits.unitBandits` (families of laws of `𝒫`, P003), `Incognita.BatchedBandits.unitLaws` (`𝒫`, P006), `LMLExplore.Bandits.dInf` (`𝒦_inf`), `LMLExplore.klBer` (`kl`), Mathlib's `InformationTheory.klDiv`, mean `P[id]` | decision 1 |
| def:model | definition | `Incognita.TransferBandits.unitSourceInstances` (`Θ`), `sourceRegret` (`R_T`); reused from P016: `sourceGame`, `PriorDataAlgorithm`; from P003: `SourceSpace`, `Source`, `sourceLaw`, `onlineCount`, `sourceCount`; `bestMean` (`μ⋆`, P002), LML's `gap` | decisions 2, 3; `Incognita/TransferBandits/RobustProfile.lean` |
| def:size-rule | definition | reused from P003: `Incognita.TransferBandits.IsSizeRule`, `IsSourceStrategy` | decision 3 |
| def:drift | definition | `Incognita.TransferBandits.meanDrift` (`δ_k`), `regretExponent` | decision 4; `RobustProfile.lean` |
| def:profile | definition | `Incognita.TransferBandits.IsRobustnessProfile`, `IsRobustUnder` (`𝒞(β, N')`) | decision 5; `RobustProfile.lean` |
| def:constant | definition | `Incognita.TransferBandits.robustConstant` (`D_a(c)`) | decision 6; `RobustProfile.lean` |
| ass:regular | definition | `Incognita.TransferBandits.IsTightOrNoJump`, `NoJumpAt` (case (B)); reused from P016: `HasTightRatio` (case (A)) | decision 7; `RobustProfile.lean` |
| def:robust | definition | `Incognita.TransferBandits.IsRobustTransfer`, `robustIndex` (`U_a(t)`), `robustLevelIndex`, `cheapestExplanation` (`𝒱_a(μ, t)`); reused: `LMLExplore.empiricalLaw` | decision 8; `Incognita/TransferBandits/RobustTransfer.lean` |
| thm:main | frozen | Incognita.Statements.P021.lower_bound | (i); proof: Incognita.P021.lower_bound |
| thm:main | frozen | Incognita.Statements.P021.lower_bound_mean | (i) in expectation, the sentence after the theorem; proof: Incognita.P021.lower_bound_mean |
| thm:main | frozen | Incognita.Statements.P021.transfer_robust | (ii), Robust-Transfer is in the class; proof: Incognita.P021.transfer_robust |
| thm:main | frozen | Incognita.Statements.P021.upper_bound | (ii), the bound; proof: Incognita.P021.upper_bound |
| thm:main | frozen | Incognita.Statements.P021.upper_bound_mean | (iii); proof: Incognita.P021.upper_bound_mean |
| thm:main | frozen | Incognita.Statements.P021.exact_pulls | last sentence; proof: Incognita.P021.exact_pulls |
| cor:levels | frozen | Incognita.Statements.P021.step_profile | proof: Incognita.P021.step_profile |
| def:compact | definition | not yet | planned: scenarios and compact classes |
| thm:compact | theorem | not yet | planned: scenarios and compact classes |
| cor:structure | corollary | not yet | planned: scenarios and compact classes |
| def:decision | definition | not yet | planned: insurance of a decision |
| thm:general-insurance | theorem | not yet | planned: insurance of a decision |
| def:contextual | definition | not yet | planned: insurance of a decision |
| def:test | definition | not yet | planned: insurance of a decision |
| thm:testing | theorem | not yet | planned: insurance of a decision |
| cor:test-programme | corollary | not yet | planned: insurance of a decision |
| thm:simulator | theorem | not yet | planned: insurance of a decision |
| thm:value | theorem | not yet | planned: insurance of a decision |
| cor:known-value | corollary | not yet | planned: insurance of a decision |
| thm:context-insurance | theorem | not yet | planned: insurance of a decision |
| def:episodic | definition | not yet | planned: insurance of a decision |
| eq:Phi | definition | `Incognita.TransferBandits.perturbedRobustConstant` (`Φ_{ε,η}`) | decision 9; `Incognita/TransferBandits/RobustConstant.lean` |
| lem:constant | frozen | Incognita.Statements.P021.constant_lipschitz | (a); proof: Incognita.P021.constant_lipschitz |
| lem:constant | frozen | Incognita.Statements.P021.constant_truncated | (b); proof: Incognita.P021.constant_truncated |
| lem:constant | frozen | Incognita.Statements.P021.constant_large_sources | (c); proof: Incognita.P021.constant_large_sources |
| lem:constant | frozen | Incognita.Statements.P021.constant_perturbed | (d); proof: Incognita.P021.constant_perturbed |
| eq:move | step of the proof of lem:constant | `Incognita.P021.exists_profile_free_le`; the profile alone: `Incognita.P021.profile_raise_le` | `B₀ = 8/h²` instead of `1/(2h²)`; the proof of lem:finite (Step 3) uses the same argument |
| cor:count | frozen | Incognita.Statements.P021.corrupted_sources | `trim_q` is `Incognita.TransferBandits.trimmedSum`, decision 9; proof: Incognita.P021.corrupted_sources |
| cor:count | frozen | Incognita.Statements.P021.corrupted_sources_trim | the case eq:trim; proof: Incognita.P021.corrupted_sources_trim |
| prop:paid | frozen | Incognita.Statements.P021.saving_paid | decision 12; proof: Incognita.P021.saving_paid |
| cor:perfect | frozen | Incognita.Statements.P021.full_adaptation | decision 12; proof: Incognita.P021.full_adaptation |
| prop:exchange | frozen | Incognita.Statements.P021.one_alternative | proof: Incognita.P021.one_alternative; the form used for thm:main (i) is `Incognita.P021.tendsto_exchange`, where the sum is over all the source stacks; Step 3: `Incognita.P021.exists_measure_le_integral_onlineRegret` |
| lem:finite | frozen | Incognita.Statements.P021.finite_alternatives | decision 13; proof: Incognita.P021.finite_alternatives; the form used for thm:main (i) is `Incognita.P021.exists_finite_alternatives`, written without the division by `κ`, with the compactness of `[0, B₁]^M` instead of the finite net of Step 5; Steps 1 to 4: `Incognita.P021.exists_alternative_at` |
| lem:uniform | frozen | Incognita.Statements.P021.true_mean_evidence | decision 14; proof: Incognita.P021.true_mean_evidence |
| lem:moment | frozen | Incognita.Statements.P021.divergence_moment | decision 14; proof: Incognita.P021.divergence_moment |
| lem:typical | frozen | Incognita.Statements.P021.false_mean_evidence | `τ` is `Incognita.TransferBandits.lastUnderestimate`, decision 14; proof: Incognita.P021.false_mean_evidence |
| lem:best | frozen | Incognita.Statements.P021.best_arm_index | decisions 14, 15; proof: Incognita.P021.best_arm_index |
| lem:sub | frozen | Incognita.Statements.P021.suboptimal_arm_pulls | decision 15; proof: Incognita.P021.suboptimal_arm_pulls |
| eq:own | definition | `Incognita.TransferBandits.ownProfile` (`β^π`) | decision 16; `Incognita/TransferBandits/RobustRuns.lean` |
| cor:complete | frozen | Incognita.Statements.P021.complete_class | (i); proof: Incognita.P021.complete_class |
| cor:complete | frozen | Incognita.Statements.P021.complete_class_pulls | (ii), decision 16; proof: Incognita.P021.complete_class_pulls |
| thm:exponent | theorem | not yet | planned: exact exponents |
| lem:low | lemma | not yet | planned: exact exponents |
| cor:sharp | corollary | not yet | planned: exact exponents |
| def:robust-T | definition | not yet | planned: exact exponents |
| thm:logsize | theorem | not yet | planned: exact exponents |
| lem:sanov | lemma | not yet | planned: exact exponents |
| cor:logsize | corollary | not yet | planned: exact exponents |
| def:collected | definition | not yet | planned: exact exponents |
| thm:bandit-source | theorem | not yet | planned: exact exponents |
| lem:lucky | lemma | not yet | planned: exact exponents |
| def:worst | definition | not yet | planned: worst case |
| def:handicap | definition | not yet | planned: worst case |
| thm:worst | theorem | not yet | planned: worst case |
| cor:worst | corollary | not yet | planned: worst case |
| thm:both | theorem | not yet | planned: worst case |
| lem:conf | lemma | not yet | planned: worst case |
| def:compare | definition | not yet | planned: insurance of a decision |
| lem:forecast | lemma | not yet | planned: insurance of a decision |
| lem:squarecb | lemma | not yet | planned: insurance of a decision |
| cor:insured-classes | corollary | not yet | planned: insurance of a decision |
| thm:episodic | theorem | not yet | planned: insurance of a decision |
| def:switch | definition | not yet | planned: insurance of a decision |
| prop:two-safe | proposition | not yet | planned: insurance of a decision |
| def:audit | definition | not yet | planned: insurance of a decision |
| prop:experts | proposition | not yet | planned: insurance of a decision |
| thm:smooth-insurance | theorem | not yet | planned: insurance of a decision |
| def:inspect | definition | not yet | planned: insurance of a decision |
| prop:cells | proposition | not yet | planned: insurance of a decision |
| def:covariates | definition | not yet | planned: insurance of a decision |
| thm:covariates | theorem | not yet | planned: insurance of a decision |
| def:estimate | definition | not yet | planned: insurance of a decision |
| def:challenge | definition | not yet | planned: insurance of a decision |
| thm:insurance | theorem | not yet | planned: insurance of a decision |
| def:worst-structure | definition | not yet | planned: insurance of a decision |
| thm:structure-worst | theorem | not yet | planned: insurance of a decision |
| lem:raise | lemma | not yet | planned: insurance of a decision |
| thm:uniform | theorem | not yet | planned: insurance of a decision |
| cor:structure-uniform | corollary | not yet | planned: insurance of a decision |
| def:verify | definition | not yet | planned: insurance of a decision |
| lem:already | lemma | not yet | planned: insurance of a decision |
| thm:contextual-lower | theorem | not yet | planned: insurance of a decision |
| def:scenarios | definition | not yet | planned: scenarios and compact classes |
| def:value | definition | not yet | planned: scenarios and compact classes |
| thm:structured | theorem | not yet | planned: scenarios and compact classes |
| def:track | definition | not yet | planned: scenarios and compact classes |
| lem:ratios | lemma | not yet | planned: scenarios and compact classes |
| lem:track | lemma | not yet | planned: scenarios and compact classes |
| cor:all-learners | corollary | not yet | planned: scenarios and compact classes |
| lem:ulln | lemma | not yet | planned: scenarios and compact classes |
| def:plan | definition | not yet | planned: scenarios and compact classes |
| lem:commit | lemma | not yet | planned: scenarios and compact classes |
| cor:trusted | corollary | not yet | planned: scenarios and compact classes |

### Checks of the definitions

| Definition | Checks |
|---|---|
| `unitSourceInstances` | witness `Incognita.P021.nuHalf_mem_unitSourceInstances` |
| `meanDrift` | `meanDrift_mem_Icc` (it is in the box); limit case `meanDrift_eq_zero_of_le` (a source that overestimates the arm) |
| `sourceRegret` | `sourceRegret_eq_sum` (the formula of the paper), `sourceRegret_le` (`R_T ≤ T`) |
| `regretExponent` | `regretExponent_mem_Icc` (it is in `[0, 1]`); known case `regretExponent_nonpos_iff` (exponent `0` is the consistency of P016); `regretExponent_le_iff` (the form `R_T ≤ T^c`) |
| `IsRobustnessProfile` | witness `isRobustnessProfile_const`; exclusion `not_isRobustnessProfile_one_sub` |
| `IsRobustUnder` | witness `Incognita.P021.klucbLearner_isRobustUnder` (KL-UCB, for every profile and every source strategy); known case `isRobustUnder_zero_iff` (the profile `0` gives the consistent learners); limit case `isRobustUnder_one` (the profile `1` requires nothing); exclusion `not_isRobustUnder_of_lt` |
| `robustConstant` | known case `robustConstant_zero` (`D_a(0) = (1 - β_a(0))/𝒦_a`); `le_robustConstant`, `robustConstant_le` (`D_a ≤ 1/𝒦_a`); no junk value: `le_one_of_mem_robustConstant`, `toReal_dInf_bestMean_pos` |
| `NoJumpAt`, `IsTightOrNoJump` | known case `noJumpAt_of_continuousOn`; exclusion `not_noJumpAt_step` (a step function at its step) |
| `cheapestExplanation`, `robustLevelIndex`, `robustIndex` | known cases `cheapestExplanation_zero`, `robustLevelIndex_zero` (without source samples, KL-UCB at the level `(1 - β_a(0)) log t`); no junk value: `zero_mem_robustLevelIndex`, `robustLevelIndex_mem_Icc`; `measurable_robustIndex` |
| `IsRobustTransfer` | witness `exists_isRobustTransfer` (it exists for every profile); exclusion `IsRobustTransfer.policy_eq_zero` (no arm is pulled twice in the first `K` rounds) |
| `trimmedSum` | known case `trimmedSum_eq_sum` (the sum over any set of `M - q` indices that carries the smallest values); limit cases `trimmedSum_zero`, `trimmedSum_card` |
| `perturbedRobustConstant` | `perturbedRobustConstant_mem_Icc` (it is in `[0, 1]`, eq:Phi); known case `perturbedRobustConstant_zero` (`Φ_{0,0} = 𝒦_a D_a`) |
| `lastUnderestimate` | `dInf_le_add_of_lastUnderestimate_lt` (after `τ` samples no level of `[0, x]` is underestimated by more than `η`); limit case `lastUnderestimate_zero` (`x = 0`) |
| `IsRobustTransferRule` | witness `exists_isRobustTransferRule` (for every profile, with measurable choice functions); known case `isRobustTransferRule_iff` (for each value of the randomisation, the learner has the property `IsRobustTransfer`) |
| `ownProfile` | `isRobustnessProfile_ownProfile` (it is a profile), `isRobustUnder_ownProfile` (the learner is robust for it), `ownProfile_le` (it is the least such profile) |

`Incognita.P021.main_hypotheses` shows that the hypotheses of the three parts of thm:main hold together. Each
frozen statement has its witness `Incognita.P021.<name>_satisfiable`.

## Modelling decisions

1. **Laws and `𝒦_inf`.** Laws are measures on `ℝ` carried by `[0, 1]`. `𝒦_inf(P, μ)` is
   `dInf unitLaws P μ`, the infimum over the laws of mean `> μ`; the paper takes the mean `≥ μ`. The two
   are equal for `μ < 1` (`Incognita.P016.dInf_unitLaws_eq_kInfUpper`), and the levels of the paper are
   `μ⋆ < 1`, `s_i ≤ μ⋆` and `μ ∈ [0, 1)`. At `μ = 1` they may differ (`dInf` is `∞`), and no definition
   reads this value. `dInf` is chosen because the library proves the properties of `𝒦_inf` for it, and
   because it accepts a measure: the laws `ν a` need not be bundled as `ProbabilityMeasure`, as they are
   in P016.
2. **Arms, sources, instances.** The arms are a finite type `α`, the sources a type `σ`, which will be
   `Fin M` in the statements, and the stacks are indexed by `α × σ`, as for the several sources of P016 (its
   decision 9). An instance is a pair of kernels `(ν, ν')` in `unitSourceInstances α σ`. "`k` is the single
   best arm" is `∀ j ≠ k, (ν j)[id] < (ν k)[id]`, and "`a` is suboptimal" is `(ν a)[id] < bestMean ν`.
3. **The game.** That of P016 (its decisions 2 to 4): the learner is a sequence
   `π : ℕ → PriorDataAlgorithm (Source (α × σ)) α`, since it may depend on `T`; its randomisation `ξ` is in
   its kernels; the prior randomisation `U'` is a sequence of uniform variables, without loss. A source
   strategy `ρ` is measurable, `∀ T, Measurable (ρ T)`, and a size rule for every `T` is
   `IsSourceStrategy ρ`. These are hypotheses of the statements, not of the definitions.
4. **Regret exponent.** It is a real `limsup` along `ℕ`. For laws on `[0, 1]` the sequence is in `[0, 1]`
   for every `T`, also for `T = 0` and `T = 1` where Lean's quotient is `0`, so this `limsup` is the
   paper's. The regret is the expectation of P018's `onlineRegret`, in `ℝ`, and `R_T ≤ T`.
5. **Profiles.** A profile is `β : α → (σ → ℝ) → ℝ` with the predicate `IsRobustnessProfile β`, which reads
   only the box `[0, 1]^σ`. The values elsewhere are free, and nothing reads them: `δ_k`, `μ⋆ - s` and
   `μ - s` are in the box. Rejected: functions on the subtype of the box, which would put a proof of
   membership in each formula. The name `IsProfile` is that of another object of
   `Incognita.BatchedBandits`.
6. **The constant.** `robustConstant β ν ν' a c` is real, with `c : σ → ℝ`; the statements will assume
   `0 ≤ c`. The supremum is over `s ∈ Set.Icc 0 (fun _ ↦ μ⋆)`. All the divergences in it are finite on `Θ`,
   so `toReal` loses nothing.
7. **Assumption ass:regular.** Case (A) is P016's `HasTightRatio`, the tightness of the laws of
   `N'_{a,i}(T)/log T`, `T ≥ 2`. Since the sizes are nonnegative, it is the paper's
   `lim_B sup_T ℙ(N'_{a,i}(T) > B log T) = 0`. Case (B) is written with `ε` and `h`: the supremum is at
   most `ε` when every difference is.
8. **Robust-Transfer.** "Ties broken arbitrarily" makes it a family of learners, so it is a property
   `IsRobustTransfer β π` of a learner, and the statements will quantify over every `π` that has it.
   Randomised rules for the ties are included. Rejected: one learner with a fixed rule for the ties, as in
   P013, which would prove the theorem for that rule only. The order of the first `K` pulls is free, as in
   the paper. The learner does not know `T`, so it is one `π`, and the sequence is `fun _ ↦ π`. The property
   is asked for every source data and history, those of probability `0` included; a learner can be changed on
   a null set without changing the game.
   The index is real. The evidence is in `ℝ≥0∞`, where a term with no sample is `0` whatever the
   empirical law of the empty sample. When an observation is outside `[0, 1]`, which has probability `0`,
   the set may be empty and the index is then `0`.
   The paper does not discuss the measurability of the index. It is proved here
   (`measurable_robustIndex`), since the learner must be a kernel. A profile need not be continuous, so the
   infimum over `s` is first reduced to countably many points (raising `s_i` slightly does not raise the
   price of the drift, and raises `𝒦_inf` by little), and the supremum over `μ` to the rationals, by
   monotonicity.
9. **Trimmed sums and `Φ_{ε,η}`.** `trim_q(y)` is defined as the least sum of `M - q` of the values, which
   is the right-hand side of eq:trim; `trimmedSum_eq_sum` says that it is the sum of the `M - q` smallest ones,
   the paper's words. We found no such sum in the library nor in its dependencies. `Φ_{ε,η}` is a definition of its
   own, since lem:constant (d) and lem:sub both use it.
10. **Limits of thm:main.** The law of the game changes with `T`, so the convergences in probability are limits
    of probabilities, and the expectations of (iii) and of the last sentence are lower integrals, which have no
    junk value. In `lower_bound_mean` the integrals are those of bounded measurable functions. `D_a` is read at
    the vector `N'_a(T)/log T`, whose values at `T ≤ 1` do not matter.
11. **Hypotheses on the sizes.** (i) and the last sentence ask for size rules (`IsSourceStrategy ρ`); (ii) and
    (iii) only for measurable sizes, as the paper does.
12. **prop:paid and cor:perfect.** The paper's lower limit of `log Ẽ[T - N_a(T)] / log T` has `log 0 = -∞`, while
    `Real.log 0 = 0`. So `saving_paid` says that `T^c ≤ Ẽ[T - N_a(T)]` for all large `T`, for every `c < 1 - xκ`,
    which is the same claim. Rejected: a lower limit of real logarithms, which would be weaker when the
    expectation vanishes at infinitely many `T`. cor:perfect keeps the paper's limit, where the regret is
    positive for all large `T`. Its arms are any type with two elements, and its two sentences on the drifts are claims of
    the statement. "Any source strategy" is a sequence of measurable size maps, with no stopping property.
13. **Alternatives.** In lem:finite an alternative is a pair of families of laws, and the two conditions of
    prop:exchange are written in full, with the membership of `Θ`. The finite set is a `Set` with the property
    `Finite`; a `Finset` would say the same.
14. **One law.** The i.i.d. sequence of lem:uniform, lem:moment and lem:typical is on any probability space, as in
    P000 and P004, and the empirical law is `n⁻¹ • ∑_{l < n} δ_{X l}`. The numbers `ρ_ε` and `C_ε` are reals `r` and
    `C` given by equations, in lem:moment and in lem:best: two short formulas do not need definitions. The supremum
    of lem:moment is in `ℝ≥0∞`, with `exp ∞ = ∞`. `τ` is a function of the sequence, in `ℕ∞`, since lem:typical
    and lem:sub both use it, the second one on each run.
15. **Runs on the stacks.** lem:best and lem:sub speak of the stacks, so the game is on P016's stack model
    (`priorStackMeasure`, `priorStackHist`), and Robust-Transfer is given by choice functions
    (`IsRobustTransferRule`). The randomisation of the learner has any law on any space. In lem:best, `W` is a
    function of the stacks of `j`, chosen before the learner, the sizes and `T`; it is real, so the inclusion
    of events is almost sure. lem:sub holds on each run, for all stacks in `[0, 1]`, and is an inequality in
    `ℝ≥0∞`. Rejected: lem:sub almost surely, which is weaker.
16. **Complete class.** `β^π` is a real supremum of exponents in `[0, 1]`. In (ii) the two learners are run
    together; the paper takes the same stacks and source data, and does not say how the two randomisations are
    coupled. The statement is for every joint law with the right laws of (source data, history) for each
    learner, which contains all these couplings.

## Plan of the next pull requests

1. **Exact exponents** (thm:exponent, lem:low, cor:sharp, def:robust-T, thm:logsize, lem:sanov, cor:logsize,
   def:collected, thm:bandit-source, lem:lucky).
2. **The worst case**, then **scenarios and compact classes**, then **insurance
   of a decision** (def:decision, thm:general-insurance, def:contextual, def:test, thm:testing, cor:test-programme, thm:simulator, thm:value, cor:known-value, thm:context-insurance, def:episodic, def:compare, lem:forecast, lem:squarecb, cor:insured-classes, thm:episodic, def:switch, prop:two-safe, def:audit, prop:experts, thm:smooth-insurance, def:inspect, prop:cells, def:covariates, thm:covariates, def:estimate, def:challenge, thm:insurance, def:worst-structure, thm:structure-worst, lem:raise, thm:uniform, cor:structure-uniform, def:verify, lem:already, thm:contextual-lower). Their definitions are not modelled yet.

## Back-translations

Read from the Lean alone. In all of them, the arms are a finite type with at least two elements and the sources
are `Fin M` with `M ≥ 1` (`Fin 1` in `step_profile`); `(ν, ν')` is a pair of families of laws on `[0, 1]` with a
best mean `μ⋆ < 1`; `a` is an arm of mean below `μ⋆`; `𝒦(P, μ)` is the infimum of `KL(P, Q)` over the laws `Q`
on `[0, 1]` of mean `> μ`; `D(c)` is `robustConstant β ν ν' a c`, and `c_T` is the vector `N'_{a,i}/log T`.

- **lower_bound** (thm:main (i)). Let `β` be a profile, let every size map be a size rule, and let the sequence
  of learners `π_T` have, at each instance with a single best arm `k`, a regret exponent at most `β_k(δ_k)`. If,
  for each source, the ratios `N'_{a,i}(T)/log T` are tight or `β_a` has no jump at `(μ⋆ - μ'_{a,i})_+` in the
  coordinate `i`, then for every `ε > 0` the probability of `N_a(T) < (D(c_T) - ε) log T` tends to `0`.
  *Differences*: none but the conventions of decisions 1 to 7.
- **lower_bound_mean** (the sentence after thm:main). Same hypotheses. For every `ε > 0` and all large `T`,
  `E[D(c_T)] ≤ E[N_a(T)]/log T + ε`. *Differences*: the lower limit is written with `ε`.
- **transfer_robust** (thm:main (ii)). For a profile `β` and measurable size maps, each learner that pulls every
  arm once and then an arm of largest index `U_a(t)` has, at each instance with a single best arm `k`, a regret
  exponent at most `β_k(δ_k)`. *Differences*: the statement is for every rule for the ties.
- **upper_bound** (thm:main (ii)). For such a learner, if some arm `j` of mean `μ⋆` has `β_j(δ_j) < 1`, and under
  the same alternative on the sizes and the jumps, the probability of `N_a(T) > (D(c_T) + ε) log T` tends to `0`
  for every `ε > 0`. *Differences*: none.
- **upper_bound_mean** (thm:main (iii)). If moreover `β_j(δ_j) = 0`, the expectation of
  `(N_a(T)/log T - D(c_T))_+` tends to `0`. *Differences*: none.
- **exact_pulls** (thm:main, last sentence). For size rules and such a learner: if `β_j(δ_j) < 1`, then for every
  `ε > 0` the probability of `|N_a(T)/log T - D(c_T)| > ε` tends to `0`; if `β_j(δ_j) = 0`, the expectation of
  `|N_a(T)/log T - D(c_T)|` tends to `0`. *Differences*: none.
- **step_profile** (cor:levels). Let `0 ≤ L_0 < … < L_J = 1` and `0 ≤ b_0 ≤ … ≤ b_J ≤ 1`. If, on `[0, 1]`, `β_a` is
  `b_0` up to `L_0` and `b_{l+1}` on `(L_l, L_{l+1}]` for `l < J`, then, for every real `c ≥ 0`, `D(c)` is
  `1/𝒦(ν_a, μ⋆)` times the maximum over `l ≤ J` of `1 - b_l - c 𝒦(ν'_a, (μ⋆ - L_l)_+)`. *Differences*: `J = 0` is
  allowed, where `β_a` is the constant `b_0`. eq:intro-b and the constants of the paragraphs after the corollary
  are cases of it.
- **constant_lipschitz** (lem:constant (a)). For a profile `β`: `𝒦(ν_a, μ⋆) D(c)` is in `[0, 1]` for `c ≥ 0`; `D`
  is nonincreasing on `[0, ∞)^M` for the order of the product; and `𝒦(ν_a, μ⋆) |D(c) - D(c')|` is at most
  `log(1/(1 - μ⋆)) ∑_i |c_i - c'_i|` for `c, c' ≥ 0`. *Differences*: none.
- **constant_truncated** (lem:constant (b)). Let `J` be a set of sources at which `β_a` has no jump at
  `(μ⋆ - μ'_{a,i})_+`. For every `ζ > 0` there is `B_0 > 0` such that, for `B ≥ B_0` and `c ≥ 0`, `D(c) ≤ D(c^B) ≤
  D(c) + ζ`, where `c^B` replaces `c_i` by `min(c_i, B)` for `i ∈ J`. *Differences*: `B_0 > 0` is explicit.
- **constant_large_sources** (lem:constant (c)). If `β_a` has no jump at any source, `D(c)` tends to
  `(1 - β_a(δ̄))/𝒦(ν_a, μ⋆)`, `δ̄_i = (μ⋆ - μ'_{a,i})_+`, when `c` tends to infinity in every coordinate.
  *Differences*: none.
- **constant_perturbed** (lem:constant (d)). With `J` as in (b), for all `ζ, B > 0` there are `ε_0 ∈ (0, μ⋆/2)` and
  `η_0 > 0` such that `Φ_{ε,η}(c) ≤ 𝒦(ν_a, μ⋆) D(c) + ζ` for all `ε ∈ (0, ε_0]`, `η ∈ (0, η_0]` and `c ≥ 0` with
  `c_i ≤ B` for `i ∉ J`. *Differences*: `ε_0 < μ⋆/2` is explicit, since the paper defines `Φ_{ε,η}` there.
- **corrupted_sources** (cor:count). Let `L_{k,i} ∈ [0, 1]`, `0 ≤ b_0 ≤ … ≤ b_M ≤ 1`, and let `β_k(z)` be `b_q` on
  the box when exactly `q` of the `z_i` exceed `L_{k,i}`. For `c ≥ 0`, `D(c)` is `1/𝒦(ν_a, μ⋆)` times the maximum
  over `q ≤ M` of `1 - b_q - trim_q(y)`, where `y_i = c_i 𝒦(ν'_{a,i}, (μ⋆ - L_{a,i})_+)` and `trim_q(y)` is the
  least sum of `M - q` of the `y_i`. *Differences*: none.
- **corrupted_sources_trim** (eq:trim). If `β_k(z)` is `0` when at most `q ≤ M` of the `z_i` exceed `L_{k,i}`, and
  `1` otherwise, then `D(c)` is `(1 - trim_q(y))_+ / 𝒦(ν_a, μ⋆)`. *Differences*: none.

In the next ones, `a` is any arm in `saving_paid`, and `μ⋆ < 1` is not assumed there; the arms of `full_adaptation`
are two; `P` is a law on `[0, 1]`, `X_0, X_1, …` are independent of law `P`, and `P̂_n` is the empirical law of the
first `n` of them.

- **saving_paid** (prop:paid). Let the size maps be measurable, and let `ν̃` be a family of laws on `[0, 1]` equal to
  `ν` outside `a`, with `0 < κ = KL(ν_a, ν̃_a) < ∞`. Let `x ≥ 0`. If the lower limit of the probability of
  `N_a(T) ≤ x log T` under `(ν, ν')` is positive, then for every `c < 1 - xκ` and all large `T`, `T^c` is at most
  the expectation of `T - N_a(T)` under `(ν̃, ν')`. *Differences*: the conclusion has no logarithm (decision 12).
- **full_adaptation** (cor:perfect). Let `h ∈ (0, 1)`, one source per arm, `ν = (Ber(1/2), Ber((1-h)/2))`,
  `ν̃ = (Ber(1/2), Ber((1+h)/2))` and `ν'` the laws of `ν`. Under `(ν, ν')` the drifts are `0`; under `(ν̃, ν')` that
  of the first arm is `0` and that of the second one is `h`. For measurable size maps and every sequence of learners,
  if for every `ε > 0` the probability of `N_2(T)/log T ≥ ε` under `(ν, ν')` tends to `0`, then `log R_T / log T`
  under `(ν̃, ν')` tends to `1`. *Differences*: none.
- **one_alternative** (prop:exchange). Let the size maps be size rules. Let `(ν̃, ν̃')` be another instance of `Θ`, equal
  to `(ν, ν')` outside `a`, with `m(ν̃_a) > μ⋆` and finite divergences `κ = KL(ν_a, ν̃_a)`,
  `κ'_i = KL(ν'_{a,i}, ν̃'_{a,i})`. If the regret exponent of the learner at `(ν̃, ν̃')` is at most `b ∈ [0, 1]`, then for
  every `γ > 0` the probability of `κ N_a(T) + ∑_i κ'_i N'_{a,i}(T) ≤ (1 - b - γ) log T` tends to `0`.
  *Differences*: none.
- **finite_alternatives** (lem:finite). Let `β` be a profile and `J` a set of sources at which `β_a` has no jump at
  `(μ⋆ - μ'_{a,i})_+`. For all `ζ, B > 0` there is a finite set of instances of `Θ`, each with the properties of
  `(ν̃, ν̃')` above, such that for every `c ≥ 0` with `c_i ≤ B` for `i ∉ J` one of them has
  `κ⁻¹ (1 - β_a(δ̃_a) - ∑_i c_i κ'_i) ≥ D(c) - ζ`, where `δ̃_a` is its drift of `a`. *Differences*: none.
- **true_mean_evidence** (lem:uniform). If `0 < m(P) < 1` and `u ≥ 0`, the probability that
  `n 𝒦(P̂_n, m(P)) > u + log(n + 1)` for some `n ≥ 1` is at most `e^{-u}`. *Differences*: none.
- **divergence_moment** (lem:moment). Let `0 < ε ≤ 1/2`, `r = ε²/log(1/ε)` and `C = 1 + ε⁻²(1 + 2/r)`. The expectation
  of `exp((1 + r/2) sup_{n ≥ 1} n 𝒦(P̂_n, (m(P) - ε)_+))` is at most `C`. *Differences*: none.
- **false_mean_evidence** (lem:typical). Let `0 ≤ x < 1`, `η > 0`, and let `τ` be the supremum of the `n ≥ 1` such that
  `𝒦(P̂_n, s) + η < 𝒦(P, s)` for some `s ∈ [0, x]`. There are `C, g > 0` such that the probability of `τ ≥ n` is at
  most `C e^{-gn}` for every `n ≥ 1`, and the expectation of `τ` is finite. *Differences*: none.
- **best_arm_index** (lem:best). Let `β` be a profile, `j` an arm of mean `μ⋆` with `b = β_j(δ_j) < 1`,
  `0 < ε ≤ 1/2`, `ε < μ⋆`, and `r`, `C` as above. There is a measurable function `W ≥ 0` of the target stack and of the
  source stacks of `j` such that `E[e^{(1 + r/2)W}] ≤ C^{M+1}` and, for every law of the randomisation, every
  Robust-Transfer and all measurable sizes: almost surely, for every `t ≥ K`, `U_j(t) < μ⋆ - ε` implies
  `W > (1 - b) log t`; almost surely, for every `T`, the number of `t ∈ [K, T)` with `U_j(t) < μ⋆ - ε` is at most
  `e^{W/(1-b)}`; and for every `T` its expectation is at most `2 C^{M+1} T^b / (r(1 - b))`. *Differences*: the first two
  claims are almost sure (decision 15).
- **suboptimal_arm_pulls** (lem:sub). Let `β` be a profile, `j` an arm of mean `μ⋆`, `ε > 0` with `μ_a < μ⋆ - 2ε`, and
  `0 < η < 𝒦(ν_a, μ⋆ - 2ε)`. On each run of Robust-Transfer with target and source stacks in `[0, 1]` and measurable
  sizes, for every `T > K`, `N_a(T)` is at most
  `(Φ_{ε,η}(c_T) log T + log(1/(1 - μ⋆)) ∑_i τ'_i)/(𝒦(ν_a, μ⋆ - 2ε) - η) + τ + 2` plus the number of `t ∈ [K, T)` with
  `U_j(t) < μ⋆ - ε`. Here `τ` and `τ'_i` are the variables above, with `x = μ⋆ - 2ε`, for the target stack of `a` and
  for its source stacks. *Differences*: none.
- **complete_class** (cor:complete (i)). Let the size maps be size rules, let `π` be any sequence of learners, and let
  `β^π_k(z)` be the supremum of its regret exponents over the instances of `Θ` with the single best arm `k` and
  `δ_k ≤ z`. Each Robust-Transfer for `β^π` has, at each instance with a single best arm `k`, a regret exponent at most
  `β^π_k(δ_k)`. *Differences*: none.
- **complete_class_pulls** (cor:complete (ii)). Same setting. Let `j` be an arm of mean `μ⋆` with `β^π_j(δ_j) < 1`, and
  let `a` satisfy the alternative on the sizes and the jumps for `β^π`. For every joint law of the source data and of the
  histories of `π` and of Robust-Transfer, with the right laws of the pairs (source data, history), and every `ε > 0`,
  the probability that Robust-Transfer pulls `a` more than `N^π_a(T) + ε log T` times tends to `0`. *Differences*: for
  every coupling, not only the same stacks (decision 16).

## Open problems

None for the core. The remark rem:index (the index of Robust-Transfer for the profile of cor:count is the
largest of `M + 1` indices) is not a result of the paper, and is not frozen. It will be considered with
def:handicap, which uses these indices.
