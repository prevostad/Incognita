# Blueprint of P021-price-of-unknown-drift

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has 58 results to freeze (the cited results excepted) and 30 definitions, the assumption
included. They do not fit in one statements pull request (AGENTS.md §6.1). The first one, this version of
the table, adds the definitions of the core (Sections 3 to 5): the instances, the drift, the regret
exponent, the profiles, the class of robust learners, the constant, the assumption on the sizes and the
learner Robust-Transfer, with their checks. It freezes no statement. The next ones are in "Plan of the next
pull requests" below.

The names of definitions without a namespace are in `Incognita.TransferBandits`. The frozen statements will
be in `Incognita.Statements.P021`, one file each, with their witnesses in `Incognita/P021/Witnesses.lean`.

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
| thm:main | theorem | not yet | planned: main theorem and formulas |
| cor:levels | corollary | not yet | planned: main theorem and formulas |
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
| lem:constant | lemma | not yet | planned: main theorem and formulas |
| cor:count | corollary | not yet | planned: main theorem and formulas |
| prop:paid | proposition | not yet | planned: lemmas of Appendices B to F |
| cor:perfect | corollary | not yet | planned: lemmas of Appendices B to F |
| prop:exchange | proposition | not yet | planned: lemmas of Appendices B to F |
| lem:finite | lemma | not yet | planned: lemmas of Appendices B to F |
| lem:uniform | lemma | not yet | planned: lemmas of Appendices B to F |
| lem:moment | lemma | not yet | planned: lemmas of Appendices B to F |
| lem:typical | lemma | not yet | planned: lemmas of Appendices B to F |
| lem:best | lemma | not yet | planned: lemmas of Appendices B to F |
| lem:sub | lemma | not yet | planned: lemmas of Appendices B to F |
| cor:complete | corollary | not yet | planned: lemmas of Appendices B to F |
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

`Incognita.P021.main_hypotheses` shows that the hypotheses of the three parts of thm:main hold together.
`non_vacuity` is empty in the catalogue entries: no frozen statement uses these definitions yet.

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

## Plan of the next pull requests

1. **Main theorem and formulas**: thm:main, cor:levels, lem:constant, cor:count. New objects: `trim_q`, the
   sum of the `M - q` smallest coordinates, and `Φ_{ε,η}` (eq:Phi). eq:trim is a case of cor:count. The last
   sentence of thm:main (the difference tends to `0` in probability and in `L¹`) is part of the theorem.
2. **Lemmas of Appendices B to F**: prop:paid, cor:perfect, prop:exchange, lem:finite, lem:uniform,
   lem:moment, lem:typical, lem:best, lem:sub, cor:complete. New object: the own profile `β^π` (eq:own).
3. **Exact exponents**, then **the worst case**, then **scenarios and compact classes**, then **insurance
   of a decision** (def:decision, thm:general-insurance, def:contextual, def:test, thm:testing, cor:test-programme, thm:simulator, thm:value, cor:known-value, thm:context-insurance, def:episodic, def:compare, lem:forecast, lem:squarecb, cor:insured-classes, thm:episodic, def:switch, prop:two-safe, def:audit, prop:experts, thm:smooth-insurance, def:inspect, prop:cells, def:covariates, thm:covariates, def:estimate, def:challenge, thm:insurance, def:worst-structure, thm:structure-worst, lem:raise, thm:uniform, cor:structure-uniform, def:verify, lem:already, thm:contextual-lower). Their definitions are not modelled yet.

## Back-translations

None yet: no statement is frozen.

## Open problems

None for the core.
