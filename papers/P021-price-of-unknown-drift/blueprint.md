# Blueprint of P021-price-of-unknown-drift

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

The paper has 58 results to freeze (the cited results excepted) and 30 definitions, the assumption
included. They do not fit in one statements pull request (AGENTS.md §6.1). The first one added the definitions
of the core (Sections 3 to 5): the instances, the drift, the regret exponent, the profiles, the class of
robust learners, the constant, the assumption on the sizes and the learner Robust-Transfer, with their
checks. The second one freezes thm:main, cor:levels, lem:constant and cor:count. The next ones are in "Plan of
the next pull requests" below.

Proofs of lem:constant: `Incognita/P021/Constant.lean`. Proofs of cor:levels and cor:count: `Incognita/P021/ConstantFormulas.lean`.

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
| `trimmedSum` | known case `trimmedSum_eq_sum` (the sum over any set of `M - q` indices that carries the smallest values); limit cases `trimmedSum_zero`, `trimmedSum_card` |
| `perturbedRobustConstant` | `perturbedRobustConstant_mem_Icc` (it is in `[0, 1]`, eq:Phi); known case `perturbedRobustConstant_zero` (`Φ_{0,0} = 𝒦_a D_a`) |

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

## Plan of the next pull requests

1. **Lemmas of Appendices B to F**: prop:paid, cor:perfect, prop:exchange, lem:finite, lem:uniform,
   lem:moment, lem:typical, lem:best, lem:sub, cor:complete. New object: the own profile `β^π` (eq:own).
2. **Exact exponents**, then **the worst case**, then **scenarios and compact classes**, then **insurance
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

## Open problems

None for the core. The remark rem:index (the index of Robust-Transfer for the profile of cor:count is the
largest of `M + 1` indices) is not a result of the paper, and is not frozen. It will be considered with
def:handicap, which uses these indices.
