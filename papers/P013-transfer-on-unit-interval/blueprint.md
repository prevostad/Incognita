# Blueprint of P013-transfer-on-unit-interval

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:laws | definition | laws: `Incognita.TransferBandits.unitBandits` (instances, P003), `LMLExplore.Identification.unitIntervalLaws` (alternatives); `KL`: Mathlib's `InformationTheory.klDiv`; mean: `P[id]` | `𝒦_inf(P, μ)`: `LMLExplore.Identification.kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ` (decision 7) |
| def:distances | definition | `Incognita.TransferBandits.unitIpm`, `unitTvClass`, `unitKsClass`, `unitW1Class`, `unitMeanClass`, `unitDistanceClasses` | `Incognita/TransferBandits/UnitDrift.lean`; relations with `tvDist`, `wassersteinEDist` and P002's `ipm`: decision 9 |
| def:model | definition | reused from P003: `TransferAlgorithm`, `gameMeasure`, `constSize`, `onlineCount`; `bestMean` (P002) | source sizes: decision 6 (random sizes are measurable size maps, not P003's `IsSizeRule`) |
| def:class | definition | `Incognita.TransferBandits.unitDriftClass`, `IsConsistentOnSizes` | `Cons(N')` is `IsConsistentOnSizes (unitDriftClass 𝓕 L) N'` |
| def:constant | definition | `Incognita.TransferBandits.unitAltPairs`, `unitProgramme`, `unitDriftConstant`, `unitArmConstant` | |
| def:rounding | definition | `Incognita.TransferBandits.unitGrid`, `roundPoint`, `roundLaw` | `S_M`, `r_M`, `P ρ_M` (the law of `r_M(X, W)`, an image of `P ⊗ Leb|_{[0,1]}`); the kernel `ρ_M(x, ·)` is `roundLaw M (Measure.dirac x)`; `r_M(x, w) ∈ S_M`: `roundPoint_mem_unitGrid`; `𝒫_M` written inline (laws of `unitIntervalLaws` with `P (S_M)ᶜ = 0`); `Incognita/TransferBandits/UnitRounding.lean` |
| def:p002-algo | definition | reused from P002: `Incognita.TransferBandits.klucbLawTransfer` | |
| def:algo | definition | (next pull request) | decision 8 |
| def:schedule | definition | (next pull request) | |
| def:fast-schedule | definition | (next pull request) | |
| def:naive | definition | (next pull request) | |
| def:constant-M | definition | (next pull request) | |
| prop:lower | frozen | (next pull request) | |
| lem:rounding | frozen | (next pull request) | (a)–(d) |
| thm:refined | frozen | (next pull request) | |
| thm:fast | frozen | (next pull request) | |
| cor:exact | frozen | (next pull request) | |
| prop:gain | frozen | (next pull request) | |
| thm:tv-dual | frozen | (next pull request) | |
| prop:splitting | frozen | (next pull request) | |
| prop:naive | frozen | (next pull request) | |
| prop:grid-barrier | frozen | (next pull request) | |
| thm:main | frozen | (next pull request) | (i)–(iii) |
| cor:optimal | frozen | (next pull request) | |
| prop:fixed-grid | frozen | (next pull request) | |
| prop:rate | frozen | (next pull request) | |
| prop:dirac | frozen | (next pull request) | |
| lem:hat | frozen | (next pull request) | |
| lem:types-count | frozen | (next pull request) | |
| lem:types-source | frozen | (next pull request) | |
| lem:types-dev | frozen | (next pull request) | |
| lem:opt-sched | frozen | (next pull request) | |
| lem:opt-fast | frozen | (next pull request) | |
| lem:w1-emp | frozen | (next pull request) | |
| lem:lsc-unit | frozen | (next pull request) | |
| lem:D-cont | frozen | (next pull request) | |
| lem:sub-sched | frozen | (next pull request) | |
| lem:reduction | frozen | (next pull request) | |
| lem:J-order | frozen | (next pull request) | |
| lem:lsc-d | frozen | (next pull request) | |
| lem:J-limit | frozen | (next pull request) | |
| lem:D-limit | frozen | (next pull request) | |
| lem:strict-loss | frozen | (next pull request) | |
| lem:unround | frozen | (next pull request) | |
| lem:growth | frozen | (next pull request) | |
| lem:perturb | frozen | (next pull request) | |
| lem:projection | frozen | (next pull request) | |
| lem:tv-max-mean | frozen | (next pull request) | |
| lem:empty | frozen | (next pull request) | |
| lem:almost-empty | frozen | (next pull request) | |

## Modelling decisions

1. **Laws on `[0, 1]`.** A law of the game is a measure on `ℝ`; an instance is a kernel of
   `unitBandits α` of [INC-P003] (Markov, each law carried by `[0, 1]`), so the game, the learners
   and the consistency classes of [INC-P003] and [INC-P002] apply unchanged. The alternative laws
   `Q, Q'` of the programme range over LMLExplore's `unitIntervalLaws` (a set of
   `ProbabilityMeasure ℝ`), reused rather than redefined, and whose weak topology is the paper's
   (needed by lem:lsc-unit, lem:lsc-d, lem:J-limit). The mean `m(P)` is `P[id]`.
2. **KL.** Mathlib's `klDiv` (`ℝ≥0∞`). For probability measures it is the paper's `KL`: `∞` unless
   `P ≪ Q`; when `P ≪ Q` and `log dP/dQ` is not `P`-integrable, its negative part is integrable, so
   the paper's integral is `+∞`, which is `klDiv`'s value.
3. **Test functions.** Functions `ℝ → ℝ`; the paper's conditions on `f : [0,1] → [0,1]` (values,
   Lipschitz) are asked on `[0, 1]` only, measurability on `ℝ`. Every such function of the paper
   has an extension in the class, and two extensions have the same integrals against laws carried
   by `[0, 1]`, so `unitIpm` is the paper's `d_𝓕`. The Kolmogorov class uses `𝟙_{(-∞, s]}`,
   `s ∈ [0, 1]`, equal to the paper's `𝟙_{[0, s]}` on `[0, 1]`.
4. **"`d` is one of the four".** The statements will take `𝓕 ∈ unitDistanceClasses` (or a specific
   class for the results on total variation, `W₁` or the mean gap only), never a general class of
   test functions: a general class would strengthen the paper's results.
5. **Programme and constant.** As in [INC-P002] (`programme`, `driftConstant`): `J_a(x, c)` in
   `ℝ≥0∞` with `ENNReal.ofReal x * KL`, so `0 · ∞ = 0`, and `inf ∅ = ∞`; `D_a(c)` a real `sInf`
   (nonempty for a suboptimal arm). `unitArmConstant 𝓕 L ν ν' a c` evaluates them at `ν_a`, `ν'_a`,
   `L_a` and `μ⋆ = bestMean ν`.
6. **Source sizes.** Deterministic sizes (prop:lower, thm:main): `N' : ℕ → α → ℕ` with the constant
   size rule `constSize (N' T)` of [INC-P003]; consistency for one sequence of sizes is
   `IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π`, a generalisation to any set of pairs of
   P002's `IsLawConsistent` (`isLawConsistent_iff_isConsistentOnSizes`). Random sizes (thm:refined,
   thm:fast, and the lemmas that hold for every sequence of random sizes): any
   `N' : ℕ → SourceSpace α → α → ℕ` with `∀ T, Measurable (N' T)`, since def:model asks only that the
   sizes be measurable functions of the source stacks and `U'`; `gameMeasure` takes any size map.
   The hypothesis is **not** `IsSizeRule` (nor `IsSourceStrategy`) of [INC-P003], which also asks
   that `{N' = n}` depend only on `U'` and on the values in the box of `n`: that class is strictly
   narrower (the look-ahead map is measurable and is not a size rule, `lookahead_not_isSizeRule` in
   `Incognita/P003/Exclusions.lean`), so the statements would be weaker than the paper's. The `U'` of
   [INC-P003] is a sequence of independent uniform variables, where the paper has a variable with
   values in any measurable space. This loses nothing: the statements bear on the game at each
   horizon `T` separately, the sizes `N'(T)` take countably many values, and so their conditional law
   given the source stacks is realised by a measurable function of the stacks and of one uniform
   variable, with the same law of the game (a modelling remark, not formalised). If decision 8 adds
   the uniforms `W'_{k,i}` to the source space, the sizes must still not depend on them.
7. **`𝒦_inf`.** The paper's `𝒦_inf(P, μ)` (constraint `m(Q) ≥ μ`) is LMLExplore's
   `Identification.kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
   (fun Q ↦ (Q : Measure ℝ)[id]) P μ`, with `P : ProbabilityMeasure ℝ`, already used in
   `Incognita/BatchedBandits/KInf.lean` (`Relations.kInfUpper_unitIntervalLaws_le_dInf_unitLaws`):
   no new definition of `𝒦_inf`. LMLExplore's `dInf` over the laws on `[0, 1]` has the strict
   constraint `m(Q) > μ`. For `P` on `[0, 1]`, the two are equal when `μ < 1` (replace `Q` by
   `(1 - ε) Q + ε δ_1`, at a cost of at most `-log(1 - ε)`) and both are `∞` when `μ > 1`; at
   `μ = 1` they differ only for `P = δ_1` (`0` for `𝒦_inf`, `∞` for `dInf`). `𝒦_inf` occurs in the
   statements of thm:refined, prop:gain, prop:splitting, thm:main, prop:fixed-grid, prop:rate,
   prop:dirac, lem:lsc-unit, lem:sub-sched, lem:strict-loss, lem:growth and lem:projection, and in
   the remark after def:constant (`J_a(x, 0) = x 𝒦_inf(ν_a, μ⋆)`, proved for `x > 0`:
   `unitProgramme_zero_right`). In lem:lsc-unit the constraint
   `≥` matters: `dInf` is not lower semicontinuous at `(δ_1, 1)`.
8. **Online randomisation (open, next pull request).** `Rounded-Transfer` rounds the `s`-th
   observation of arm `k` with its own uniform `W_{k,s}` and, with a grid schedule, rounds all
   past observations again with the same `W_{k,s}` at every round. The learners of [INC-P003] are
   kernels from the history; the variables `W_{k,s}`, `W'_{k,i}` must be part of the model (as a
   stack of uniforms drawn with the source data, or as an extension of the reward space to
   `ℝ × [0,1]`). This is decided with the learner, before its statements are frozen.
9. **Relations with existing notions** (`Incognita/TransferBandits/UnitRelations.lean`). On laws of
   `[0, 1]`: `TV` is half of Mathlib's `tvDist` (`unitIpm_unitTvClass_eq_tvDist_div_two`) and `W₁` is
   Tau Ceti's `wassersteinEDist 1` (`unitIpm_unitW1Class_eq_toReal_wassersteinEDist`). On laws
   carried by a finite `S`, `d_𝓕` is P002's `ipm` between vectors (`unitIpm_eq_ipm_lawVec`), for
   def:algo and lem:reduction on `S_M`. For laws carried by a finite `S ⊆ [0, 1]`, `J_a(x, c)` is at
   most P002's `programme` on `S` (`unitProgramme_le_programme`), and `D_a(c)` is at least P002's
   `driftConstant` (`driftConstant_le_unitDriftConstant`, when the set of the infimum is nonempty):
   inequalities, because the alternatives on `[0, 1]` include those on `S`; for def:constant-M. For
   the mean gap, `Θ` is P008's `strictMeanBand L`
   (`unitDriftClass_unitMeanClass`). `IsConsistentOnSizes` is P010's `IsConsistentAgainst` for one
   deterministic strategy on `meanBand L` (`isConsistentAgainst_iff_isConsistentOnSizes`) and follows
   from P008's `IsConsistentOn` (`IsConsistentOn.isConsistentOnSizes`). `r_M` is LMLExplore's
   `ProbabilityTheory.stochasticRound` between the two neighbours of `x`, except at `w = M x - j`
   (`ofReal_roundPoint_eq_stochasticRound`).

## Back-translations

None yet: no frozen statement in this pull request.

## Open problems

None yet.
