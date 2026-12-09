# Blueprint of P008-transfer-lower-bound

Lean names of the paper's nodes. Statuses are computed by the audit, not stored here.

| Label | Kind | Lean name | Notes |
|---|---|---|---|
| def:laws | definition | `Incognita.BatchedBandits.unitLaws`, `LMLExplore.Bandits.dInf`, `InformationTheory.klDiv`, `LMLExplore.klBer` | reused from P003, P006, LMLExplore and Mathlib; `𝒦_inf(P, μ)` is `LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws P μ` |
| def:instance | definition | `Incognita.TransferBandits.unitBandits`, `Incognita.TransferBandits.bestMean` | reused from P003 and P002; suboptimal arm: `(ν a)[id] < bestMean ν` |
| def:size-rule | definition | `Incognita.TransferBandits.SourceSpace`, `sourceMeasure`, `boxSigma`, `IsSizeRule`, `IsSourceStrategy`, `Source`, `sourceData`, `sourceLaw` | reused from P003 |
| def:game | definition | `Incognita.TransferBandits.TransferAlgorithm`, `TransferAlgorithm.ofAlgorithm`, `gameMeasure`, `sourceCount`, `onlineCount`; LML `Learning.Algorithm`, `Learning.trajMeasure`, `Learning.pullCount` | reused from P003 and LML |
| def:drift | definition | `Incognita.TransferBandits.meanBand` (`𝒫_L`, reused from P003); new in `Incognita/TransferBandits/DriftSets.lean`: `strictMeanBand` (`𝒫^<_L`), `oneSidedMeanBand` (`𝒫^+_L`), `strictOneSidedMeanBand` (`𝒫^{+,<}_L`) | `strictMeanBand` uses `TwoSidedDriftBound` and `strictOneSidedMeanBand` uses `DriftBound` from P003 |
| def:class | definition | `Incognita.TransferBandits.IsConsistentOn` | new in `Incognita/TransferBandits/DriftSets.lean`; `IsConsistentOn (meanBand L) π` is definitionally equal to P003's `IsConsistent L π` |
| def:prior-game | definition | `Incognita.TransferBandits.PriorStrategy`, `PriorStrategy.state`, `PriorStrategy.counts` | reused from P003 |
| thm:main | frozen | (i) `Incognita.Statements.P008.lower_bound_lt`; (ii) `Incognita.Statements.P008.lower_bound_gt`; (iii) `Incognita.Statements.P008.lower_bound_eq` | all three items proved by `Incognita.P008.lower_bound_lt`, `lower_bound_gt` and `lower_bound_eq` (`Incognita/P008/LowerBound.lean`) |
| prop:fixed | frozen | `Incognita.Statements.P008.change_of_measure` | proved by `Incognita.P008.change_of_measure` (`Incognita/P008/ChangeOfMeasure.lean`), from `Incognita.P003.fundamental_inequality` with `Z = N_a(T) / T` and `lem:kl` |
| cor:concentration | frozen | `Incognita.Statements.P008.lower_bound_concentrated` | proved by `Incognita.P008.lower_bound_concentrated` (`Incognita/P008/Corollaries.lean`), from `thm:main`, `abs_integral_posPart_sub_le` (`lem:positive-part`) and `ENNReal.liminf_add_of_right_tendsto_zero` |
| cor:source | frozen | (i) `Incognita.Statements.P008.source_lower_bound_le`; (ii) `Incognita.Statements.P008.source_lower_bound_gt` | Theorem 2 of [PMRM26] in the setting of P003; both items proved by `Incognita.P008.source_lower_bound_le` and `source_lower_bound_gt` (`Incognita/P008/Corollaries.lean`), from `thm:main` and `Incognita.P003.priorCounts_isSizeRule` |
| lem:classes | frozen | `Incognita.Statements.P008.drift_classes` | marked as a main contribution (reduction from two-sided to one-sided drift) proved by `Incognita.P008.drift_classes` (`Incognita/P008/Classes.lean`), with `strictMeanBand_subset_meanBand`, `strictMeanBand_subset_strictOneSidedMeanBand`, `isConsistentOn_anti`, `ofAlgorithm_isConsistentOn_unitBandits` |
| cite:INC-P003-cor:fundamental | cited | `Incognita.P003.fundamental_inequality` | proved in P003 |
| cite:INC-P003-lem:prior-game | cited | `Incognita.P003.constSize_isSizeRule`, `Incognita.P003.priorCounts_isSizeRule` | proved in P003 |
| cite:INC-P003-prop:witness | cited | `Incognita.P003.ofAlgorithm_isConsistent`, `Incognita.P003.ucb_isConsistentOnUnit`, `Incognita.P003.exists_isConsistent` | proved in P003 |
| cite:INC-P006-prop:kinf | cited | `Incognita.BatchedBandits.dInf_unitLaws_eq_top_of_one_le`, `dInf_unitLaws_eq_zero_of_lt_integral`, `klBer_le_dInf_unitLaws`, `dInf_unitLaws_le_ofReal_log`, `dInf_unitLaws_bernoulliMeasure` | proved in P006 |
| lem:kl | frozen | `Incognita.Statements.P008.kl_ber_lower_bound` | proved by `Incognita.P008.kl_ber_lower_bound` (`Incognita/P008/Appendix.lean`), which is `Incognita.P008.ereal_mul_log_sub_log_two_le_klBer` (`Incognita/P008/ChangeOfMeasure.lean`); witness: `Incognita.P008.kl_ber_lower_bound_satisfiable` |
| lem:window | frozen | `Incognita.Statements.P008.window_alternative` | proved by `Incognita.P008.window_alternative` (`Incognita/P008/Appendix.lean`), which is `Incognita.P008.exists_window` (`Incognita/P008/Alternative.lean`); witness: `Incognita.P008.window_alternative_satisfiable` |
| lem:alternative | frozen | `Incognita.Statements.P008.alternative_in_drift_set` | proved by `Incognita.P008.alternative_in_drift_set` (`Incognita/P008/Appendix.lean`), from `Incognita.P008.exists_alternative` (`Incognita/P008/Alternative.lean`), `mem_unitBandits_of_mem` and `integral_id_le_bestMean`; witness: `Incognita.P008.alternative_in_drift_set_satisfiable` |
| lem:rate | frozen | (first claim) `Incognita.Statements.P008.consistency_rate_target`; (second claim) `Incognita.Statements.P008.consistency_rate_alt` | proved by `Incognita.P008.consistency_rate_target` and `consistency_rate_alt` (`Incognita/P008/Appendix.lean`), from `Incognita.P008.tendsto_integral_onlineCount_div` and `eventually_log_div_sum_ge` (`Incognita/P008/LowerBound.lean`); the best mean of `ν₂` is attained (`exists_eq_ciSup_of_finite`), necessarily at `a`; witnesses: `Incognita.P008.consistency_rate_target_satisfiable`, `consistency_rate_alt_satisfiable` |
| lem:constants | frozen | `Incognita.Statements.P008.kinf_constants` | proved by `Incognita.P008.kinf_constants` (`Incognita/P008/Appendix.lean`), from `Incognita.P008.constants` (`Incognita/P008/Alternative.lean`); witness: `Incognita.P008.kinf_constants_satisfiable` |
| lem:one-horizon | frozen | `Incognita.Statements.P008.one_horizon_bound` | proved by `Incognita.P008.one_horizon_bound` (`Incognita/P008/Appendix.lean`), from `Incognita.P008.tendsto_integral_onlineCount_div` and `Incognita.P008.one_horizon` (`Incognita/P008/LowerBound.lean`) after dividing by `(𝒦_a + ε) ln T` for `T ≥ max T₀' 2`; witness: `Incognita.P008.one_horizon_bound_satisfiable` |
| lem:positive-part | frozen | (a) `Incognita.Statements.P008.pos_part_sub`; (b) `Incognita.Statements.P008.pos_part_expectation` | proved by `Incognita.P008.pos_part_sub` (Mathlib `max_sub_max_le_max`, `abs_max_sub_max_le_abs`) and `Incognita.P008.pos_part_expectation`, both in `Incognita/P008/PositivePart.lean`, which imports only `Mathlib.MeasureTheory.Integral.Bochner.Basic` like the frozen file (with more imports the `NormedSpace ℝ ℝ` instance of the Bochner integral elaborates through `RCLike`, and the type is no longer syntactically the frozen one); `Incognita.P008.abs_integral_posPart_sub_le` (`Incognita/P008/Corollaries.lean`, used by `cor:concentration`) now calls it; witnesses: `Incognita.P008.pos_part_sub_satisfiable`, `pos_part_expectation_satisfiable` |

## Modelling decisions

P008 is an external paper (`source = "[PMRM26]"`, Theorem 2 and the lower-bound half of Proposition 4,
plus the generalisation to size rules, four drift sets and non-unique optimal arms) built on the
setting of P003 (`Incognita/TransferBandits/`) and the `𝒦_inf` properties of P006
(`Incognita/BatchedBandits/KInf.lean`). All objects of `literature/notes/PMRM26.md` agree with
`paper.tex` under the P003 reading recorded in `DOSSIER.md` ("Correspondence with the source").

1. **Reuse of P003, P006, P002, LMLExplore and Mathlib.**
   - Arms: a finite type `α` with `[Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]` and
     `2 ≤ Fintype.card α` (the paper's `K ≥ 2`), as in P003 and P002. Statements that index a
     prior bandit game (`cor:source`), sum over `k ≠ a` (`prop:fixed`), or mention `IsConsistentOnUnit`
     (`lem:classes`) also take `[DecidableEq α]`.
   - Instances and means: `Incognita.TransferBandits.unitBandits α` (P003) for `𝒫^K`, Bochner
     integral `(ν k)[id]` for `μ_k`, and `Incognita.TransferBandits.bestMean ν = ⨆ k, (ν k)[id]`
     (P002) for `μ⋆`. Suboptimality of `a` is `(ν a)[id] < bestMean ν` (equivalent to
     `∃ b, (ν a)[id] < (ν b)[id]` on a finite type). In `cor:source`, the unique optimal arm
     "arm 1" is a parameter `aStar : α` with `∀ k, k ≠ aStar → (ν k)[id] < (ν aStar)[id]`, and
     suboptimal arms are `a ≠ aStar`.
   - `𝒦_inf(P, μ)`: `LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws P μ` in `ℝ≥0∞`,
     matching P006 (`depends_on` includes `P006v1:def:kinf` and `P006v1:prop:kinf`). By
     `Incognita.BatchedBandits.Relations.unitLaws_eq_image_unitIntervalLaws`, `unitLaws` is the
     image of LMLExplore's `unitIntervalLaws` in `Measure ℝ`.
   - Source space, size rules, source strategies, transfer learners, prior bandit games and the law
     of the game: reused verbatim from P003 (`SourceSpace`, `sourceMeasure`, `IsSizeRule`,
     `IsSourceStrategy`, `TransferAlgorithm`, `TransferAlgorithm.ofAlgorithm`, `gameMeasure`,
     `onlineCount`, `PriorStrategy`, `PriorStrategy.counts`). As in P003, horizons of a source
     strategy `ρ : ℕ → SourceSpace α → α → ℕ` (and of `f`, `g` in `cor:source`) are indexed by all
     `T : ℕ`; the value at `T = 0` plays no role in the asymptotic statements, and the finite-mean
     hypothesis of `thm:main` and `cor:concentration` is stated for `1 ≤ T` (matching the paper's
     `T ≥ 1`).
2. **New definitions (`Incognita/TransferBandits/DriftSets.lean`).**
   - The four drift sets (`def:drift`): `meanBand L` (`𝒫_L`, reused from P003), plus
     `strictMeanBand L` (`𝒫^<_L`, using P003's `TwoSidedDriftBound`), `oneSidedMeanBand L`
     (`𝒫^+_L`, `μ_k - μ'_k ≤ L_k`), and `strictOneSidedMeanBand L` (`𝒫^{+,<}_L`, using P003's
     `DriftBound`). In `thm:main` and `cor:concentration`, "`ℐ` is one of the four drift sets" is
     stated directly as the four-way disjunction
     `I = meanBand L ∨ I = strictMeanBand L ∨ I = oneSidedMeanBand L ∨ I = strictOneSidedMeanBand L`.
   - Consistency on an arbitrary set of pairs (`def:class`): `IsConsistentOn I π`, replacing
     `meanBand L` in P003's `IsConsistent L π` by `I : Set (Kernel α ℝ × Kernel α ℝ)`. Thus
     `IsConsistentOn (meanBand L) π` is definitionally equal to `IsConsistent L π`. In `cor:source`,
     we write `IsConsistent L π` directly to match P003.
3. **Extended-real arithmetic and `liminf`/`limsup` conventions.**
   - In `thm:main`, `cor:concentration` and `cor:source`, expectations of counts and sizes are
     Lebesgue integrals `∫⁻` in `ℝ≥0∞`, and ratios `E[N_a(T)] / ln T`, `E_{ν'}[N'^{(T)}_a] / ln T`
     are taken in `ℝ≥0∞` by dividing by `ENNReal.ofReal (Real.log T)`. At `T ≤ 1`,
     `ENNReal.ofReal (Real.log T) = 0`, which does not affect `liminf` or `limsup` along `atTop`.
   - In `ℝ≥0∞`, `0 * ⊤ = 0`, `c / ⊤ = 0` for every `c` (handling `μ⋆ = 1`, where `𝒦_a = ∞`, as
     bound `0`), and subtraction `1 - u` is truncated at `0`, so
     `1 - 𝒦'_a * x_a(T)` in `ℝ≥0∞` is exact for `(1 - 𝒦'_a x_a(T))_+` (and similarly inside the
     integral of `cor:concentration`). `liminf` and `limsup` in `ℝ≥0∞` have no junk values.
   - In `prop:fixed`, the right-hand side `(1 - E[N_a(T)]/T) ln(T / ∑_{k ≠ a} Ẽ[N_k(T)]) - ln 2`
     can be negative (down to `-ln 2`), while `ln(T / 0) = ∞` and `0 · ∞ = 0`. We write it in
     `EReal` using Mathlib's `ENNReal.log ((T : ℝ≥0∞) / S)`: for `1 ≤ T`, `T / 0 = ⊤` and
     `ENNReal.log ⊤ = ⊤`, while `0 * ⊤ = 0` in `EReal`, and `S ≤ T` guarantees `T / S ≥ 1` so
     `ENNReal.log (T / S) = Real.log (T / S) ≥ 0` when `S > 0`.
   - In `cor:concentration`, the concentration hypothesis `E_{ν'} |N'^{(T)}_a - E_{ν'}[N'^{(T)}_a]| / ln T → 0`
     uses Bochner integrals in `ℝ`; because `E_{ν'}[N'^{(T)}_a] < ∞` for `T ≥ 1` and `ρ T` is
     measurable, `N'^{(T)}_a` is integrable under `sourceMeasure ν'` for every `T ≥ 1`, so the
     Bochner integrals are exact.
4. **Headline results and appendix lemmas frozen.**
   The first statements pull request froze all results of Section 4 (`sec:main`): `thm:main` split
   by item into `lower_bound_lt` (i), `lower_bound_gt` (ii), `lower_bound_eq` (iii) (each including
   the constant bounds `0 < 𝒦_a` and `0 < 𝒦'_a < ∞` or `𝒦'_a = 0`, which exhaust the theorem's
   claims; in (iii) the constant claims are unconditional and only the bound assumes
   `limsup x_a(T) < ∞`, as in the paper); `prop:fixed` (`change_of_measure`); `cor:concentration`
   (`lower_bound_concentrated`); `cor:source` split into `source_lower_bound_le` (i) and
   `source_lower_bound_gt` (ii); and `lem:classes` (`drift_classes`).
   The second statements pull request freezes all seven remaining appendix lemmas (9 statements):
   `lem:kl` (`kl_ber_lower_bound`), `lem:window` (`window_alternative`), `lem:alternative`
   (`alternative_in_drift_set`), `lem:rate` split into its two claims (`consistency_rate_target`,
   `consistency_rate_alt`), `lem:constants` (`kinf_constants`), `lem:one-horizon`
   (`one_horizon_bound`), and `lem:positive-part` split into its two items (`pos_part_sub`,
   `pos_part_expectation`). Fresh names distinct from the existing helper lemmas in `Incognita/P008/`
   are used so that every frozen statement is faithful to `paper.tex` and goes through the normal
   `prove` and proof-marker workflow.
5. **Exact real conversions in `one_horizon_bound` (`lem:one-horizon`).**
   In `lem:one-horizon`, `bestMean ν < 1` and `L a > 0` imply `0 < 𝒦_a < ∞` and `𝒦'_a < ∞`
   (by `lem:constants`), and `hfin` gives `∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν') < ∞` for all
   `T ≥ 1`. Hence converting `𝒦_a`, `𝒦'_a`, and `E_{ν'}[N'^{(T)}_a]` to `ℝ` via `.toReal` for
   `T ≥ T₀ ≥ 2` is exact with no junk values, and the inequality `y(T) ≥ R_T / (𝒦_a + ε)` is stated
   directly in `ℝ` as printed in `eq:one-horizon-2`. The paper's exponent `α ∈ (0, 1)` is renamed
   `c` in `consistency_rate_alt` and `one_horizon_bound` to avoid clashing with the arm type `α`.

## Back-translations

### `Incognita.Statements.P008.lower_bound_lt` (`thm:main`(i))

*Read from the Lean alone:* For a finite type `α` with measurable singletons and at least `2`
elements, a positive vector `L : α → ℝ`, a set `I` equal to one of `meanBand L`, `strictMeanBand L`,
`oneSidedMeanBand L`, `strictOneSidedMeanBand L`, a transfer learner `π` satisfying
`IsConsistentOn I π`, a pair `(ν, ν') ∈ I`, a sequence `ρ` of size rules such that for every
`T ≥ 1` and every arm `k`, `∫⁻ ω, ρ T ω k ∂(sourceMeasure ν') < ∞`, and an arm `a` with
`(ν a)[id] < bestMean ν` and `(ν' a)[id] < bestMean ν - L a`: writing
`𝒦_a := dInf unitLaws (ν a) (bestMean ν)` and `𝒦'_a := dInf unitLaws (ν' a) (bestMean ν - L a)` in
`ℝ≥0∞`, we have `0 < 𝒦_a`, `0 < 𝒦'_a < ∞`, and in `ℝ≥0∞`
`(liminf_{T → ∞} (1 - 𝒦'_a * (∫⁻ ω, ρ T ω a ∂(sourceMeasure ν')) / ofReal (log T))) / 𝒦_a ≤ liminf_{T → ∞} (∫⁻ x, onlineCount a x.2 ∂(gameMeasure ν' (ρ T) ν π T)) / ofReal (log T)`.

*Differences with `thm:main`(i):* Arms are an arbitrary finite type `α` (`2 ≤ Fintype.card α`)
rather than `[K]`; stacks and rounds are 0-based (from P003); `ρ` is indexed by all `T : ℕ` (the
value at `T = 0` plays no role, and the finite-mean hypothesis is required for `1 ≤ T`);
expectations, ratios, truncated subtraction `1 - u = (1 - u)_+`, division by `∞` (`= 0`) and
`liminf` are taken in `ℝ≥0∞` (the terms at `T ≤ 1` do not affect `liminf` along `atTop`). All
claims of `thm:main` that apply in case (i) (`𝒦_a ∈ (0, ∞]`, `𝒦'_a ∈ (0, ∞)`, and (eq:main-i)) are
included.

### `Incognita.Statements.P008.lower_bound_gt` (`thm:main`(ii))

*Read from the Lean alone:* Under the same hypotheses as `lower_bound_lt`, except that
`bestMean ν - L a < (ν' a)[id]`: we have `0 < 𝒦_a`, `𝒦'_a = 0`, and in `ℝ≥0∞`
`1 / 𝒦_a ≤ liminf_{T → ∞} (∫⁻ x, onlineCount a x.2 ∂(gameMeasure ν' (ρ T) ν π T)) / ofReal (log T)`.

*Differences with `thm:main`(ii):* Same conventions as `lower_bound_lt`; `𝒦'_a = 0` directly implies
`𝒦'_a ∈ [0, ∞)` and `0 < 𝒦_a` in `ℝ≥0∞` is `𝒦_a ∈ (0, ∞]`.

### `Incognita.Statements.P008.lower_bound_eq` (`thm:main`(iii))

*Read from the Lean alone:* Under the same hypotheses as `lower_bound_lt`, except that
`(ν' a)[id] = bestMean ν - L a`: we have `0 < 𝒦_a`, `𝒦'_a = 0`, and, if
`limsup_{T → ∞} (∫⁻ ω, ρ T ω a ∂(sourceMeasure ν')) / ofReal (log T) < ∞` in `ℝ≥0∞`, then in `ℝ≥0∞`
`1 / 𝒦_a ≤ liminf_{T → ∞} (∫⁻ x, onlineCount a x.2 ∂(gameMeasure ν' (ρ T) ν π T)) / ofReal (log T)`.

*Differences with `thm:main`(iii):* Same conventions as `lower_bound_lt`; `limsup` is in `ℝ≥0∞`
(no junk values; `T ≤ 1` does not affect `limsup` along `atTop`). As in the paper, `0 < 𝒦_a` and
`𝒦'_a = 0` hold without the `limsup` condition, which is the antecedent of the bound only.

### `Incognita.Statements.P008.change_of_measure` (`prop:fixed`)

*Read from the Lean alone:* For a finite type `α` with decidable equality, measurable singletons
and `2 ≤ Fintype.card α`, a size rule `N`, a transfer learner `π`, a horizon `T ≥ 1`, an arm `a`,
and four instances `ν, ν', ν₂, ν₂' ∈ unitBandits α` such that `ν₂ k = ν k` and `ν₂' k = ν' k` for
all `k ≠ a` and `∫⁻ ω, N ω k ∂(sourceMeasure ν') < ∞` for all `k`: in `EReal`,
`((1 - E[N_a(T)] / T : ℝ≥0∞) : EReal) * ENNReal.log (T / ∑_{k ≠ a} Ẽ[N_k(T)]) - log 2 ≤ ((E_{ν'}[N'_a] * klDiv (ν' a) (ν₂' a) + E[N_a(T)] * klDiv (ν a) (ν₂ a) : ℝ≥0∞) : EReal)`.

*Differences with `prop:fixed`:* Arms are a finite type `α` with `[DecidableEq α]` (for
`Finset.univ.erase a`); rounds and stacks are 0-based (P003). The inequality is stated in `EReal`
(since the right-hand side can be as low as `-ln 2`, while the paper writes "in `[0, ∞]`" for the
left-hand side and handles negative right-hand sides implicitly). Because `1 ≤ T` and
`∑_{k ≠ a} Ẽ[N_k(T)] ≤ T`, `ENNReal.log (T / S)` is `⊤` when `S = 0` and `Real.log (T / S) ≥ 0`
when `S > 0`, and `0 * ⊤ = 0` in `EReal` and `ℝ≥0∞`, matching the paper's conventions
`ln(T / 0) := ∞` and `0 · ∞ := 0`.

### `Incognita.Statements.P008.lower_bound_concentrated` (`cor:concentration`)

*Read from the Lean alone:* Under the hypotheses of `thm:main`, assuming additionally
`(ν' a)[id] ≠ bestMean ν - L a` or `limsup_{T → ∞} E_{ν'}[ρ T ω a] / ofReal (log T) < ∞`, and
`Tendsto (fun T ↦ (∫ ω, |(ρ T ω a : ℝ) - ∫ ω', (ρ T ω' a : ℝ) ∂(sourceMeasure ν')| ∂(sourceMeasure ν')) / Real.log T) atTop (𝓝 0)`:
in `ℝ≥0∞`,
`(liminf_{T → ∞} ∫⁻ ω, (1 - 𝒦'_a * ((ρ T ω a : ℝ≥0∞) / ofReal (log T))) ∂(sourceMeasure ν')) / 𝒦_a ≤ liminf_{T → ∞} (∫⁻ x, onlineCount a x.2 ∂(gameMeasure ν' (ρ T) ν π T)) / ofReal (log T)`.

*Differences with `cor:concentration`:* Same conventions as `lower_bound_lt`. The concentration
hypothesis uses Bochner integrals in `ℝ` (exact for `T ≥ 1` because `ρ T` is measurable and has
finite `∫⁻`); the expectation on the right-hand side of the conclusion uses `∫⁻` and truncated
subtraction `1 - u` in `ℝ≥0∞`, which is exact for `(1 - 𝒦'_a N'^{(T)}_a / ln T)_+` for `T ≥ 2`.

### `Incognita.Statements.P008.source_lower_bound_le` (`cor:source`(i))

*Read from the Lean alone:* For a finite type `α` with decidable equality, measurable singletons
and `2 ≤ Fintype.card α`, positive `L`, `π` satisfying `IsConsistent L π`, `(ν, ν') ∈ meanBand L`,
an arm `aStar` strictly maximising `(ν k)[id]` (`∀ k ≠ aStar, (ν k)[id] < (ν aStar)[id]`),
sequences `f : ℕ → ℕ` and `g : ℕ → PriorStrategy α`, and an arm `a ≠ aStar` with
`(ν' a)[id] ≤ (ν aStar)[id] - L a` and
`limsup_{T → ∞} (∫⁻ ω, (g T).counts (f T) ω a ∂(sourceMeasure ν')) / ofReal (log T) < ∞`: in
`ℝ≥0∞`,
`(liminf_{T → ∞} (1 - dInf unitLaws (ν' a) ((ν aStar)[id] - L a) * (E_{ν'}[(g T).counts (f T) ω a] / ofReal (log T)))) / dInf unitLaws (ν a) ((ν aStar)[id]) ≤ liminf_{T → ∞} E[N_a(T)] / ofReal (log T)`.

*Differences with `cor:source`(i) and [PMRM26, Theorem 2(i)]:* Arm `1` is replaced by a parameter
`aStar : α`; `f` and `g` are indexed by all `T : ℕ` (`T = 0` plays no role); learners observe the
source data `D` rather than the ordered prior history (P003's setting, recorded in `paper.tex` and
`DOSSIER.md`); when `(ν aStar)[id] = 1`, `dInf = ∞` and the lower bound is `0` (as stated after
`cor:source`); ratios, positive part, `limsup` and `liminf` are in `ℝ≥0∞`.

### `Incognita.Statements.P008.source_lower_bound_gt` (`cor:source`(ii))

*Read from the Lean alone:* Under the setting of `source_lower_bound_le`, for an arm `a ≠ aStar`
with `(ν aStar)[id] - L a < (ν' a)[id]`: in `ℝ≥0∞`,
`1 / dInf unitLaws (ν a) ((ν aStar)[id]) ≤ liminf_{T → ∞} E[N_a(T)] / ofReal (log T)`.

*Differences with `cor:source`(ii) and [PMRM26, Theorem 2(ii)]:* Same conventions as
`source_lower_bound_le`.

### `Incognita.Statements.P008.drift_classes` (`lem:classes`)

*Read from the Lean alone:* For a finite type `α` with decidable equality, measurable singletons
and `2 ≤ Fintype.card α`, and positive `L : α → ℝ`:
(1) `strictMeanBand L ⊆ meanBand L ⊆ oneSidedMeanBand L` and
`strictMeanBand L ⊆ strictOneSidedMeanBand L ⊆ oneSidedMeanBand L`;
(2) `I₁ ⊆ I₂` implies `IsConsistentOn I₂ π → IsConsistentOn I₁ π`;
(3) hence the reverse inclusions among `IsConsistentOn` on the four drift sets;
(4) for every LML bandit algorithm `σ` satisfying `IsConsistentOnUnit σ`, its source-ignoring
learner `TransferAlgorithm.ofAlgorithm σ` satisfies `IsConsistentOn` on `unitBandits α ×ˢ unitBandits α`
and on each of the four drift sets;
(5) there exists an LML bandit algorithm `σ` satisfying `IsConsistentOnUnit σ`.

*Differences with `lem:classes`:* Makes explicit the standing assumption `2 ≤ Fintype.card α` of
`def:instance` (ensuring `Nonempty α` for existence of a consistent algorithm) and `[DecidableEq α]`
(required by `IsConsistentOnUnit`); writes out membership of `π^σ` in all four classes explicitly.

### `Incognita.Statements.P008.kl_ber_lower_bound` (`lem:kl`)

*Read from the Lean alone:* For real numbers `p, q ∈ [0, 1]`, in `EReal`,
`((ENNReal.ofReal (1 - p) : ℝ≥0∞) : EReal) * ENNReal.log (ENNReal.ofReal (1 - q))⁻¹ - (Real.log 2 : EReal) ≤ (LMLExplore.klBer p q : EReal)`.

*Differences with `lem:kl`:* `kl(p, q)` is LMLExplore's `klBer p q` in `ℝ≥0∞` cast to `EReal`; the
inequality is stated in `EReal` so that negative left-hand sides down to `-ln 2` are exact, while
`ENNReal.log (ENNReal.ofReal (1 - q))⁻¹` equals `⊤` at `q = 1` and `Real.log (1 / (1 - q))` for
`q < 1`, and `0 * ⊤ = 0` in `EReal`, matching `ln(1 / 0) := ∞` and `0 · ∞ := 0`.

### `Incognita.Statements.P008.window_alternative` (`lem:window`)

*Read from the Lean alone:* For a law `P ∈ unitLaws`, a real `μ` with `P[id] ≤ μ` and `μ < 1`, and
positive reals `η, ε > 0`, there exists `Q ∈ unitLaws` such that `μ < Q[id]`, `Q[id] < μ + η`, and
`klDiv P Q ≤ dInf unitLaws P μ + ENNReal.ofReal ε` in `ℝ≥0∞`.

*Differences with `lem:window`:* `𝒫` is `Incognita.BatchedBandits.unitLaws`, means are Bochner
integrals `·[id]`, `KL` is Mathlib's `klDiv`, `𝒦_inf` is `dInf unitLaws`, and the divergence bound
is in `ℝ≥0∞` using `ENNReal.ofReal ε` (exact since `ε > 0`).

### `Incognita.Statements.P008.alternative_in_drift_set` (`lem:alternative`)

*Read from the Lean alone:* For a finite type `α` with measurable singletons and `2 ≤ Fintype.card α`,
positive `L : α → ℝ`, a set `I` equal to one of the four drift sets `meanBand L`, `strictMeanBand L`,
`oneSidedMeanBand L`, `strictOneSidedMeanBand L`, a pair `(ν, ν') ∈ I` with `bestMean ν < 1`, an arm
`a` with `(ν a)[id] < bestMean ν`, and `ε > 0`, there exist kernels `ν₂, ν₂' : Kernel α ℝ` such that
`ν₂ a ∈ unitLaws`, `ν₂' a ∈ unitLaws`, `ν₂ k = ν k` and `ν₂' k = ν' k` for all `k ≠ a`, `(ν₂, ν₂') ∈ I`,
`bestMean ν < (ν₂ a)[id]`, `(ν₂ k)[id] < bestMean ν₂` for all `k ≠ a`,
`klDiv (ν a) (ν₂ a) ≤ dInf unitLaws (ν a) (bestMean ν) + ENNReal.ofReal ε`,
`klDiv (ν' a) (ν₂' a) ≤ dInf unitLaws (ν' a) (bestMean ν - L a) + ENNReal.ofReal ε`, and
`bestMean ν - L a < (ν' a)[id] → ν₂' a = ν' a`.

*Differences with `lem:alternative`:* Arms are a finite type `α` (`2 ≤ Fintype.card α`); instead of
separately quantifying `Q, Q'` and applying an update map, the statement quantifies `ν₂, ν₂'`
directly with `ν₂ a, ν₂' a ∈ unitLaws` and agreement outside `a` (equivalent on discrete `α`).
Divergence bounds are in `ℝ≥0∞` using `ENNReal.ofReal ε`.

### `Incognita.Statements.P008.consistency_rate_target` (`lem:rate`, first claim)

*Read from the Lean alone:* For a finite type `α` with measurable singletons and `2 ≤ Fintype.card α`,
a subset `I ⊆ unitBandits α ×ˢ unitBandits α`, a transfer learner `π` with `IsConsistentOn I π`, a
source strategy `ρ`, an arm `a`, and a pair `(ν, ν') ∈ I` with `(ν a)[id] < bestMean ν`,
`Tendsto (fun T : ℕ ↦ (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / T) atTop (𝓝 0)`.

*Differences with `lem:rate` (first claim):* Arms are a finite type `α` with `2 ≤ Fintype.card α`
(the standing assumption of `def:instance`); `ρ` is indexed by all `T : ℕ`; rounds and stacks are
0-based; the expectation is the Bochner integral matching `IsConsistentOn`.

### `Incognita.Statements.P008.consistency_rate_alt` (`lem:rate`, second claim)

*Read from the Lean alone:* For a finite type `α` with decidable equality, measurable singletons and
`2 ≤ Fintype.card α`, `I ⊆ unitBandits α ×ˢ unitBandits α`, `π` with `IsConsistentOn I π`, a source
strategy `ρ`, an arm `a`, a pair `(ν₂, ν₂') ∈ I` such that `(ν₂ k)[id] < bestMean ν₂` for every
`k ≠ a`, and `c ∈ (0, 1)`, there exists `T₀ : ℕ` such that for every `T ≥ T₀`, in `EReal`,
`(((1 - c) * Real.log T : ℝ) : EReal) ≤ ENNReal.log ((T : ℝ≥0∞) / ∑ k ∈ Finset.univ.erase a, ∫⁻ x, (onlineCount k x.2 : ℝ≥0∞) ∂(gameMeasure ν₂' (ρ T) ν₂ π T))`.

*Differences with `lem:rate` (second claim):* Same arm/round/stack conventions; `[DecidableEq α]` for
`Finset.univ.erase a`; exponent `α ∈ (0, 1)` renamed `c`; counts integrated in `ℝ≥0∞` and logarithm
written with `ENNReal.log` in `EReal` (matching `change_of_measure`, with `ln(T / 0) = ⊤` for
`T ≥ 1`; any witness `T₀` automatically satisfies `T₀ ≥ 1`).

### `Incognita.Statements.P008.kinf_constants` (`lem:constants`)

*Read from the Lean alone:* For a finite type `α` with `[MeasurableSpace α]` and `2 ≤ Fintype.card α`,
`ν, ν' ∈ unitBandits α`, positive `L : α → ℝ`, and an arm `a` with `(ν a)[id] < bestMean ν`, writing
`𝒦_a := dInf unitLaws (ν a) (bestMean ν)` and `𝒦'_a := dInf unitLaws (ν' a) (bestMean ν - L a)` in
`ℝ≥0∞`: `0 < 𝒦_a`, `𝒦_a < ∞ ↔ bestMean ν < 1`, `𝒦'_a < ∞`, `(ν' a)[id] < bestMean ν - L a → 0 < 𝒦'_a`,
and `bestMean ν - L a ≤ (ν' a)[id] → 𝒦'_a = 0`.

*Differences with `lem:constants`:* Arms are a finite type `α` (`2 ≤ Fintype.card α`); `𝒦_a ∈ (0, ∞]`
and `𝒦'_a ∈ [0, ∞)` are expressed as `0 < 𝒦_a` and `𝒦'_a < ∞` in `ℝ≥0∞`.

### `Incognita.Statements.P008.one_horizon_bound` (`lem:one-horizon`)

*Read from the Lean alone:* Under the hypotheses of `lower_bound_lt` together with `bestMean ν < 1`
(without any condition comparing `(ν' a)[id]` to `bestMean ν - L a`):
(1) `Tendsto (fun T : ℕ ↦ (∫ x, (onlineCount a x.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / T) atTop (𝓝 0)`;
(2) for every `ε > 0` and `c ∈ (0, 1)`, there exist `κ' : ℝ` and `T₀ : ℕ` with `0 ≤ κ'`, `2 ≤ T₀`,
`κ' ≤ (dInf unitLaws (ν' a) (bestMean ν - L a)).toReal + ε`,
`bestMean ν - L a < (ν' a)[id] → κ' = 0`, and, for every `T ≥ T₀`,
`(((1 - E[N_a(T)] / T) * (1 - c) - Real.log 2 / Real.log T - ((∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')).toReal / Real.log T) * κ') / ((dInf unitLaws (ν a) (bestMean ν)).toReal + ε)) ≤ E[N_a(T)] / Real.log T`,
where `E[N_a(T)]` is the Bochner integral of `(onlineCount a x.2 : ℝ)` under `gameMeasure ν' (ρ T) ν π T`.

*Differences with `lem:one-horizon`:* Same arm/round/stack conventions; exponent `α ∈ (0, 1)` renamed
`c`; `𝒦_a`, `𝒦'_a`, and `E_{ν'}[N'^{(T)}_a]` are converted to `ℝ` via `.toReal` (all three are finite
for `T ≥ T₀ ≥ 2` by `bestMean ν < 1`, `L a > 0`, and `hfin`, so `.toReal` is exact).

### `Incognita.Statements.P008.pos_part_sub` (`lem:positive-part`(a))

*Read from the Lean alone:* For all `a, b : ℝ`,
`max a 0 - max b 0 ≤ max (a - b) 0` and `|max a 0 - max b 0| ≤ |a - b|`.

*Differences with `lem:positive-part`(a):* `x_+ := max(x, 0)` is written `max x 0`.

### `Incognita.Statements.P008.pos_part_expectation` (`lem:positive-part`(b))

*Read from the Lean alone:* For a measurable space `Ω`, a probability measure `μ` on `Ω`, an
integrable function `N : Ω → ℝ`, a real `δ`, and `D ≥ 0`,
`|(∫ ω, max (δ - D * N ω) 0 ∂μ) - max (δ - D * ∫ ω, N ω ∂μ) 0| ≤ D * ∫ ω, |N ω - ∫ ω', N ω' ∂μ| ∂μ`.

*Differences with `lem:positive-part`(b):* The random variable is `N : Ω → ℝ` on an arbitrary
probability space `(Ω, μ)`, expectations are Bochner integrals `∫ · ∂μ`, and `x_+` is `max x 0`.

## Open problems

None. Every result of the paper (main text and appendices) is now frozen.
