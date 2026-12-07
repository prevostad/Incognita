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
| lem:kl | lemma | `Incognita.P008.ereal_mul_log_sub_log_two_le_klBer` (proved; frozen statement in the next statements pull request of P008) | not frozen in the first statements pull request (size); proved in `EReal`, `ln (1 / 0) = ∞` as `ENNReal.log 0⁻¹ = ⊤` |
| lem:window | lemma | `Incognita.P008.exists_window` (proved; frozen statement in the next statements pull request of P008) | not frozen in the first statements pull request (size); `Incognita/P008/Alternative.lean`: the mixture by `Incognita.BatchedBandits.mix_mem_unitLaws`, its divergence by `Incognita.klDiv_mix_le` |
| lem:alternative | lemma | `Incognita.P008.exists_alternative` (proved; frozen statement in the next statements pull request of P008) | not frozen in the first statements pull request (size); (b) is stated as `μ⋆ < m(ν₂_a)` and `m(ν₂_k) < m(ν₂_a)` for `k ≠ a`; helpers `exists_update`, `mem_of_update`, `mem_unitBandits_of_mem` |
| lem:rate | lemma | `Incognita.P008.tendsto_integral_onlineCount_div` (first claim), `Incognita.P008.eventually_log_div_sum_ge` (second claim) (proved; frozen statement in the next statements pull request of P008) | not frozen in the first statements pull request (size); the second claim in `EReal`, with `ENNReal.log (T / S)` as in `prop:fixed`, for every `c > 0` |
| lem:constants | lemma | `Incognita.P008.constants` (proved; frozen statement in the next statements pull request of P008) | not frozen in the first statements pull request (size) |
| lem:one-horizon | lemma | `Incognita.P008.one_horizon` (proved in the form of the notes; frozen statement in the next statements pull request of P008) | not frozen in the first statements pull request (size); proved multiplied by `ln T`, with the source term on the right: eventually `(1 - p_T)(1 - α) ln T - ln 2 ≤ E_{ν'}[N'^{(T)}_a] κ' + E[N_a(T)] (𝒦_a + ε)` in real numbers, which gives (eq:one-horizon-2) after division by `(𝒦_a + ε) ln T`; `p_T → 0` is `tendsto_integral_onlineCount_div` |
| lem:positive-part | lemma | (a) Mathlib `max_sub_max_le_max`, `abs_max_sub_max_le_abs`; (b) `Incognita.P008.abs_integral_posPart_sub_le` (proved; frozen statement in the next statements pull request of P008) | not frozen in the first statements pull request (size); `Incognita/P008/Corollaries.lean` |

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
4. **Headline results frozen.**
   All results of Section 4 (`sec:main`) marked as main contributions: `thm:main` split by item
   into `lower_bound_lt` (i), `lower_bound_gt` (ii), `lower_bound_eq` (iii) (each including the
   constant bounds `0 < 𝒦_a` and `0 < 𝒦'_a < ∞` or `𝒦'_a = 0`, which exhaust the theorem's claims;
   in (iii) the constant claims are unconditional and only the bound assumes
   `limsup x_a(T) < ∞`, as in the paper);
   `prop:fixed` (`change_of_measure`); `cor:concentration` (`lower_bound_concentrated`);
   `cor:source` split into `source_lower_bound_le` (i) and `source_lower_bound_gt` (ii); and
   `lem:classes` (`drift_classes`). The appendix lemmas `lem:kl`, `lem:window`, `lem:alternative`,
   `lem:rate`, `lem:constants`, `lem:one-horizon` and `lem:positive-part` are not frozen here, to
   keep this pull request within the size limit; they will be frozen in the next statements pull
   request of P008.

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

## Open problems

None.
