/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.SourceBudget
public import Incognita.P018.ValueAlmost
import Incognita.P018.ValueContinuity

/-! # Consequences of the results of P018

The claim in expectation of [INC-P018] (`papers/P018-structured-prior-data`) after `thm:main`, and
implications between its theorems.

## Main statements

* `Relations.zero_le_liminf_integral_regret_sub_value`: the lower bound in expectation at a regular
  parameter, for every consistent learner and every size rule.
* `Relations.tendsto_integral_regret_sub_value`: `Plan-Test-Commit` attains it.
* `Relations.exists_tolerance_forall_value`: a deprecated alias of `Incognita.P018.value_countable`.
* `Relations.value_pointwise_of_value_almost`: [INC-P018, Theorem `thm:almost`] implies [INC-P018,
  Theorem `thm:pointwise`].
* `Relations.value_countable_of_value_almost`: [INC-P018, Theorem `thm:almost`] implies
  `Incognita.P018.value_countable` (the countable-`Θ_1` claim after `thm:almost`).
* `Relations.source_budget_of_expected_regret`: `Incognita.P018.expected_regret` (the paragraph
  "In expectation" after `thm:main`) implies [INC-P018, Corollary `cor:budget`].
-/

@[expose] public section

open MeasureTheory Filter Incognita.P018

open scoped ENNReal Topology

namespace Incognita.TransferBandits.Relations

section Means

variable {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)] {W : ∀ T, Measure (Ω T)}
  [∀ T, IsProbabilityMeasure (W T)] {Y V : ∀ T, Ω T → ℝ}

/-- If `Y_T ≥ V_T - ε` with probability tending to `1` for every `ε > 0`, where `0 ≤ Y_T` and
`0 ≤ V_T ≤ H`, then `liminf_T (E[Y_T] - E[V_T]) ≥ 0`. -/
lemma zero_le_liminf_integral_sub {H : ℝ} (hY : ∀ T, Integrable (Y T) (W T))
    (hV : ∀ T, Integrable (V T) (W T)) (hY0 : ∀ T x, 0 ≤ Y T x) (hVH : ∀ T x, V T x ≤ H)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun T ↦ W T {x | Y T x - V T x < -ε}) atTop (𝓝 0)) :
    0 ≤ liminf (fun T ↦ ((∫ x, Y T x ∂(W T) - ∫ x, V T x ∂(W T) : ℝ) : EReal)) atTop := by
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨b, hab, hb⟩ := EReal.lt_iff_exists_real_btwn.1 ha
  have hb0 : b < 0 := by exact_mod_cast hb
  refine lt_of_lt_of_le hab (le_liminf_of_le (by isBoundedDefault) ?_)
  have hε : 0 < -b / 2 := by linarith
  have hlim : Tendsto (fun T ↦ |H| * (W T).real {x | Y T x - V T x < -(-b / 2)}) atTop (𝓝 0) := by
    simpa [Measure.real] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h _ hε)).const_mul |H|
  filter_upwards [hlim.eventually_le_const hε] with T hT
  have hs : NullMeasurableSet {x | Y T x - V T x < -(-b / 2)} (W T) :=
    nullMeasurableSet_lt ((hY T).aemeasurable.sub (hV T).aemeasurable) aemeasurable_const
  set s := {x | Y T x - V T x < -(-b / 2)} with hsdef
  have hi : Integrable (s.indicator fun _ ↦ |H|) (W T) := (integrable_const |H|).indicator₀ hs
  have hle : ∫ x, (V T x - Y T x) ∂(W T) ≤ ∫ x, (-b / 2 + s.indicator (fun _ ↦ |H|) x) ∂(W T) := by
    refine integral_mono ((hV T).sub (hY T)) ((integrable_const _).add hi) fun x ↦ ?_
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx]
      linarith [hY0 T x, hVH T x, le_abs_self H]
    · simp only [Set.indicator_of_notMem hx]
      have := not_lt.1 (show ¬ Y T x - V T x < -(-b / 2) from hx)
      linarith
  rw [integral_sub (hV T) (hY T), integral_add (integrable_const _) hi, integral_const,
    integral_indicator₀ hs, setIntegral_const] at hle
  simp only [probReal_univ, smul_eq_mul, one_mul] at hle
  exact_mod_cast (by linarith : b ≤ ∫ x, Y T x ∂(W T) - ∫ x, V T x ∂(W T))

omit [∀ T, IsProbabilityMeasure (W T)] in
/-- If `E|Y_T - V_T| → 0`, then `E[Y_T] - E[V_T] → 0`. -/
lemma tendsto_integral_sub (hY : ∀ T, Integrable (Y T) (W T)) (hV : ∀ T, Integrable (V T) (W T))
    (h : Tendsto (fun T ↦ ∫⁻ x, ENNReal.ofReal |Y T x - V T x| ∂(W T)) atTop (𝓝 0)) :
    Tendsto (fun T ↦ ∫ x, Y T x ∂(W T) - ∫ x, V T x ∂(W T)) atTop (𝓝 0) := by
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine squeeze_zero_norm (fun T ↦ ?_) h'
  rw [← integral_sub (hY T) (hV T)]
  refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
  simp only [Real.norm_eq_abs, Function.comp]

end Means

variable {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α] [Nonempty α]
  [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {M : StructuredModel Θ α ι}

omit [MetricSpace Θ] [CompactSpace Θ] [Nonempty α] [Fintype ι] [MeasurableSingletonClass ι] in
/-- The regret over `log T` is integrable. -/
lemma integrable_onlineRegret_div {𝒵 : Type*} [MeasurableSpace 𝒵] (θ : Θ) {T : ℕ}
    (Q : Measure (𝒵 × (Fin T → α × ℝ))) [IsProbabilityMeasure Q] (l : ℝ) :
    Integrable (fun x ↦ onlineRegret (M.target θ) x.2 / l) Q := by
  refine (Integrable.of_bound (C := T) ((measurable_onlineRegret (M.target θ) T).comp
    measurable_snd).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)).div_const _
  rw [Function.comp_apply, Real.norm_of_nonneg (onlineRegret_nonneg _ _)]
  exact onlineRegret_le_natCast θ _

/-- At a regular parameter, the value at the realised sizes is integrable. -/
lemma integrable_value_sizeRatio (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    {θ : Θ} (hθ : M.IsRegular θ) {T : ℕ} (Q : Measure (Source ι × (Fin T → α × ℝ)))
    [IsProbabilityMeasure Q] :
    Integrable (fun x ↦ (M.value θ (sizeRatio T x.1)).toReal) Q := by
  have hm : Measurable fun x : Source ι × (Fin T → α × ℝ) ↦
      (M.value θ (sizeRatio T x.1)).toReal := by
    simp only [hθ.2]
    exact ((continuous_closedValue hK hM hθ.1).measurable.comp
      ((measurable_sizeRatio T).comp measurable_fst)).ennreal_toReal
  refine .of_bound (C := (ENNReal.ofReal (M.valueBound θ)).toReal) hm.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (value_le_valueBound hK hM hθ.1 _)

/-- [INC-P018, paragraph "In expectation" after `thm:main`] At a regular `θ`, for every size rule,
every consistent learner satisfies `liminf_T (E_θ[R_T] / log T - E_θ[V_θ(c_T)]) ≥ 0`. -/
lemma zero_le_liminf_integral_regret_sub_value (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) {θ : Θ} (hθ : M.IsRegular θ)
    {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ)
    {π : ℕ → PriorDataAlgorithm (Source ι) α} (hπ : M.IsConsistentLearner (M.sourcePrior ρ) π) :
    0 ≤ liminf (fun T : ℕ ↦
      (((∫ x, onlineRegret (M.target θ) x.2
            ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T)) / Real.log T -
          ∫ x, (M.value θ (sizeRatio T x.1)).toReal
            ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T) : ℝ) : EReal)) atTop := by
  simp_rw [← integral_div]
  exact zero_le_liminf_integral_sub
    (W := fun T : ℕ ↦ priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T)
    (Y := fun T x ↦ onlineRegret (M.target θ) x.2 / Real.log T)
    (V := fun T x ↦ (M.value θ (sizeRatio T x.1)).toReal)
    (fun T ↦ integrable_onlineRegret_div θ _ _) (fun T ↦ integrable_value_sizeRatio hK hM hθ _)
    (fun T x ↦ div_nonneg (onlineRegret_nonneg _ _) (Real.log_natCast_nonneg T))
    (fun T x ↦ ENNReal.toReal_mono ENNReal.ofReal_ne_top (value_le_valueBound hK hM hθ.1 _))
    fun ε hε ↦ tendsto_priorGame_value_sub_le hK hM hθ hρ hπ hε

/-- [INC-P018, paragraph "In expectation" after `thm:main`] `Plan-Test-Commit` attains equality: at
a regular `θ` and for every size rule, `E_θ[R_T] / log T - E_θ[V_θ(c_T)] → 0`. -/
lemma tendsto_integral_regret_sub_value [Nonempty Θ] (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) {S : Schedule α} (hS : M.IsSlowSchedule S)
    (e : Fin (Fintype.card α) ≃ α) {θ : Θ} (hθ : M.IsRegular θ)
    {ρ : ℕ → SourceSpace ι → ι → ℕ} (hρ : IsSourceStrategy ρ) :
    Tendsto (fun T : ℕ ↦
      (∫ x, onlineRegret (M.target θ) x.2 ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ)
          (M.sourcePlanTestCommit e S 0 T) T)) / Real.log T -
        ∫ x, (M.value θ (sizeRatio T x.1)).toReal ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ)
          (M.sourcePlanTestCommit e S 0 T) T)) atTop (𝓝 0) := by
  simp_rw [← integral_div]
  exact tendsto_integral_sub
    (W := fun T : ℕ ↦ priorGame (M.sourcePrior ρ T θ) (M.target θ)
      (M.sourcePlanTestCommit e S 0 T) T)
    (Y := fun T x ↦ onlineRegret (M.target θ) x.2 / Real.log T)
    (V := fun T x ↦ (M.value θ (sizeRatio T x.1)).toReal)
    (fun T ↦ integrable_onlineRegret_div θ _ _) (fun T ↦ integrable_value_sizeRatio hK hM hθ _)
    ((exact_upper hK hM hS e hρ).2.2 θ hθ)

@[deprecated (since := "2027-01-02")]
alias exists_tolerance_forall_value := value_countable

omit [MeasurableSingletonClass α] [MeasurableSingletonClass ι] in
/-- **Implication** [INC-P018, `thm:almost` ⇒ `thm:pointwise`]: the theorem for a finite measure on
`Θ_1`, taken as a hypothesis in the form of its frozen statement for the model and the schedule at
hand, gives at the Dirac mass at `θ` tolerances for which `Plan-Test-Commit` is consistent and
attains the value at `θ`. These tolerances serve every size rule and every order of the arms,
whereas `thm:pointwise` allows them to depend on both. -/
lemma value_pointwise_of_value_almost [Nonempty Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {S : Schedule α}
    (h : ∀ (μ : Measure M.uniqueOptimal) [IsFiniteMeasure μ],
      ∃ g : ℕ → ℝ, (∀ T, g T ∈ Set.Icc (0 : ℝ) 1) ∧ Tendsto g atTop (𝓝 0) ∧
        ∀ e : Fin (Fintype.card α) ≃ α,
          (∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
            M.IsConsistentLearner (M.sourcePrior ρ) (M.sourcePlanTestCommit e S g)) ∧
          ∀ᵐ θ : M.uniqueOptimal ∂μ, ∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
            Tendsto (fun T : ℕ ↦
              ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T -
                  (M.value θ (sizeRatio T x.1)).toReal)
                ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S g T) T))
              atTop (𝓝 0))
    {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) :
    ∃ g : ℕ → ℝ, (∀ T, g T ∈ Set.Icc (0 : ℝ) 1) ∧ Tendsto g atTop (𝓝 0) ∧
      ∀ (e : Fin (Fintype.card α) ≃ α) (ρ : ℕ → SourceSpace ι → ι → ℕ), IsSourceStrategy ρ →
        M.IsConsistentLearner (M.sourcePrior ρ) (M.sourcePlanTestCommit e S g) ∧
        Tendsto (fun T : ℕ ↦
          ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T -
              (M.value θ (sizeRatio T x.1)).toReal)
            ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S g T) T))
          atTop (𝓝 0) := by
  obtain ⟨g, hg, hg0, h⟩ := h (Measure.dirac ⟨θ, hθ⟩)
  refine ⟨g, hg, hg0, fun e ρ hρ ↦ ⟨(h e).1 ρ hρ, ?_⟩⟩
  have h1 := (h e).2
  rw [ae_dirac_eq, eventually_pure] at h1
  exact h1 ρ hρ

omit [MeasurableSingletonClass α] [MeasurableSingletonClass ι] in
/-- **Implication** [INC-P018, `thm:almost` ⇒ `value_countable`]: the theorem for a finite Borel
measure on `Θ_1`, taken as a hypothesis in the form of its frozen statement for the model and
schedule at hand, implies the countable-`Θ_1` claim after `thm:almost` with the same tolerances
and hypotheses (endowing `Θ` with its Borel σ-algebra and giving every point of `Θ_1` positive
mass). -/
lemma value_countable_of_value_almost [Nonempty Θ] {S : Schedule α}
    (hc : M.uniqueOptimal.Countable)
    (h : ∀ [MeasurableSpace Θ] [BorelSpace Θ] (μ : Measure M.uniqueOptimal) [IsFiniteMeasure μ],
      ∃ g : ℕ → ℝ, (∀ T, g T ∈ Set.Icc (0 : ℝ) 1) ∧ Tendsto g atTop (𝓝 0) ∧
        ∀ e : Fin (Fintype.card α) ≃ α,
          (∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
            M.IsConsistentLearner (M.sourcePrior ρ) (M.sourcePlanTestCommit e S g)) ∧
          ∀ᵐ θ : M.uniqueOptimal ∂μ, ∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
            Tendsto (fun T : ℕ ↦
              ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T -
                  (M.value θ (sizeRatio T x.1)).toReal)
                ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S g T) T))
              atTop (𝓝 0)) :
    ∃ g : ℕ → ℝ, (∀ T, g T ∈ Set.Icc (0 : ℝ) 1) ∧ Tendsto g atTop (𝓝 0) ∧
      ∀ e : Fin (Fintype.card α) ≃ α, ∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
        M.IsConsistentLearner (M.sourcePrior ρ) (M.sourcePlanTestCommit e S g) ∧
        ∀ θ ∈ M.uniqueOptimal, Tendsto (fun T : ℕ ↦
          ∫⁻ x, ENNReal.ofReal (onlineRegret (M.target θ) x.2 / Real.log T -
              (M.value θ (sizeRatio T x.1)).toReal)
            ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S g T) T))
          atTop (𝓝 0) := by
  let _ : MeasurableSpace Θ := borel Θ
  have : BorelSpace Θ := ⟨rfl⟩
  have : Countable M.uniqueOptimal := hc.to_subtype
  obtain ⟨w, hw, hsum⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero M.uniqueOptimal
  set μ : Measure M.uniqueOptimal := Measure.sum fun θ ↦ w θ • Measure.dirac θ with hμ
  have : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.sum_apply _ .univ]
    simpa using hsum.trans ENNReal.one_lt_top⟩
  obtain ⟨g, hg, hg0, h⟩ := h μ
  refine ⟨g, hg, hg0, fun e ρ hρ ↦ ⟨(h e).1 ρ hρ, fun θ hθ ↦ ?_⟩⟩
  have hae := (h e).2
  rw [hμ, Measure.ae_sum_iff] at hae
  have h1 := (Measure.ae_ennreal_smul_measure_iff (hw ⟨θ, hθ⟩).ne').1 (hae ⟨θ, hθ⟩)
  rw [ae_dirac_eq, eventually_pure] at h1
  exact h1 ρ hρ

/-- **Implication** [INC-P018, `expected_regret` ⇒ `cor:budget`]: the exact regret in expectation
and Jensen's inequality (the paragraph "In expectation" after `thm:main`), taken as a hypothesis in
the form of its frozen statement for every source strategy `ρ`, imply Corollary `cor:budget`
(`source_budget`) with the same hypotheses and constant `V_θ(b)`. -/
lemma source_budget_of_expected_regret [Nonempty Θ] (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) {θ : Θ} (hθ : M.IsRegular θ) (b : ι → NNReal)
    (h : ∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
      (∀ π : ℕ → PriorDataAlgorithm (Source ι) α, M.IsConsistentLearner (M.sourcePrior ρ) π →
        0 ≤ liminf (fun T : ℕ ↦
          (((∫ x, onlineRegret (M.target θ) x.2
                ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T)) / Real.log T -
              ∫ x, (M.value θ (sizeRatio T x.1)).toReal
                ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T) : ℝ) : EReal)) atTop) ∧
      (∀ S : Schedule α, M.IsSlowSchedule S → ∀ e : Fin (Fintype.card α) ≃ α,
        Tendsto (fun T : ℕ ↦
          (∫ x, onlineRegret (M.target θ) x.2 ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ)
              (M.sourcePlanTestCommit e S 0 T) T)) / Real.log T -
            ∫ x, (M.value θ (sizeRatio T x.1)).toReal ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ)
              (M.sourcePlanTestCommit e S 0 T) T)) atTop (𝓝 0)) ∧
      ∀ (π : ℕ → PriorDataAlgorithm (Source ι) α) (T : ℕ), 2 ≤ T →
        (M.value θ fun j ↦ ∫⁻ x, sizeRatio T x.1 j
            ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T)).toReal ≤
          ∫ x, (M.value θ (sizeRatio T x.1)).toReal
            ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T)) :
    (∀ ρ : ℕ → SourceSpace ι → ι → ℕ, IsSourceStrategy ρ →
      (∀ j, ∀ T : ℕ, 2 ≤ T → ∫⁻ ω, (ρ T ω j : ℝ≥0∞) ∂(sourceMeasure (M.source θ)) ≤
        ENNReal.ofReal (b j * Real.log T)) →
      ∀ π : ℕ → PriorDataAlgorithm (Source ι) α, M.IsConsistentLearner (M.sourcePrior ρ) π →
        (M.value θ fun j ↦ (b j : ℝ≥0∞)) ≤ liminf (fun T : ℕ ↦ ENNReal.ofReal
          ((∫ x, onlineRegret (M.target θ) x.2 ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ)
            (π T) T)) / Real.log T)) atTop) ∧
    ∀ S : Schedule α, M.IsSlowSchedule S → ∀ e : Fin (Fintype.card α) ≃ α,
      Tendsto (fun T : ℕ ↦ ENNReal.ofReal
        ((∫ x, onlineRegret (M.target θ) x.2 ∂(priorGame
          (M.sourcePrior (fun T ↦ constSize fun j ↦ ⌊b j * Real.log T⌋₊) T θ) (M.target θ)
            (M.sourcePlanTestCommit e S 0 T) T)) / Real.log T))
        atTop (𝓝 (M.value θ fun j ↦ (b j : ℝ≥0∞))) := by
  have hVfin : ∀ c, M.value θ c ≠ ⊤ := fun c ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (value_le_valueBound hK hM hθ.1 c)
  refine ⟨fun ρ hρ hb π hπ ↦ ?_, fun S hS e ↦ ?_⟩
  · refine le_of_forall_lt fun a ha ↦ ?_
    obtain ⟨c, hac, hcv⟩ := exists_between ha
    have hc_top : c ≠ ⊤ := ne_top_of_lt hcv
    set v0 := (M.value θ fun j ↦ (b j : ℝ≥0∞)).toReal
    have hcv' : c.toReal < v0 := ENNReal.toReal_strict_mono (hVfin _) hcv
    have hε : 0 < v0 - c.toReal := sub_pos.2 hcv'
    have hlim := (h ρ hρ).1 π hπ
    have hlt : ((-(v0 - c.toReal) : ℝ) : EReal) < liminf (fun T : ℕ ↦
        (((∫ x, onlineRegret (M.target θ) x.2
              ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T)) / Real.log T -
            ∫ x, (M.value θ (sizeRatio T x.1)).toReal
              ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T) : ℝ) : EReal)) atTop :=
      lt_of_lt_of_le (by exact_mod_cast (neg_lt_zero.2 hε)) hlim
    refine lt_of_lt_of_le hac (le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [eventually_lt_of_lt_liminf hlt, eventually_ge_atTop 2] with T hT1 hT2
    have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT2)
    have hmean_le : ∀ j, ∫⁻ x, sizeRatio T x.1 j
        ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T) ≤ (b j : ℝ≥0∞) := fun j ↦ by
      rw [lintegral_comp_sourceData M hρ π T θ (f := fun s ↦ sizeRatio T s j)
        ((measurable_pi_apply j).comp (measurable_sizeRatio T))]
      simp_rw [sizeRatio_sourceData, ENNReal.ofReal_div_of_pos hlog, ENNReal.ofReal_natCast,
        div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hlog).ne'),
        ← div_eq_mul_inv]
      calc (∫⁻ ω, (ρ T ω j : ℝ≥0∞) ∂(sourceMeasure (M.source θ))) / ENNReal.ofReal (Real.log T)
          ≤ ENNReal.ofReal (b j * Real.log T) / ENNReal.ofReal (Real.log T) :=
            ENNReal.div_le_div_right (hb j T hT2) _
        _ = (b j : ℝ≥0∞) := by
            rw [ENNReal.ofReal_mul (b j).coe_nonneg,
              ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 hlog).ne' ENNReal.ofReal_ne_top,
              ENNReal.ofReal_coe_nnreal]
    have hVle : v0 ≤ ∫ x, (M.value θ (sizeRatio T x.1)).toReal
        ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T) :=
      (ENNReal.toReal_mono (hVfin _) (M.programme_antitone _ _ hmean_le)).trans
        ((h ρ hρ).2.2 π T hT2)
    have hT1' : -(v0 - c.toReal) < (∫ x, onlineRegret (M.target θ) x.2
          ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T)) / Real.log T -
        ∫ x, (M.value θ (sizeRatio T x.1)).toReal
          ∂(priorGame (M.sourcePrior ρ T θ) (M.target θ) (π T) T) := by
      exact_mod_cast hT1
    rw [← ENNReal.ofReal_toReal hc_top]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · set ρb : ℕ → SourceSpace ι → ι → ℕ := fun T ↦ constSize fun j ↦ ⌊b j * Real.log T⌋₊
    have hρb : IsSourceStrategy ρb := fun _ ↦ isSizeRule_constSize _
    have hdiff := (h ρb hρb).2.1 S hS e
    have hcont := continuous_closedValue hK hM hθ.1
    have hVlim : Tendsto (fun T : ℕ ↦ ∫ x, (M.value θ (sizeRatio T x.1)).toReal
        ∂(priorGame (M.sourcePrior ρb T θ) (M.target θ) (M.sourcePlanTestCommit e S 0 T) T))
        atTop (𝓝 (M.value θ fun j ↦ (b j : ℝ≥0∞)).toReal) := by
      have hVeq : ∀ T : ℕ, ∫ x, (M.value θ (sizeRatio T x.1)).toReal
          ∂(priorGame (M.sourcePrior ρb T θ) (M.target θ) (M.sourcePlanTestCommit e S 0 T) T) =
          (M.closedValue θ fun j ↦ ENNReal.ofReal (⌊b j * Real.log T⌋₊ / Real.log T)).toReal := by
        intro T
        have hm : Measurable fun s : Source ι ↦ M.closedValue θ (sizeRatio T s) :=
          hcont.measurable.comp (measurable_sizeRatio T)
        have hint := integral_toReal
          (μ := priorGame (M.sourcePrior ρb T θ) (M.target θ) (M.sourcePlanTestCommit e S 0 T) T)
          (f := fun x ↦ M.closedValue θ (sizeRatio T x.1))
          (hm.comp measurable_fst).aemeasurable
          (.of_forall fun x ↦ (closedValue_le_valueBound hK hM hθ.1 _).trans_lt
            ENNReal.ofReal_lt_top)
        simp only [hθ.2]
        rw [hint, lintegral_comp_sourceData M hρb _ T θ hm]
        simp only [ρb, sizeRatio_sourceData, constSize, lintegral_const, measure_univ, mul_one]
      simp_rw [hVeq, hθ.2]
      refine (ENNReal.continuousAt_toReal (hθ.2 _ ▸ hVfin _)).tendsto.comp
        ((hcont.tendsto _).comp (tendsto_pi_nhds.2 fun j ↦ ?_))
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_nat_floor_mul_div_atTop
        (b j).coe_nonneg).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    have hRlim : Tendsto (fun T : ℕ ↦
        (∫ x, onlineRegret (M.target θ) x.2
          ∂(priorGame (M.sourcePrior ρb T θ) (M.target θ) (M.sourcePlanTestCommit e S 0 T) T)) /
          Real.log T) atTop (𝓝 (M.value θ fun j ↦ (b j : ℝ≥0∞)).toReal) := by
      simpa using hdiff.add hVlim
    simpa [Function.comp_def, ENNReal.ofReal_toReal (hVfin _)] using
      (ENNReal.continuous_ofReal.tendsto _).comp hRlim

end Incognita.TransferBandits.Relations
