/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.SourceBudget
public import Incognita.P018.ValueAlmost

/-! # Consequences of the results of P018

Two claims of [INC-P018] (`papers/P018-structured-prior-data`) outside its labelled results, and an
implication between two of its theorems.

## Main statements

* `Relations.zero_le_liminf_integral_regret_sub_value`: the lower bound in expectation at a regular
  parameter, for every consistent learner and every size rule.
* `Relations.tendsto_integral_regret_sub_value`: `Plan-Test-Commit` attains it.
* `Relations.exists_tolerance_forall_value`: if `Θ_1` is countable, one learner attains the value at
  every parameter.
* `Relations.value_pointwise_of_value_almost`: [INC-P018, Theorem `thm:almost`] implies [INC-P018,
  Theorem `thm:pointwise`].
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

/-- [INC-P018, remark after `thm:almost`] If `Θ_1` is countable, there are tolerances `g_T → 0` such
that `Plan-Test-Commit` with these tolerances is consistent for every size rule and attains the
value `V_θ` at **every** `θ ∈ Θ_1`: `E_θ[(R_T / log T - V_θ(c_T))_+] → 0` for every size rule. -/
lemma exists_tolerance_forall_value [Nonempty Θ] (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) (hc : M.uniqueOptimal.Countable) {S : Schedule α}
    (hS : M.IsSlowSchedule S) :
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
  -- a finite measure with a positive mass at each point
  obtain ⟨w, hw, hsum⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero M.uniqueOptimal
  set μ : Measure M.uniqueOptimal := Measure.sum fun θ ↦ w θ • Measure.dirac θ with hμ
  have : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.sum_apply _ .univ]
    simpa using hsum.trans ENNReal.one_lt_top⟩
  obtain ⟨g, hg, hg0, h⟩ := value_almost hK hM hS μ
  refine ⟨g, hg, hg0, fun e ρ hρ ↦ ⟨(h e).1 ρ hρ, fun θ hθ ↦ ?_⟩⟩
  have hae := (h e).2
  rw [hμ, Measure.ae_sum_iff] at hae
  have h1 := (Measure.ae_ennreal_smul_measure_iff (hw ⟨θ, hθ⟩).ne').1 (hae ⟨θ, hθ⟩)
  rw [ae_dirac_eq, eventually_pure] at h1
  exact h1 ρ hρ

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

end Incognita.TransferBandits.Relations
