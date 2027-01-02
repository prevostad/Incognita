/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ExactUpper

/-! # P018: Jensen's inequality for the closed value

The step of the proof of [INC-P018, cor:budget] on the value: it is continuous, convex and
nonincreasing in the sizes, so random sizes are not better than their means.

## Main statements

* `continuous_closedValue`, `convexOn_toReal_closedValue`: `lem:value`(c) and (d) in `ℝ`.
* `closedValue_le_lintegral`: Jensen's inequality for the closed value at the ratios `N / l`.
* `closedValue_lintegral_le`: the same at the means of the ratios, which may be infinite. -/

@[expose] public section

open MeasureTheory Filter Incognita.TransferBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P018

section Value

variable {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
  [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {M : StructuredModel Θ α ι} {θ : Θ}

/-- [INC-P018, Lemma `lem:value`(d)] The closed value is continuous on `[0, ∞]^𝒥`. -/
lemma continuous_closedValue (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hθ : θ ∈ M.uniqueOptimal) : Continuous (M.closedValue θ) :=
  value_continuous hK hM hθ subset_rfl
    (isClosed_closure.inter (isClosed_singleton.preimage
      ((hM.continuous_targetKL (Bandits.bestArm (M.target θ))).comp
        (continuous_const.prodMk continuous_id))))

/-- [INC-P018, Lemma `lem:value`(c)] The closed value, in `ℝ`, is convex on `[0, ∞)^𝒥`. -/
lemma convexOn_toReal_closedValue (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hθ : θ ∈ M.uniqueOptimal) : ConvexOn ℝ (Set.Ici (0 : ι → ℝ))
      fun c ↦ (M.closedValue θ fun j ↦ ENNReal.ofReal (c j)).toReal := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hfin := fun c ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (closedValue_le_valueBound hK hM hθ c)
  lift x to ι → ℝ≥0 using hx
  lift y to ι → ℝ≥0 using hy
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have h := (value_convex hK hM hθ subset_rfl).1.2 (Set.mem_univ x) (Set.mem_univ y)
    (zero_le (a := a)) (zero_le (a := b)) (by exact_mod_cast hab)
  have hxy : (fun j ↦ ENNReal.ofReal (((a : ℝ) • (fun i ↦ (x i : ℝ)) +
      (b : ℝ) • fun i ↦ (y i : ℝ)) j)) = fun j ↦ (((a • x + b • y) j : ℝ≥0) : ℝ≥0∞) := by
    funext j
    rw [← ENNReal.ofReal_coe_nnreal]
    simp
  have hfa := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := a)) (hfin fun j ↦ x j)
  have hfb := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := b)) (hfin fun j ↦ y j)
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfa, hfb⟩) h
  dsimp only
  rw [hxy]
  refine h'.trans (le_of_eq ?_)
  rw [ENNReal.toReal_add hfa hfb, ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp

/-- [INC-P018, proof of Corollary `cor:budget`] **Jensen's inequality** for the closed value, at the
ratios `N / l` of integer variables with `E[N_j] ≤ b_j l`. -/
lemma closedValue_le_lintegral (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hθ : θ ∈ M.uniqueOptimal) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : Ω → ι → ℕ} (hN : Measurable N) {l : ℝ} (hl : 0 < l) {b : ι → ℝ≥0}
    (h : ∀ j, ∫⁻ ω, (N ω j : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (b j * l)) :
    (M.closedValue θ fun j ↦ (b j : ℝ≥0∞)) ≤
      ∫⁻ ω, M.closedValue θ (fun j ↦ ENNReal.ofReal (N ω j / l)) ∂μ := by
  have hfin := fun c ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (closedValue_le_valueBound hK hM hθ c)
  have hNj : ∀ j, Measurable fun ω ↦ N ω j := fun j ↦ (measurable_pi_apply j).comp hN
  have hXm : ∀ j, Measurable fun ω ↦ (N ω j : ℝ) / l := fun j ↦
    (measurable_from_top.comp (hNj j)).div_const l
  have hNe : ∀ j, Measurable fun ω ↦ (N ω j : ℝ≥0∞) := fun j ↦ measurable_from_top.comp (hNj j)
  have hXi : ∀ j, Integrable (fun ω ↦ (N ω j : ℝ) / l) μ := fun j ↦ by
    simpa using (integrable_toReal_of_lintegral_ne_top (hNe j).aemeasurable
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h j))).div_const l
  have hcont : Continuous fun c : ι → ℝ ↦
      (M.closedValue θ fun j ↦ ENNReal.ofReal (c j)).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous ((continuous_closedValue hK hM hθ).comp
      (continuous_pi fun j ↦ ENNReal.continuous_ofReal.comp (continuous_apply j))) fun c ↦ hfin _
  have hX : Measurable fun ω ↦ fun j ↦ (N ω j : ℝ) / l := .of_eval hXm
  have hgi : Integrable (fun ω ↦
      (M.closedValue θ fun j ↦ ENNReal.ofReal ((N ω j : ℝ) / l)).toReal) μ :=
    Integrable.of_bound (hcont.measurable.comp hX).aestronglyMeasurable
      (ENNReal.ofReal (M.valueBound θ)).toReal (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (closedValue_le_valueBound hK hM hθ _))
  have hJ := (convexOn_toReal_closedValue hK hM hθ).map_integral_le hcont.continuousOn
    isClosed_Ici (.of_forall fun ω j ↦ div_nonneg (Nat.cast_nonneg _) hl.le)
    (Integrable.of_eval hXi) hgi
  have hmean : (fun j ↦ ENNReal.ofReal ((∫ ω, (fun j ↦ (N ω j : ℝ) / l) ∂μ) j)) ≤
      fun j ↦ (b j : ℝ≥0∞) := fun j ↦ by
    dsimp only
    rw [eval_integral hXi, integral_div, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hl).2 ?_)
    have h1 : ∫ ω, (N ω j : ℝ) ∂μ = (∫⁻ ω, (N ω j : ℝ≥0∞) ∂μ).toReal := by
      rw [← integral_toReal (hNe j).aemeasurable (.of_forall fun ω ↦ by simp)]
      simp
    rw [h1]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h j)
  refine ((value_attained hK hM hθ subset_rfl).1 hmean).trans ?_
  refine (ENNReal.ofReal_toReal (hfin _)).symm.trans_le ((ENNReal.ofReal_le_ofReal hJ).trans ?_)
  rw [ofReal_integral_eq_lintegral_ofReal hgi (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  exact lintegral_mono fun ω ↦ ENNReal.ofReal_toReal_le

/-- **Jensen's inequality** for the closed value, at the means of the ratios `N / l` of integer
variables. The means may be infinite: the variables are truncated at `n`, and `n → ∞`. -/
lemma closedValue_lintegral_le (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hθ : θ ∈ M.uniqueOptimal) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : Ω → ι → ℕ} (hN : Measurable N) {l : ℝ} (hl : 0 < l) :
    (M.closedValue θ fun j ↦ ∫⁻ ω, ENNReal.ofReal (N ω j / l) ∂μ) ≤
      ∫⁻ ω, M.closedValue θ (fun j ↦ ENNReal.ofReal (N ω j / l)) ∂μ := by
  have hcont := continuous_closedValue hK hM hθ
  have hNm : ∀ n : ℕ, Measurable fun ω j ↦ min (N ω j) n := fun n ↦
    .of_eval fun j ↦ ((measurable_pi_apply j).comp hN).min measurable_const
  have hXm : ∀ (n : ℕ) (j : ι), Measurable fun ω ↦ ENNReal.ofReal ((min (N ω j) n : ℕ) / l) :=
    fun n j ↦ (measurable_from_top (f := fun m : ℕ ↦ ENNReal.ofReal (m / l))).comp
      ((measurable_pi_apply j).comp (hNm n))
  -- each variable is equal to its truncations at the large levels
  have hev : ∀ ω j, ∀ᶠ n : ℕ in atTop, min (N ω j) n = N ω j := fun ω j ↦
    (eventually_ge_atTop (N ω j)).mono fun n hn ↦ min_eq_left hn
  have hmean : Tendsto (fun n : ℕ ↦ M.closedValue θ fun j ↦
      ∫⁻ ω, ENNReal.ofReal ((min (N ω j) n : ℕ) / l) ∂μ) atTop
      (𝓝 (M.closedValue θ fun j ↦ ∫⁻ ω, ENNReal.ofReal (N ω j / l) ∂μ)) :=
    (hcont.tendsto _).comp <| tendsto_pi_nhds.2 fun j ↦
      lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (hXm n j).aemeasurable)
        (.of_forall fun ω n m hnm ↦ by dsimp only; gcongr)
        (.of_forall fun ω ↦ tendsto_const_nhds.congr' <|
          (hev ω j).mono fun n hn ↦ by simp only [hn])
  have hvalue : Tendsto (fun n : ℕ ↦
      ∫⁻ ω, M.closedValue θ (fun j ↦ ENNReal.ofReal ((min (N ω j) n : ℕ) / l)) ∂μ) atTop
      (𝓝 (∫⁻ ω, M.closedValue θ (fun j ↦ ENNReal.ofReal (N ω j / l)) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ ENNReal.ofReal (M.valueBound θ))
      (fun n ↦ hcont.measurable.comp (.of_eval (hXm n)))
      (fun n ↦ .of_forall fun ω ↦ closedValue_le_valueBound hK hM hθ _) (by simp)
      (.of_forall fun ω ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_all.2 (hev ω)] with n hn
    simp only [hn]
  refine le_of_tendsto_of_tendsto' hmean hvalue fun n ↦ ?_
  -- the truncated variables have finite means
  have hfin : ∀ j, ∫⁻ ω, ENNReal.ofReal ((min (N ω j) n : ℕ) / l) ∂μ ≠ ∞ := fun j ↦ by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (n / l)) ENNReal.ofReal_ne_top ?_
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (n / l)) fun ω ↦ ?_).trans (by simp)
    dsimp only
    gcongr
    exact min_le_right _ _
  have h := closedValue_le_lintegral hK hM hθ (μ := μ) (hNm n) hl
    (b := fun j ↦ (∫⁻ ω, ENNReal.ofReal ((min (N ω j) n : ℕ) / l) ∂μ).toNNReal) fun j ↦ by
      rw [ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal,
        ENNReal.coe_toNNReal (hfin j), ← lintegral_mul_const _ (hXm n j)]
      refine lintegral_mono fun ω ↦ le_of_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hl.ne', ENNReal.ofReal_natCast]
  simpa only [ENNReal.coe_toNNReal (hfin _)] using h

end Value

end Incognita.P018
