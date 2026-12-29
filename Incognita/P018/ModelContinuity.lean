/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredModel
public import Incognita.TransferBandits.UnitRelations
public import LMLExplore.Bandits.Regret
public import LMLExplore.InformationTheory.KullbackLeibler.Pinsker
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic

/-! # P018, `lem:cont`: continuity of the model in its parameter

Under [INC-P018, ass:model] (finite and continuous divergences on a compact space of parameters),
Pinsker's inequality makes the laws continuous in total variation, hence the means continuous.

## Main statements

* `mean_tv_kl` [INC-P018, lem:cont]: `|μ_k(θ) - μ_k(ϑ)| ≤ TV(ν_{θ,k}, ν_{ϑ,k}) ≤ √(κ_k(θ, ϑ) / 2)`.
* `model_continuous` [INC-P018, lem:cont]: the other claims.
* `eventually_forall_mean_lt`, `eventually_bestArm_eq`: the best arm of `θ ∈ Θ_1` stays the only
  optimal arm near `θ`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits Filter Incognita.TransferBandits

open LMLExplore.Bandits (bestArm_eq_of_forall_lt)

open scoped ENNReal Topology

namespace Incognita.P018

/-- [INC-P018, Lemma `lem:cont`, the two inequalities] For all `θ, ϑ ∈ Θ` and every arm `k`,
`|μ_k(θ) - μ_k(ϑ)| ≤ TV(ν_{θ,k}, ν_{ϑ,k}) ≤ √(κ_k(θ, ϑ) / 2)`. Only the finiteness of the
divergences is used. -/
@[nolint unusedArguments]
theorem mean_tv_kl {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (_hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) (θ ϑ : Θ) (k : α) :
    |(M.target θ k)[id] - (M.target ϑ k)[id]| ≤ tvDist (M.target θ k) (M.target ϑ k) / 2 ∧
      tvDist (M.target θ k) (M.target ϑ k) / 2 ≤ √((M.targetKL k θ ϑ).toReal / 2) := by
  refine ⟨?_, LMLExplore.tvDist_div_two_le_sqrt_toReal_klDiv_div_two (hM.targetKL_ne_top k θ ϑ)⟩
  have h := abs_integral_sub_integral_le_mul_tvDist_of_mem_Icc
    (μ := M.target θ k) (ν := M.target ϑ k) (by simp) (f := id) (a := 0) (b := 1)
    aestronglyMeasurable_id aestronglyMeasurable_id ((M.target_mem θ).2 k) ((M.target_mem ϑ).2 k)
  linarith

section Lemmas

variable {Θ α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]

/-- If the divergences `KL(κ(ϑ), κ(θ))` are finite and continuous in `ϑ`, the laws `κ(ϑ)` tend to
`κ(θ)` in total variation as `ϑ → θ` (Pinsker's inequality). -/
lemma tendsto_tvDist_of_continuous_klDiv [TopologicalSpace Θ] {κ : Θ → Measure ℝ}
    [∀ θ, IsProbabilityMeasure (κ θ)] {θ : Θ} (hfin : ∀ ϑ, klDiv (κ ϑ) (κ θ) ≠ ∞)
    (hcont : Continuous fun ϑ ↦ klDiv (κ ϑ) (κ θ)) :
    Tendsto (fun ϑ ↦ tvDist (κ ϑ) (κ θ)) (𝓝 θ) (𝓝 0) := by
  have h1 : Tendsto (fun ϑ ↦ 2 * √((klDiv (κ ϑ) (κ θ)).toReal / 2)) (𝓝 θ) (𝓝 0) := by
    have h := (((ENNReal.continuousOn_toReal.comp_continuous hcont hfin).div_const 2).sqrt.const_mul
      2).tendsto θ
    simpa using h
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun ϑ ↦ ?_) h1
  linarith [LMLExplore.tvDist_div_two_le_sqrt_toReal_klDiv_div_two (hfin ϑ)]

/-- `ϑ ∈ 𝓑_k` when some arm has a larger mean than `k` under `ϑ`. -/
lemma mem_suboptimalAt_iff_exists [Finite α] {M : StructuredModel Θ α ι} {k : α} {ϑ : Θ} :
    ϑ ∈ M.suboptimalAt k ↔ ∃ a, (M.target ϑ k)[id] < (M.target ϑ a)[id] :=
  M.mem_suboptimalAt_iff.trans (lt_bestMean_iff _ _)

variable [TopologicalSpace Θ] {M : StructuredModel Θ α ι}

/-- The means of the arms are continuous in the parameter. -/
lemma continuous_mean (hM : M.HasContinuousDivergences) (k : α) :
    Continuous fun θ ↦ (M.target θ k)[id] := by
  refine continuous_iff_continuousAt.2 fun θ ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  have h := (tendsto_tvDist_of_continuous_klDiv (κ := fun ϑ ↦ M.target ϑ k)
    (fun ϑ ↦ hM.targetKL_ne_top k ϑ θ)
    ((hM.continuous_targetKL k).comp (Continuous.prodMk_left θ))).div_const 2
  rw [zero_div] at h
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun ϑ ↦ ?_) h
  have h' := abs_integral_sub_integral_le_mul_tvDist_of_mem_Icc
    (μ := M.target ϑ k) (ν := M.target θ k) (by simp) (f := id) (a := 0) (b := 1)
    aestronglyMeasurable_id aestronglyMeasurable_id ((M.target_mem ϑ).2 k) ((M.target_mem θ).2 k)
  rw [Real.dist_eq]
  linarith

/-- The best mean is continuous in the parameter. -/
lemma continuous_bestMean [Finite α] [Nonempty α] (hM : M.HasContinuousDivergences) :
    Continuous fun θ ↦ bestMean (M.target θ) := by
  have := Fintype.ofFinite α
  simp only [bestMean, ← Finset.sup'_univ_eq_ciSup]
  exact Continuous.finset_sup'_apply _ fun k _ ↦ continuous_mean hM k

/-- The gaps of the arms are continuous in the parameter. -/
lemma continuous_gap [Finite α] [Nonempty α] (hM : M.HasContinuousDivergences) (k : α) :
    Continuous fun θ ↦ gap (M.target θ) k :=
  (continuous_bestMean hM).sub (continuous_mean hM k)

variable [Fintype α] [Nonempty α] {θ : Θ}

/-- Near a parameter of `Θ_1`, its best arm stays the only optimal arm. -/
lemma eventually_forall_mean_lt (hM : M.HasContinuousDivergences) (hθ : θ ∈ M.uniqueOptimal) :
    ∀ᶠ ϑ in 𝓝 θ, ∀ k ≠ bestArm (M.target θ),
      (M.target ϑ k)[id] < (M.target ϑ (bestArm (M.target θ)))[id] := by
  refine eventually_all.2 fun k ↦ ?_
  by_cases hk : k = bestArm (M.target θ)
  · simp [hk]
  have h := LMLExplore.Bandits.integral_lt_integral_bestArm_of_gap_pos (hθ k hk)
  filter_upwards [(continuous_mean hM k).continuousAt.eventually_lt
    (continuous_mean hM (bestArm (M.target θ))).continuousAt h] with ϑ hϑ _ using hϑ

/-- Near a parameter of `Θ_1` the best arm is constant. -/
lemma eventually_bestArm_eq (hM : M.HasContinuousDivergences) (hθ : θ ∈ M.uniqueOptimal) :
    ∀ᶠ ϑ in 𝓝 θ, bestArm (M.target ϑ) = bestArm (M.target θ) :=
  (eventually_forall_mean_lt hM hθ).mono fun _ ↦ bestArm_eq_of_forall_lt

/-- A continuous function to `[0, ∞]` that is finite on a compact space is bounded. -/
lemma iSup_ne_top_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X] {f : X → ℝ≥0∞}
    (hf : Continuous f) (hfin : ∀ x, f x ≠ ∞) : (⨆ x, f x) ≠ ∞ := by
  rcases isEmpty_or_nonempty X with h | h
  · simp
  · obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
    exact ne_top_of_le_ne_top (hfin x) (iSup_le fun y ↦ hx (Set.mem_univ y))

end Lemmas

/-- [INC-P018, Lemma `lem:cont`, the continuity claims and the bound] The maps `θ ↦ ν_{θ,k}` and
`θ ↦ ν'_{θ,j}` are continuous in total variation, the means `μ_k` and `μ⋆` are continuous, the sets
`𝓑_k` and `Θ_1` are open, and `κ̄ = 1 + max_{k,j} max_{Θ×Θ} (κ_k ∨ κ'_j)` is finite. -/
@[nolint unusedArguments]
theorem model_continuous {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (_hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) :
    (∀ k θ, Tendsto (fun ϑ ↦ tvDist (M.target ϑ k) (M.target θ k)) (𝓝 θ) (𝓝 0)) ∧
      (∀ j θ, Tendsto (fun ϑ ↦ tvDist (M.source ϑ j) (M.source θ j)) (𝓝 θ) (𝓝 0)) ∧
      (∀ k, Continuous fun θ ↦ (M.target θ k)[id]) ∧
      (Continuous fun θ ↦ bestMean (M.target θ)) ∧
      (∀ k, IsOpen (M.suboptimalAt k)) ∧ IsOpen M.uniqueOptimal ∧ M.divergenceBound ≠ ∞ := by
  refine ⟨fun k θ ↦ ?_, fun j θ ↦ ?_, continuous_mean hM, continuous_bestMean hM,
    fun k ↦ isOpen_lt continuous_const (continuous_gap hM k), ?_, ?_⟩
  · exact tendsto_tvDist_of_continuous_klDiv (κ := fun ϑ ↦ M.target ϑ k)
      (fun ϑ ↦ hM.targetKL_ne_top k ϑ θ)
      ((hM.continuous_targetKL k).comp (Continuous.prodMk_left θ))
  · exact tendsto_tvDist_of_continuous_klDiv (κ := fun ϑ ↦ M.source ϑ j)
      (fun ϑ ↦ hM.sourceKL_ne_top j ϑ θ)
      ((hM.continuous_sourceKL j).comp (Continuous.prodMk_left θ))
  · refine isOpen_iff_mem_nhds.2 fun θ hθ ↦ ?_
    filter_upwards [eventually_forall_mean_lt hM hθ] with ϑ hϑ k hk
    rw [bestArm_eq_of_forall_lt hϑ] at hk
    exact LMLExplore.Bandits.gap_pos_of_forall_lt hϑ hk
  · have h1 : ∀ k, (⨆ (θ : Θ) (ϑ : Θ), M.targetKL k θ ϑ) ≠ ∞ := fun k ↦ by
      rw [iSup_prod' (f := fun θ ϑ ↦ M.targetKL k θ ϑ)]
      exact iSup_ne_top_of_continuous (hM.continuous_targetKL k) fun p ↦ hM.targetKL_ne_top k _ _
    have h2 : ∀ j, (⨆ (θ : Θ) (ϑ : Θ), M.sourceKL j θ ϑ) ≠ ∞ := fun j ↦ by
      rw [iSup_prod' (f := fun θ ϑ ↦ M.sourceKL j θ ϑ)]
      exact iSup_ne_top_of_continuous (hM.continuous_sourceKL j) fun p ↦ hM.sourceKL_ne_top j _ _
    refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ?_⟩
    rw [← lt_top_iff_ne_top, sup_lt_iff]
    exact ⟨(iSup_ne_top h1).lt_top, (iSup_ne_top h2).lt_top⟩

end Incognita.P018
