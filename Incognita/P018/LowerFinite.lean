/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.LowerSource

/-! # P018, `lem:lower-finite`: the lower bound for finite classes

The proof follows the paper. With high probability no log-likelihood ratio of the prior data is
below `-log T` (`measure_priorLogRatio_le_le`), so that the realised value is at most a constant
times `log T` (`realisedValue_le_of_neg_log_le`). If the regret is too small, the pulls violate a
constraint of the realised value with a margin, and `lem:exchange`(a) applies to each of the
finitely many alternatives.

## Main statements

* `lower_finite` [INC-P018, lem:lower-finite]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits Filter Incognita.TransferBandits

open Incognita.BatchedBandits (minGap allocationCost)

open scoped ENNReal NNReal Topology

namespace Incognita.P018

/-- The log-likelihood ratio of `P` to `P'` is at most `a` with probability at most `e^a` under
`P`. -/
lemma measure_priorLogRatio_le_le {𝒵 : Type*} [MeasurableSpace 𝒵] (P P' : Measure 𝒵)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (a : ℝ) :
    P {z | priorLogRatio P P' z ≤ (a : EReal)} ≤ ENNReal.ofReal (Real.exp a) := by
  set N := (Measure.mutuallySingular_singularPart P P').nullSet with hN
  set A := {z | priorLogRatio P P' z ≤ (a : EReal)} with hA
  have hAm : MeasurableSet A :=
    measurableSet_le (P016.measurable_priorLogRatio P P') measurable_const
  have hAN : A ⊆ N := fun z hz ↦ by
    by_contra h
    simp [hA, priorLogRatio, ← hN, h] at hz
  have hle : ∀ z ∈ A, P.rnDeriv P' z ≤ ENNReal.ofReal (Real.exp a) := fun z hz ↦ by
    have h1 : ENNReal.log (P.rnDeriv P' z) ≤ (a : EReal) := by
      simpa only [hA, Set.mem_ofPred_eq, priorLogRatio, ← hN, hAN hz, ite_true] using hz
    have h2 := EReal.exp_monotone h1
    rwa [ENNReal.exp_log, EReal.exp_coe] at h2
  calc P A = P.singularPart P' A + P'.withDensity (P.rnDeriv P') A := by
        rw [← add_apply, Measure.singularPart_add_rnDeriv]
    _ = ∫⁻ z in A, P.rnDeriv P' z ∂P' := by
        rw [measure_mono_null hAN (Measure.MutuallySingular.measure_nullSet _), zero_add,
          withDensity_apply _ hAm]
    _ ≤ ∫⁻ _ in A, ENNReal.ofReal (Real.exp a) ∂P' := setLIntegral_mono measurable_const hle
    _ ≤ _ := by
        rw [setLIntegral_const]
        exact mul_le_of_le_one_right zero_le prob_le_one

section Deterministic

variable {Θ α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] [Fintype α] [Nonempty α]
  {M : StructuredModel Θ α ι} {θ : Θ} {T : ℕ} {lam : Θ → EReal}

omit [Fintype α] [Nonempty α] in
/-- The information of an allocation, in `EReal`, is a real sum: the divergences are finite. -/
lemma coe_sum_mul_targetKL [TopologicalSpace Θ] (hM : M.HasContinuousDivergences) (A : Finset α)
    (x : α → ℝ≥0) (ϑ : Θ) : ((∑ k ∈ A, x k * M.targetKL k θ ϑ : ℝ≥0∞) : EReal) =
      ((∑ k ∈ A, x k * (M.targetKL k θ ϑ).toReal : ℝ) : EReal) := by
  have hne (k : α) : (x k : ℝ≥0∞) * M.targetKL k θ ϑ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (hM.targetKL_ne_top k θ ϑ)
  rw [← EReal.coe_ennreal_toReal (ENNReal.sum_ne_top.2 fun k _ ↦ hne k),
    ENNReal.toReal_sum fun k _ ↦ hne k]
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal]

open Classical in
/-- An allocation that costs less than the realised value violates one of its constraints. -/
lemma exists_alternative_of_lt_realisedValue [TopologicalSpace Θ] (hM : M.HasContinuousDivergences)
    {x : α → ℝ≥0}
    (h : ENNReal.ofReal (allocationCost x (M.target θ)) < M.realisedValue θ T lam) :
    ∃ ϑ ∈ M.alternatives θ, lam ϑ +
      ((∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), (M.targetKL k θ ϑ).toReal * x k : ℝ) :
        EReal) < (Real.log T : EReal) := by
  by_contra! hcon
  refine h.not_ge (iInf₂_le x fun ϑ hϑ ↦ ?_)
  have h1 := hcon ϑ hϑ
  simp only [mul_comm (M.targetKL _ θ ϑ).toReal] at h1
  rw [coe_sum_mul_targetKL hM]
  generalize lam ϑ = l at h1 ⊢
  induction l with
  | bot => simp at h1
  | top => simp
  | coe l =>
    norm_cast at h1 ⊢
    linarith

/-- If no log-likelihood ratio is below `-s`, the realised value is at most
`(∑_k Δ_k) (log T + s) / (2 Δ_min²)`, that is, `H_θ (log T + s)`
[INC-P018, proof of Theorem `thm:finite`, Step 3]. -/
lemma realisedValue_le_of_neg_le [MetricSpace Θ] [CompactSpace Θ] [Finite ι]
    [MeasurableSingletonClass α] [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) (hθ : θ ∈ M.uniqueOptimal) {s : ℝ} (hs : 0 ≤ s)
    (hlam : ∀ ϑ, ((-s : ℝ) : EReal) ≤ lam ϑ) :
    M.realisedValue θ T lam ≤ ENNReal.ofReal
      ((∑ k, gap (M.target θ) k) * ((Real.log T + s) / (2 * minGap (M.target θ) ^ 2))) := by
  classical
  have h0 := minGap_pos hK hθ
  have hl : 0 ≤ Real.log T := Real.log_natCast_nonneg T
  have hy : 0 ≤ (Real.log T + s) / (2 * minGap (M.target θ) ^ 2) := by positivity
  by_contra! h
  obtain ⟨ϑ, hϑ, hlt⟩ := exists_alternative_of_lt_realisedValue hM
    (x := fun _ ↦ ((Real.log T + s) / (2 * minGap (M.target θ) ^ 2)).toNNReal)
    (lt_of_eq_of_lt (by
      simp only [allocationCost, Real.coe_toNNReal _ hy, ← Finset.mul_sum]
      rw [mul_comm]) h)
  rw [← Finset.sum_mul, Real.coe_toNNReal _ hy] at hlt
  have h2 := (add_le_add_left (hlam ϑ) _).trans_lt hlt
  norm_cast at h2
  have h3 := mul_le_mul_of_nonneg_right (two_mul_minGap_sq_le_sum hK hM hθ hϑ) hy
  rw [mul_div_cancel₀ _ (by positivity)] at h3
  linarith

/-- If no log-likelihood ratio is below `-log T`, the realised value is at most
`(∑_k Δ_k) log T / Δ_min²` [INC-P018, proof of Lemma `lem:lower-finite`, Step 1]. -/
lemma realisedValue_le_of_neg_log_le [MetricSpace Θ] [CompactSpace Θ] [Finite ι]
    [MeasurableSingletonClass α] [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) (hθ : θ ∈ M.uniqueOptimal)
    (hlam : ∀ ϑ, ((-Real.log T : ℝ) : EReal) ≤ lam ϑ) :
    M.realisedValue θ T lam ≤ ENNReal.ofReal
      ((∑ k, gap (M.target θ) k) * (Real.log T / minGap (M.target θ) ^ 2)) := by
  have h := realisedValue_le_of_neg_le (T := T) hK hM hθ (Real.log_natCast_nonneg T) hlam
  rwa [← two_mul, mul_div_mul_left _ _ two_ne_zero] at h

end Deterministic

/-- [INC-P018, Lemma `lem:lower-finite`] Let `Θ` be finite, `(Z_T)` arbitrary prior data, `θ ∈ Θ_1`
and `ε > 0`. For every consistent learner, `ℙ_θ(R_T < v_T(Z_T) - ε log T) → 0` as `T → ∞`. -/
theorem lower_finite {Θ α ι : Type*} [MetricSpace Θ] [Finite Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {θ : Θ}
    (hθ : θ ∈ M.uniqueOptimal)
    {𝒵 : ℕ → Type*} [∀ T, MeasurableSpace (𝒵 T)] {P : (T : ℕ) → Θ → Measure (𝒵 T)}
    [∀ T ϑ, IsProbabilityMeasure (P T ϑ)] {π : (T : ℕ) → PriorDataAlgorithm (𝒵 T) α}
    (hπ : M.IsConsistentLearner P π) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ priorGame (P T θ) (M.target θ) (π T) T
      {x | ENNReal.ofReal (onlineRegret (M.target θ) x.2) + ENNReal.ofReal (ε * Real.log T) <
        M.realisedValue θ T fun ϑ ↦ priorLogRatio (P T θ) (P T ϑ) x.1}) atTop (𝓝 0) := by
  classical
  cases nonempty_fintype Θ
  have hΔ := minGap_pos hK hθ
  -- the constants
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ k, gap (M.target θ) k := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := hG ▸ Finset.sum_nonneg fun k _ ↦ gap_nonneg
  obtain ⟨ζ, hζ0, hζG⟩ : ∃ ζ : ℝ, 0 < ζ ∧ ζ * G ≤ ε := by
    refine ⟨ε / (G + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hm0 : 0 < 2 * ζ * minGap (M.target θ) ^ 2 := by positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (2 * ζ * minGap (M.target θ) ^ 2) (1 / 2) := ⟨_, rfl⟩
  have hδ' : δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hδ ▸ lt_min hm0 (by norm_num), hδ ▸ (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨B, hB⟩ : ∃ B, B = G / minGap (M.target θ) ^ 3 + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := hB ▸ by positivity
  -- the union bound over the parameters
  have hlim1 : Tendsto (fun T : ℕ ↦ ∑ _ϑ : Θ, ENNReal.ofReal (Real.exp (-Real.log T))) atTop
      (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    rw [ENNReal.ofReal_zero] at h
    simpa using tendsto_finsetSum (Finset.univ : Finset Θ) fun _ _ ↦ h
  have hlim2 := tendsto_finsetSum (Finset.univ.filter (· ∈ M.alternatives θ)) fun ϑ hϑ ↦
    exchange_prior hK hM hθ hπ (Finset.mem_filter.1 hϑ).2 hδ' hB0
  have hlim := hlim1.add hlim2
  simp only [Finset.sum_const_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun T ↦ ?_
  have hl : 0 ≤ Real.log T := Real.log_natCast_nonneg T
  have hfst (ϑ : Θ) : priorGame (P T θ) (M.target θ) (π T) T
      {x | priorLogRatio (P T θ) (P T ϑ) x.1 ≤ ((-Real.log T : ℝ) : EReal)} ≤
        ENNReal.ofReal (Real.exp (-Real.log T)) := by
    refine le_of_eq_of_le ?_ (measure_priorLogRatio_le_le (P T θ) (P T ϑ) (-Real.log T))
    have h := Measure.fst_apply (ρ := priorGame (P T θ) (M.target θ) (π T) T)
      (measurableSet_le (P016.measurable_priorLogRatio (P T θ) (P T ϑ))
        (measurable_const (a := ((-Real.log T : ℝ) : EReal))))
    rw [priorGame, Measure.fst_compProd] at h
    exact h.symm
  refine (measure_mono (fun x hx ↦ ?_)).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun ϑ _ ↦ hfst ϑ))
      (measure_biUnion_finset_le _ _)))
  by_cases hlam : ∃ ϑ, priorLogRatio (P T θ) (P T ϑ) x.1 ≤ ((-Real.log T : ℝ) : EReal)
  · exact .inl (Set.mem_iUnion.2 hlam)
  push Not at hlam
  refine .inr ?_
  have hR := onlineRegret_nonneg (M.target θ) x.2
  -- the regret, hence the pulls, are at most a constant times `log T`
  have hRle : onlineRegret (M.target θ) x.2 ≤ G * (Real.log T / minGap (M.target θ) ^ 2) := by
    have h1 := (le_self_add.trans_lt hx).le.trans
      (realisedValue_le_of_neg_log_le hK hM hθ fun ϑ ↦ (hlam ϑ).le)
    rwa [← hG, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hN : ∀ k ≠ bestArm (M.target θ), (onlineCount k x.2 : ℝ) ≤ B * Real.log T := fun k hk ↦ by
    have h1 := (onlineCount_mul_minGap_le hθ x.2 hk).trans hRle
    have h2 : (onlineCount k x.2 : ℝ) ≤ G / minGap (M.target θ) ^ 3 * Real.log T := by
      refine ((le_div_iff₀ hΔ).2 h1).trans_eq ?_
      field_simp
    rw [hB]
    linarith
  -- a violated constraint
  obtain ⟨y, hy⟩ : ∃ y : α → ℝ≥0, ∀ k, (y k : ℝ) = onlineCount k x.2 + ζ * Real.log T :=
    ⟨fun k ↦ (onlineCount k x.2 + ζ * Real.log T).toNNReal,
      fun k ↦ Real.coe_toNNReal _ (by positivity)⟩
  have hcost : allocationCost y (M.target θ) =
      onlineRegret (M.target θ) x.2 + ζ * G * Real.log T := by
    simp only [allocationCost, hy, onlineRegret, hG, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  obtain ⟨ϑ, hϑ, hlt⟩ := exists_alternative_of_lt_realisedValue hM (x := y) (lt_of_le_of_lt (by
    rw [hcost, ← ENNReal.ofReal_add hR (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by gcongr)) hx)
  refine Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ ϑ, hϑ⟩)) ⟨?_, hN⟩
  have h1 := two_mul_minGap_sq_le_sum hK hM hθ hϑ
  have h2 := hlam ϑ
  simp only [hy, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hlt
  generalize priorLogRatio (P T θ) (P T ϑ) x.1 = l at hlt h2 ⊢
  induction l with
  | bot => simp
  | top => exact absurd (EReal.top_add_coe _ ▸ hlt) not_top_lt
  | coe l =>
    norm_cast at hlt ⊢
    have h3 : δ * Real.log T ≤ 2 * ζ * minGap (M.target θ) ^ 2 * Real.log T :=
      mul_le_mul_of_nonneg_right (hδ ▸ min_le_left _ _) hl
    have h4 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hζ0.le hl)
    linarith

end Incognita.P018
