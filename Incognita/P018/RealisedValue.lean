/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.LowerFinite

/-! # P018: the realised value is measurable and integrable

For `thm:finite`(ii) and `lem:agree`: the realised value is at most
`H_θ (log T + ∑_ϑ e^{-λ_T(ϑ)})`, and each `e^{-λ_T(ϑ)}` has a mean of at most `1` under `θ`. This
replaces the second moments of the paper.

## Main statements

* `lintegral_exp_neg_priorLogRatio_le`, `lintegral_sum_exp_neg_le`: the mean of `e^{-λ}`.
* `realisedValue_le_mul_add_sum_exp`: the bound of the realised value.
* `measurable_realisedValue`: it is a measurable function of the log-likelihood ratios.
* `tendsto_lintegral_of_tendsto_measure`: convergence in mean from convergence in probability. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits Filter Incognita.TransferBandits

open Incognita.BatchedBandits (minGap allocationCost)

open scoped ENNReal NNReal Topology

namespace Incognita.P018

/-- The inverse of the likelihood ratio of `P` to `P'` has a mean of at most `1` under `P`. -/
lemma lintegral_exp_neg_priorLogRatio_le {𝒵 : Type*} [MeasurableSpace 𝒵] (P P' : Measure 𝒵)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] :
    ∫⁻ z, EReal.exp (-priorLogRatio P P' z) ∂P ≤ 1 := by
  have hsing := Measure.mutuallySingular_singularPart P P'
  have hr := Measure.measurable_rnDeriv P P'
  have h1 (z : 𝒵) : EReal.exp (-priorLogRatio P P' z) =
      hsing.nullSet.indicator (fun z ↦ (P.rnDeriv P' z)⁻¹) z := by
    by_cases hz : z ∈ hsing.nullSet
    · simp only [priorLogRatio, hz, ite_true, Set.indicator_of_mem, ← ENNReal.log_inv,
        ENNReal.exp_log]
    · simp [priorLogRatio, hz]
  have hP : P.restrict hsing.nullSet =
      (P'.withDensity (P.rnDeriv P')).restrict hsing.nullSet := by
    refine (congrArg (Measure.restrict · hsing.nullSet)
      (Measure.haveLebesgueDecomposition_add P P')).trans ?_
    rw [Measure.restrict_add, hsing.restrict_nullSet, zero_add]
  simp_rw [h1]
  rw [lintegral_indicator hsing.measurableSet_nullSet, hP]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  refine (lintegral_withDensity_eq_lintegral_mul P' hr hr.inv).trans_le ?_
  refine (lintegral_mono (g := fun _ ↦ 1) fun z ↦ ENNReal.mul_inv_le_one _).trans ?_
  simp

/-- The sum `∑_ϑ e^{-λ(ϑ)}` is measurable. -/
lemma measurable_sum_exp_neg {Θ 𝒵 : Type*} [Fintype Θ] [MeasurableSpace 𝒵] (P : Θ → Measure 𝒵)
    (θ : Θ) : Measurable fun z ↦ ∑ ϑ, EReal.exp (-priorLogRatio (P θ) (P ϑ) z) :=
  Finset.measurable_sum _ fun ϑ _ ↦ (P016.measurable_priorLogRatio (P θ) (P ϑ)).neg.ereal_exp

/-- The sum `∑_ϑ e^{-λ(ϑ)}` has a mean of at most `|Θ|` under `θ`. -/
lemma lintegral_sum_exp_neg_le {Θ 𝒵 : Type*} [Fintype Θ] [MeasurableSpace 𝒵] (P : Θ → Measure 𝒵)
    [∀ ϑ, IsProbabilityMeasure (P ϑ)] (θ : Θ) :
    ∫⁻ z, ∑ ϑ, EReal.exp (-priorLogRatio (P θ) (P ϑ) z) ∂(P θ) ≤ Fintype.card Θ := by
  refine (lintegral_finsetSum _ fun ϑ _ ↦
    (P016.measurable_priorLogRatio (P θ) (P ϑ)).neg.ereal_exp).trans_le ?_
  exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun ϑ _ ↦
    lintegral_exp_neg_priorLogRatio_le _ _).trans (by simp)

/-- `a ≤ e^a` in `[-∞, ∞]`. -/
lemma le_coe_exp (a : EReal) : a ≤ (EReal.exp a : EReal) := by
  induction a with
  | bot => simp
  | top => simp
  | coe r =>
    rw [EReal.exp_coe, EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_pos r).le]
    exact_mod_cast (by linarith [Real.add_one_le_exp r] : r ≤ Real.exp r)

section Value

variable {Θ α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] [Fintype α] [Nonempty α]
  {M : StructuredModel Θ α ι} {θ : Θ} {T : ℕ}

/-- [INC-P018, proof of Theorem `thm:finite`, Step 3] The realised value is at most
`H_θ (log T + ∑_ϑ e^{-λ(ϑ)})`, where `H_θ = ∑_k Δ_k / (2 Δ_min²)`. -/
lemma realisedValue_le_mul_add_sum_exp [MetricSpace Θ] [Fintype Θ] [Finite ι]
    [MeasurableSingletonClass α] [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) (hθ : θ ∈ M.uniqueOptimal) (lam : Θ → EReal) :
    M.realisedValue θ T lam ≤
      ENNReal.ofReal ((∑ k, gap (M.target θ) k) / (2 * minGap (M.target θ) ^ 2)) *
        (ENNReal.ofReal (Real.log T) + ∑ ϑ, EReal.exp (-lam ϑ)) := by
  have h0 := minGap_pos hK hθ
  have hG : 0 < ∑ k, gap (M.target θ) k := by
    have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 hK
    obtain ⟨k, hk⟩ := exists_ne (bestArm (M.target θ))
    exact (hθ k hk).trans_le (Finset.single_le_sum (f := fun k ↦ gap (M.target θ) k)
      (fun _ _ ↦ gap_nonneg) (Finset.mem_univ k))
  set D := ∑ ϑ, EReal.exp (-lam ϑ) with hD
  by_cases htop : D = ∞
  · rw [htop, add_top, ENNReal.mul_top (by simpa using (by positivity))]
    exact le_top
  have hle (ϑ : Θ) : ((-D.toReal : ℝ) : EReal) ≤ lam ϑ := by
    rw [EReal.coe_neg, EReal.neg_le]
    refine (le_coe_exp _).trans ?_
    rw [EReal.coe_ennreal_toReal htop, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact Finset.single_le_sum (f := fun ϑ ↦ EReal.exp (-lam ϑ)) (fun _ _ ↦ zero_le)
      (Finset.mem_univ ϑ)
  refine (realisedValue_le_of_neg_le hK hM hθ ENNReal.toReal_nonneg hle).trans (le_of_eq ?_)
  rw [mul_div_assoc', mul_div_right_comm, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (Real.log_natCast_nonneg T) ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal htop]

/-- The realised value is measurable in the log-likelihood ratios: the allocations can be taken
rational. -/
lemma measurable_realisedValue [Countable Θ] {𝒵 : Type*} [MeasurableSpace 𝒵] {lam : 𝒵 → Θ → EReal}
    (hlam : ∀ ϑ, Measurable fun z ↦ lam z ϑ) :
    Measurable fun z ↦ M.realisedValue θ T (lam z) := by
  classical
  set C : (α → ℝ≥0) → Θ → EReal := fun x ϑ ↦
    ((∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), x k * M.targetKL k θ ϑ : ℝ≥0∞) : EReal)
    with hC
  have hrat (z : 𝒵) : M.realisedValue θ T (lam z) = ⨅ q : α → ℚ,
      if ∀ ϑ ∈ M.alternatives θ, (Real.log T : EReal) - lam z ϑ ≤
          C (fun k ↦ (q k : ℝ).toNNReal) ϑ then
        ENNReal.ofReal (allocationCost (fun k ↦ (q k : ℝ).toNNReal) (M.target θ)) else ∞ := by
    refine le_antisymm (le_iInf fun q ↦ ?_) (le_iInf₂ fun x hx ↦ ?_)
    · split_ifs with h
      · exact iInf₂_le (f := fun (x : α → ℝ≥0) _ ↦ ENNReal.ofReal (allocationCost x (M.target θ)))
          _ h
      · exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set G := ∑ k, gap (M.target θ) k with hG
      have hG0 : 0 ≤ G := Finset.sum_nonneg fun k _ ↦ gap_nonneg
      have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
      have hδ : 0 < ε / (G + 1) := by positivity
      have hx0 : 0 ≤ allocationCost x (M.target θ) :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (x k).coe_nonneg gap_nonneg
      choose q hq1 hq2 using fun k ↦ exists_rat_btwn (lt_add_of_pos_right (x k : ℝ) hδ)
      have hq (k : α) : (((q k : ℝ).toNNReal : ℝ≥0) : ℝ) = q k :=
        Real.coe_toNNReal _ ((x k).coe_nonneg.trans (hq1 k).le)
      refine (iInf_le _ q).trans ?_
      rw [ite_eq_left fun ϑ hϑ ↦ (hx ϑ hϑ).trans (EReal.coe_ennreal_le_coe_ennreal_iff.2 ?_)]
      · rw [← ENNReal.ofReal_coe_nnreal (p := ε), ← ENNReal.ofReal_add hx0 hε'.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc allocationCost (fun k ↦ (q k : ℝ).toNNReal) (M.target θ)
            ≤ ∑ k, (x k + ε / (G + 1)) * gap (M.target θ) k :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
                ((hq k).trans_le (hq2 k).le) gap_nonneg
          _ = allocationCost x (M.target θ) + ε * (G / (G + 1)) := by
              simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, allocationCost, ← hG]
              ring
          _ ≤ _ := by
              gcongr
              exact mul_le_of_le_one_right hε'.le ((div_le_one (by positivity)).2 (by linarith))
      · gcongr with k _
        exact NNReal.coe_le_coe.1 ((hq1 k).le.trans_eq (hq k).symm)
  simp_rw [hrat]
  refine Measurable.iInf fun q ↦ Measurable.ite ?_ measurable_const measurable_const
  simp only [Set.ofPred_forall]
  refine .iInter fun ϑ ↦ .iInter fun _ ↦ measurableSet_le ?_ measurable_const
  have hanti : Antitone fun l : EReal ↦ (Real.log T : EReal) - l :=
    fun _ _ h ↦ EReal.sub_le_sub le_rfl h
  exact hanti.measurable.comp (hlam ϑ)

end Value

/-- **Convergence in mean from convergence in probability**, on spaces that vary: `f_T` is at most a
constant plus `D_T`, the mean of `D_T` tends to `0`, and `f_T ≤ ε` with probability tending to `1`
for every `ε > 0`. No measurability is assumed. -/
lemma tendsto_lintegral_of_tendsto_measure {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {W : ∀ T, Measure (Ω T)} [∀ T, IsProbabilityMeasure (W T)] {f D : ∀ T, Ω T → ℝ≥0∞} {H : ℝ≥0∞}
    (hH : H ≠ ∞) (hf : ∀ᶠ T in atTop, ∀ x, f T x ≤ H + D T x)
    (hD : Tendsto (fun T ↦ ∫⁻ x, D T x ∂(W T)) atTop (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun T ↦ W T {x | ENNReal.ofReal ε < f T x}) atTop (𝓝 0)) :
    Tendsto (fun T ↦ ∫⁻ x, f T x ∂(W T)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
  have hlim : Tendsto (fun T ↦ H * W T {x | ENNReal.ofReal r < f T x} + ∫⁻ x, D T x ∂(W T)) atTop
      (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul (h r (by exact_mod_cast hr0)) (.inr hH)).add hD
  filter_upwards [hf, hlim.eventually_le_const (tsub_pos_of_lt hr)] with T hfT hT
  set s := toMeasurable (W T) {x | ENNReal.ofReal r < f T x} with hs
  have hsm : MeasurableSet s := measurableSet_toMeasurable _ _
  have hm : Measurable fun x ↦ (r : ℝ≥0∞) + s.indicator (fun _ ↦ H) x :=
    (measurable_const.indicator hsm).const_add _
  calc _ ≤ ∫⁻ x, (((r : ℝ≥0∞) + s.indicator (fun _ ↦ H) x) + D T x) ∂(W T) := by
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ s
        · rw [Set.indicator_of_mem hx]
          exact (hfT x).trans (add_le_add_left le_add_self _)
        · have h1 : f T x ≤ ENNReal.ofReal r := not_lt.1 fun h ↦ hx (subset_toMeasurable _ _ h)
          rw [ENNReal.ofReal_coe_nnreal] at h1
          exact h1.trans (le_self_add.trans le_self_add)
    _ = r + (H * W T {x | ENNReal.ofReal r < f T x} + ∫⁻ x, D T x ∂(W T)) := by
        rw [lintegral_add_left hm, lintegral_add_left measurable_const, lintegral_const,
          measure_univ, mul_one, lintegral_indicator_const hsm, hs, measure_toMeasurable, add_assoc]
    _ ≤ r + (η - r) := by gcongr
    _ = η := add_tsub_cancel_of_le hr.le

end Incognita.P018
