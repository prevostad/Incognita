/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.OneTolerance
public import Incognita.P018.RealisedValue
public import Incognita.TransferBandits.MixtureEvidence

/-! # P018, `thm:finite`(ii), Step 1: the plan given by the realised value

## Main statements

* `neg_log_card_le_mixtureEvidence`, `priorLogRatio_sub_le_mixtureEvidence`: the mixture evidence is
  at least each of its terms, up to `log |Θ|`.
* `eventually_exists_finite_plan`: an allocation that nearly attains the realised value gives the
  numbers of pulls that `lem:run` asks for. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits Filter Incognita.TransferBandits

open Incognita.BatchedBandits (minGap allocationCost minGap_le)

open scoped ENNReal NNReal Topology

namespace Incognita.P018

section Mixture

variable {Θ 𝒵 : Type*} [Fintype Θ] [MeasurableSpace 𝒵] (P : Θ → Measure 𝒵) (z : 𝒵)

lemma log_inv_card [Nonempty Θ] :
    ENNReal.log (Fintype.card Θ : ℝ≥0∞)⁻¹ = ((-Real.log (Fintype.card Θ) : ℝ) : EReal) := by
  rw [ENNReal.log_inv, ENNReal.log_pos_real (by simp) (by simp), ENNReal.toReal_natCast,
    EReal.coe_neg]

/-- [INC-P018, proof of Theorem `thm:finite`] The term `ϑ' = ϑ` of the mixture evidence. -/
lemma neg_log_card_le_mixtureEvidence (ϑ : Θ) :
    ((-Real.log (Fintype.card Θ) : ℝ) : EReal) ≤ mixtureEvidence P z ϑ := by
  classical
  have : Nonempty Θ := ⟨ϑ⟩
  rw [← log_inv_card]
  refine ENNReal.log_monotone (le_mul_of_one_le_right zero_le ?_)
  exact (by simp : (1 : ℝ≥0∞) ≤ if ϑ = ϑ then 1 else _).trans (Finset.single_le_sum
    (f := fun ϑ' ↦ if ϑ' = ϑ then 1 else EReal.exp (priorLogRatio (P ϑ') (P ϑ) z))
    (fun _ _ ↦ zero_le) (Finset.mem_univ ϑ))

/-- [INC-P018, proof of Theorem `thm:finite`] The term `ϑ' = θ` of the mixture evidence. -/
lemma priorLogRatio_sub_le_mixtureEvidence {θ ϑ : Θ} (h : θ ≠ ϑ) :
    priorLogRatio (P θ) (P ϑ) z + ((-Real.log (Fintype.card Θ) : ℝ) : EReal) ≤
      mixtureEvidence P z ϑ := by
  classical
  have : Nonempty Θ := ⟨ϑ⟩
  rw [← log_inv_card, ← EReal.log_exp (priorLogRatio (P θ) (P ϑ) z), ← ENNReal.log_mul_add,
    mul_comm]
  refine ENNReal.log_monotone (mul_le_mul_right ?_ _)
  exact (by simp [h] : EReal.exp (priorLogRatio (P θ) (P ϑ) z) ≤ if θ = ϑ then 1 else
    EReal.exp (priorLogRatio (P θ) (P ϑ) z)).trans (Finset.single_le_sum
    (f := fun ϑ' ↦ if ϑ' = ϑ then 1 else EReal.exp (priorLogRatio (P ϑ') (P ϑ) z))
    (fun _ _ ↦ zero_le) (Finset.mem_univ θ))

end Mixture

section Plan

variable {Θ α ι : Type*} [MetricSpace Θ] [Fintype Θ] [Fintype α] [Nonempty α]
  [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {M : StructuredModel Θ α ι} {S : Schedule α} {θ : Θ}

omit [Fintype Θ] in
open Classical in
/-- [INC-P018, proof of Theorem `thm:finite`, Step 1] The numbers of pulls `n°` suffice: `n°_{k⋆}`
is at least `w l`, and `n°_k` at least `x_k + ζ l`, where `x` satisfies the constraints of the
realised value. -/
lemma isSufficient_finite_plan [CompactSpace Θ] (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) (hθ : θ ∈ M.uniqueOptimal) {lam γ : Θ → EReal} {T : ℕ}
    {b ζ w ξ : ℝ} (hζ : 0 ≤ ζ) (hlam : ∀ ϑ, ((-Real.log T : ℝ) : EReal) ≤ lam ϑ)
    (hγ : ∀ ϑ, ((-b : ℝ) : EReal) ≤ γ ϑ)
    (hγlam : ∀ ϑ, θ ≠ ϑ → lam ϑ + ((-b : ℝ) : EReal) ≤ γ ϑ)
    (hw : ∀ ϑ, M.targetKL (bestArm (M.target θ)) θ ϑ ≠ 0 →
      2 + 2 * ξ ≤ w * (M.targetKL (bestArm (M.target θ)) θ ϑ).toReal)
    (hb : b ≤ Real.log T)
    (hb' : 2 * ξ * Real.log T + b ≤ 2 * ζ * minGap (M.target θ) ^ 2 * Real.log T)
    {x : α → ℝ≥0} (hx : ∀ ϑ ∈ M.alternatives θ, (Real.log T : EReal) - lam ϑ ≤
      ((∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), x k * (M.targetKL k θ ϑ).toReal : ℝ) :
        EReal))
    {n : α → ℕ} (hbest : w * Real.log T ≤ n (bestArm (M.target θ)))
    (hn : ∀ k ≠ bestArm (M.target θ), x k + ζ * Real.log T ≤ n k) :
    M.IsSufficient γ 0 ((1 + 2 * ξ) * Real.log T) θ (bestArm (M.target θ))
      (fun k ↦ (n k : ℝ≥0)) := by
  intro ϑ hϑ
  rw [StructuredModel.suboptimalBy_zero] at hϑ
  have hl : 0 ≤ Real.log T := Real.log_natCast_nonneg T
  rw [coe_sum_mul_targetKL hM, ← Finset.add_sum_erase _ _ (Finset.mem_univ (bestArm (M.target θ)))]
  simp only [NNReal.coe_natCast]
  have hsum0 : 0 ≤ ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)),
      (n k : ℝ) * (M.targetKL k θ ϑ).toReal := Finset.sum_nonneg fun k _ ↦ by positivity
  by_cases h0 : M.targetKL (bestArm (M.target θ)) θ ϑ = 0
  · -- an alternative: the constraint of the realised value
    have hϑA : ϑ ∈ M.alternatives θ := ⟨hϑ, h0⟩
    have hne : θ ≠ ϑ := by
      rintro rfl
      exact absurd hϑ (by simp [StructuredModel.suboptimalAt])
    have h1 := hx ϑ hϑA
    have h2 := hγlam ϑ hne
    have h3 := hlam ϑ
    have h4 := two_mul_minGap_sq_le_sum hK hM hθ hϑA
    have h5 : ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), x k * (M.targetKL k θ ϑ).toReal +
        ζ * Real.log T * ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)),
          (M.targetKL k θ ϑ).toReal ≤ ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)),
            (n k : ℝ) * (M.targetKL k θ ϑ).toReal := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hn k (Finset.ne_of_mem_erase hk)) ENNReal.toReal_nonneg
    have h6 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hζ hl)
    generalize lam ϑ = l at h1 h2 h3
    induction l with
    | bot => simp at h3
    | top =>
      rw [EReal.top_add_coe, top_le_iff] at h2
      rw [h2, EReal.coe_add_top]
      exact le_top
    | coe l =>
      refine le_trans ?_ (add_le_add_right h2 _)
      norm_cast at h1 ⊢
      rw [h0, ENNReal.toReal_zero, mul_zero, zero_add]
      linarith
  · -- the best arm changes its law: its pulls suffice
    refine le_trans ?_ (add_le_add_right (hγ ϑ) _)
    norm_cast
    have h1 := mul_le_mul_of_nonneg_right (hw ϑ h0) hl
    have h2 := mul_le_mul_of_nonneg_right hbest
      (ENNReal.toReal_nonneg (a := M.targetKL (bestArm (M.target θ)) θ ϑ))
    linarith

/-- [INC-P018, proof of Theorem `thm:finite`, Step 1] **The plan.** For `T` large, if no
log-likelihood ratio is below `-log T`, and if the evidence `γ` is at least `-log |Θ|` and
`λ - log |Θ|`, some numbers of pulls suffice and cost at most the realised value, up to `ε log T`.
The horizon does not depend on the prior data. -/
lemma eventually_exists_finite_plan (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hS : M.IsSlowSchedule S) (hθ : θ ∈ M.uniqueOptimal) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ lam γ : Θ → EReal, (∀ ϑ, ((-Real.log T : ℝ) : EReal) ≤ lam ϑ) →
      (∀ ϑ, ((-Real.log (Fintype.card Θ) : ℝ) : EReal) ≤ γ ϑ) →
      (∀ ϑ, θ ≠ ϑ → lam ϑ + ((-Real.log (Fintype.card Θ) : ℝ) : EReal) ≤ γ ϑ) →
      ∃ n : α → ℕ, (∀ k, n k ∈ Set.Icc (initialPulls T) (S.maxPulls T)) ∧
        M.IsSufficient γ 0 ((1 + 2 * S.slack T) * Real.log T) θ (bestArm (M.target θ))
          (fun k ↦ (n k : ℝ≥0)) ∧
        ENNReal.ofReal (∑ k, gap (M.target θ) k * n k + Fintype.card α +
          4 * Fintype.card α * (S.width T ^ 3)⁻¹ * S.maxPulls T) ≤
            M.realisedValue θ T lam + ENNReal.ofReal (ε * Real.log T) := by
  classical
  have hΔ := minGap_pos hK hθ
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ k, gap (M.target θ) k := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := hG ▸ Finset.sum_nonneg fun k _ ↦ gap_nonneg
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨ζ, hζ0, hζG⟩ : ∃ ζ : ℝ, 0 < ζ ∧ ζ * G ≤ ε / 3 := by
    refine ⟨ε / 3 / (G + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hw : Tendsto (fun T : ℕ ↦ S.width T) atTop atTop :=
    hS.tendsto_width.comp tendsto_natCast_atTop_atTop
  have hξ : Tendsto (fun T : ℕ ↦ S.slack T) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hw
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hκ : ∀ᶠ T : ℕ in atTop, ∀ ϑ, M.targetKL (bestArm (M.target θ)) θ ϑ ≠ 0 →
      3 ≤ S.width T * (M.targetKL (bestArm (M.target θ)) θ ϑ).toReal := eventually_all.2 fun ϑ ↦ by
    by_cases h : M.targetKL (bestArm (M.target θ)) θ ϑ = 0
    · simp [h]
    · have := ENNReal.toReal_pos h (hM.targetKL_ne_top _ θ ϑ)
      filter_upwards [(hw.atTop_mul_const this).eventually_ge_atTop 3] with T hT _ using hT
  have hζΔ : 0 < ζ * minGap (M.target θ) ^ 2 := by positivity
  filter_upwards [hκ, hξ.eventually_le_const (half_pos hζΔ),
    hξ.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    hlog.eventually_ge_atTop (Real.log (Fintype.card Θ)),
    hlog.eventually_ge_atTop (Real.log (Fintype.card Θ) / (ζ * minGap (M.target θ) ^ 2)),
    hw.eventually_ge_atTop ((G / minGap (M.target θ) ^ 2 + ε / 3) / minGap (M.target θ) + ζ),
    eventually_remainder_le hS hε3, eventually_ge_atTop S.start]
    with T hκT hξT hξT' hbT hbT' hwT hrem hST lam γ hlam hγ hγlam
  have hT' : (S.start : ℝ) ≤ (T : ℝ) := by exact_mod_cast hST
  have hL : 0 < Real.log T := zero_lt_one.trans_le (one_le_log_of_start_le hS hT')
  rw [div_le_iff₀ hζΔ] at hbT'
  -- an allocation that nearly attains the realised value
  have hv := realisedValue_le_of_neg_log_le (T := T) hK hM hθ hlam
  rw [← hG] at hv
  have hvtop : M.realisedValue θ T lam ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  obtain ⟨x, h⟩ := iInf_lt_iff.1 (ENNReal.lt_add_right hvtop
    (ENNReal.ofReal_pos.2 (mul_pos hε3 hL)).ne')
  obtain ⟨hx, hxcost⟩ := iInf_lt_iff.1 h
  have hx0 : 0 ≤ allocationCost x (M.target θ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (x k).coe_nonneg gap_nonneg
  have hxle : allocationCost x (M.target θ) ≤
      (G / minGap (M.target θ) ^ 2 + ε / 3) * Real.log T := by
    have h1 := hxcost.le.trans (add_le_add_left hv _)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    refine h1.trans_eq ?_
    ring
  have hxk (k : α) (hk : k ≠ bestArm (M.target θ)) : (x k : ℝ) ≤
      (G / minGap (M.target θ) ^ 2 + ε / 3) / minGap (M.target θ) * Real.log T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hΔ]
    refine le_trans (mul_le_mul_of_nonneg_left (minGap_le (hθ k hk)) (x k).coe_nonneg) ?_
    exact (Finset.single_le_sum (f := fun k ↦ (x k : ℝ) * gap (M.target θ) k)
      (fun a _ ↦ mul_nonneg (x a).coe_nonneg gap_nonneg) (Finset.mem_univ k)).trans hxle
  -- the numbers of pulls
  obtain ⟨y, hy⟩ : ∃ y : α → ℝ≥0, ∀ k, (y k : ℝ) = x k + ζ * Real.log T :=
    ⟨fun k ↦ (x k + ζ * Real.log T).toNNReal, fun k ↦ Real.coe_toNNReal _ (by positivity)⟩
  set n : α → ℕ := fun k ↦ if k = bestArm (M.target θ) then S.maxPulls T
    else max (initialPulls T) ⌈(y k : ℝ)⌉₊ with hn
  have hn₀ : initialPulls T ≤ S.maxPulls T := S.initialPulls_le T hT'
  refine ⟨n, fun k ↦ ?_, ?_, ?_⟩
  · rw [hn]
    dsimp only
    split_ifs with hk
    · exact ⟨hn₀, le_rfl⟩
    · refine ⟨le_max_left _ _, max_le hn₀ ?_⟩
      rw [hS.maxPulls_eq hT']
      refine Nat.ceil_mono ?_
      rw [hy]
      have := mul_le_mul_of_nonneg_right hwT hL.le
      linarith [hxk k hk]
  · refine isSufficient_finite_plan (w := S.width T) (x := x) hK hM hθ hζ0.le hlam hγ hγlam
      (fun ϑ hϑ ↦ by linarith [hκT ϑ hϑ]) hbT ?_ (fun ϑ hϑ ↦ ?_) ?_ fun k hk ↦ ?_
    · have := mul_le_mul_of_nonneg_right hξT hL.le
      linarith
    · rw [← coe_sum_mul_targetKL hM]
      exact hx ϑ hϑ
    · simp only [hn, ite_true, hS.maxPulls_eq hT']
      exact Nat.le_ceil _
    · simp only [hn, hk, ite_false, Nat.cast_max, ← hy]
      exact (Nat.le_ceil _).trans (le_max_right _ _)
  · have hcost := sum_gap_mul_le (M := M) (θ := θ) (l := 1) (x := y) (n := n)
      (Nat.cast_nonneg (initialPulls T)) fun k hk ↦ by
        simp only [hn, hk, ite_false, Nat.cast_max, mul_one]
        have h1 := (Nat.ceil_lt_add_one (y k).coe_nonneg).le
        exact max_le (by linarith [(y k).coe_nonneg])
          (by linarith [Nat.cast_nonneg (α := ℝ) (initialPulls T)])
    have hcy : allocationCost y (M.target θ) =
        allocationCost x (M.target θ) + ζ * G * Real.log T := by
      simp only [allocationCost, hy, hG, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h1 := mul_le_mul_of_nonneg_right hζG hL.le
    calc _ ≤ ENNReal.ofReal (allocationCost x (M.target θ) +
          (ε / 3 * Real.log T + ε / 3 * Real.log T)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ (M.realisedValue θ T lam + ENNReal.ofReal (ε / 3 * Real.log T)) +
          ENNReal.ofReal (ε / 3 * Real.log T + ε / 3 * Real.log T) := by
          rw [ENNReal.ofReal_add hx0 (by positivity)]
          gcongr
          exact hxcost.le
      _ = _ := by
          rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          ring

end Plan

end Incognita.P018
