/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.FrozenDecomposition
public import Incognita.P009.Ma3NormalCost

/-! # P009, `lem:2b-decomp`: normal cost plus failure cost of `MA-3`

* `one_le_mul_one_sub_sq`: `(1 - s)⁻² ≤ 1 + 2 s / η³` for `s ∈ [0, 1 - η]` (Step 2 of the paper);
* `ma3_decomp`: the frozen statement of [INC-P009, Lemma `lem:2b-decomp`]. Its Step 1 is
  `frozen_gaussian_decomposition_fall`, which counts the pulls of `a` directly instead of through
  the exit time of `lem:reduction`; the normal cost given the fall is `ma3_normal_sum_le`.
-/

@[expose] public section

open MeasureTheory Finset Learning Bandits Incognita.StochasticBandits

open ProbabilityTheory (gaussianReal cdf HasLaw iIndepFun IndepFun)

namespace Incognita.P009

/-- [INC-P009, proof of Lemma `lem:2b-decomp`, Step 2] `(1 - s)⁻² ≤ 1 + 2 s / η³` for
`0 ≤ s ≤ 1 - η`, `0 < η`, in the form used: `1 ≤ (1 + 2 / η³ · s) (1 - s)²`. -/
lemma one_le_mul_one_sub_sq {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (hsη : s ≤ 1 - η) :
    1 ≤ (1 + 2 / η ^ 3 * s) * (1 - s) ^ 2 := by
  have h1 : 0 < 1 - s := by linarith
  have h2 : η ^ 3 ≤ (1 - s) ^ 3 := pow_le_pow_left₀ hη.le (by linarith) 3
  have h3 : 2 / (1 - s) ^ 3 ≤ 2 / η ^ 3 := div_le_div_of_nonneg_left zero_le_two (by positivity) h2
  have h4 : 1 ≤ (1 + 2 / (1 - s) ^ 3 * s) * (1 - s) ^ 2 := by
    have : (1 + 2 / (1 - s) ^ 3 * s) * (1 - s) ^ 2 = ((1 - s) ^ 3 + 2 * s) / (1 - s) := by
      field_simp
    rw [this, le_div_iff₀ h1]
    nlinarith [mul_nonneg hs (sq_nonneg (1 - s)), mul_nonneg hs h1.le]
  refine h4.trans ?_
  gcongr

/-- **[INC-P009, Lemma `lem:2b-decomp`]** For `MA-3` at a horizon `T`, a sub-optimal arm `a` of gap
`Δ` and `η ∈ (0, 1)`, with `Ψ` the cost function of `lem:ma3-normal`(ii) and `D` the fall of the
index of an optimal arm:
`𝒦_inf (E N_a(T) - 1) ≤ Ψ(Δ) (1 + (2 / η³) E[D_+ ∧ Δ] / Δ) + (Δ² / 2) T P(D > (1 - η) Δ)`.
The hypothesis `T ≥ K` is not used. -/
@[nolint unusedArguments]
theorem ma3_decomp {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {kM cM γ Y₀ y ϑ : ℝ}
    (hkM : 0 < kM) (hcM : 0 ≤ cM) (hγ : 0 ≤ γ) (hY₀ : 0 ≤ Y₀) (hϑ : ϑ ∈ Set.Icc 0 1)
    (hy : Real.exp y < 2 * √Real.pi) {T : ℕ} (_hT : Fintype.card α ≤ T) (hT3 : 3 ≤ T)
    (alg : Learning.Algorithm Unit α ℝ)
    (halg : Incognita.StochasticBandits.IsIndexPolicy alg
      (Incognita.StochasticBandits.gaussianIndex
        (fun _ N ↦ Incognita.StochasticBandits.ma3Level kM cM γ Y₀ y ϑ (Fintype.card α) T N)))
    (θ : α → ℝ) (a : α) (ha : θ a < ⨆ k, θ k) {η : ℝ} (hη : η ∈ Set.Ioo 0 1)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) :
    let K := Fintype.card α
    let Δ := (⨆ k, θ k) - θ a
    let ℓT := Incognita.StochasticBandits.ma3Plateau cM y T
    let Λ : ℕ → ℝ := fun n ↦ Incognita.StochasticBandits.ma3Level kM cM γ Y₀ y ϑ K T n
    let b : ℕ → ℝ := fun n ↦ √(2 * Λ n)
    let cbar := cM + γ * Real.log (1 + Y₀)
    let Φbar : ℝ → ℝ := fun x ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-x)
    let kt : ℝ → ℕ := fun w ↦
      {s : ℕ | 1 ≤ s ∧ w * √(s : ℝ) - b s < -√(2 * Real.log (Real.log T))}.ncard
    let Ψ : ℝ → ℝ := fun w ↦ min (min (ℓT + 5.2)
      (1 / 2 + Λ (max (kt w) 1) + Λ 1 * Φbar (√(2 * Real.log (Real.log T)))))
      (1 + cbar + Real.log (1 + T * w ^ 2 / (kM * K)))
    let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, ξ i ω
    let D : Ω → ℝ := fun ω ↦ ⨆ k : Finset.Icc 1 T, (-(S k ω / k) - b k / √(k : ℝ))
    (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ a).toReal *
        (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit
            (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
              θ))) - 1) ≤
      Ψ Δ * (1 + 2 / η ^ 3 * (∫ ω, min (max (D ω) 0) Δ ∂ℙ) / Δ) +
        Δ ^ 2 / 2 * T * ℙ.real {ω | (1 - η) * Δ < D ω} := by
  intro K Δ ℓT Λ b cbar Φbar kt Ψ S D
  have hΔ : 0 < Δ := sub_pos.2 ha
  have hK2 : 2 ≤ K := Fintype.one_lt_card
  have hK1 : 1 ≤ K := by omega
  have hη0 : 0 < η := hη.1
  obtain ⟨-, hmono2, hmono3⟩ :=
    ma3_normal_cost (y := y) hkM hcM hγ hY₀ hϑ hy hK2 hT3 hξ hξind
  have hsum := fun w hw ↦ ma3_normal_sum_le (y := y) (w := w) hkM hcM hγ hY₀ hϑ hK1
    (by omega : 1 ≤ T) hw
  -- `Ψ` is non-negative and non-decreasing
  have hΨ0 : 0 ≤ Ψ Δ := le_trans (mul_nonneg (by positivity)
    (tsum_nonneg fun _ ↦ ProbabilityTheory.cdf_nonneg _ _)) (hsum Δ hΔ).2
  have hΨmono : ∀ w, 0 < w → w ≤ Δ → Ψ w ≤ Ψ Δ := fun w hw hwΔ ↦
    min_le_min (min_le_min le_rfl (hmono2 hw hΔ hwΔ)) (hmono3 hw hΔ hwΔ)
  have hDm : AEMeasurable D ℙ :=
    (measurable_fall b T).comp_aemeasurable (aemeasurable_pi_iff.2 fun i ↦ (hξ i).aemeasurable)
  -- the pointwise bound, given the fall `D`
  set c : ℝ := 2 / η ^ 3 with hc
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ ω, Δ ^ 2 / 2 * ∑ s ∈ Ico 1 T, Φbar (√(s : ℝ) * (Δ - D ω) - b s) ≤
      Ψ Δ * (1 + c * min (max (D ω) 0) Δ / Δ) +
        Δ ^ 2 / 2 * T * {ω | (1 - η) * Δ < D ω}.indicator 1 ω := by
    intro ω
    have hm0 : 0 ≤ min (max (D ω) 0) Δ := le_min (le_max_right _ _) hΔ.le
    by_cases hω : (1 - η) * Δ < D ω
    · rw [Set.indicator_of_mem (by exact hω)]
      have h1 : ∑ s ∈ Ico 1 T, Φbar (√(s : ℝ) * (Δ - D ω) - b s) ≤ T := by
        refine (sum_le_card_nsmul _ _ 1 fun s _ ↦ ProbabilityTheory.cdf_le_one _ _).trans ?_
        rw [Nat.card_Ico, nsmul_eq_mul, mul_one]
        exact_mod_cast Nat.sub_le T 1
      have h2 : 0 ≤ Ψ Δ * (1 + c * min (max (D ω) 0) Δ / Δ) := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Δ ^ 2 / 2)
      simp only [Pi.one_apply, mul_one]
      linarith
    · rw [Set.indicator_of_notMem (by exact hω), mul_zero, add_zero]
      have hD := not_lt.1 hω
      set d := max (D ω) 0
      have hd0 : 0 ≤ d := le_max_right _ _
      have hdη : d ≤ (1 - η) * Δ := max_le hD (mul_nonneg (by linarith [hη.2]) hΔ.le)
      have hdΔ : d < Δ := by nlinarith
      rw [min_eq_left hdΔ.le]
      set w := Δ - d
      have hw : 0 < w := sub_pos.2 hdΔ
      obtain ⟨hs, hle⟩ := hsum w hw
      have h1 : ∑ s ∈ Ico 1 T, Φbar (√(s : ℝ) * (Δ - D ω) - b s) ≤
          ∑' n : ℕ, Φbar (w * √((n + 1 : ℕ) : ℝ) - b (n + 1)) := by
        rw [sum_Ico_eq_sum_range]
        refine le_trans (sum_le_sum fun n _ ↦ ?_)
          (hs.sum_le_tsum (range (T - 1)) fun _ _ ↦ ProbabilityTheory.cdf_nonneg _ _)
        rw [add_comm 1 n]
        refine ProbabilityTheory.monotone_cdf _ (neg_le_neg (sub_le_sub_right ?_ _))
        rw [mul_comm w]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_left _ _) _) (Real.sqrt_nonneg _)
      have h2 : w ^ 2 / 2 * ∑ s ∈ Ico 1 T, Φbar (√(s : ℝ) * (Δ - D ω) - b s) ≤ Ψ Δ :=
        (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
          (hle.trans (hΨmono w hw (sub_le_self _ hd0)))
      have hs0 : 0 ≤ ∑ s ∈ Ico 1 T, Φbar (√(s : ℝ) * (Δ - D ω) - b s) :=
        sum_nonneg fun _ _ ↦ ProbabilityTheory.cdf_nonneg _ _
      have h3 := one_le_mul_one_sub_sq (s := d / Δ) hη0 (by positivity)
        (by rwa [div_le_iff₀ hΔ])
      have h4 : (1 - d / Δ) ^ 2 * Δ ^ 2 = w ^ 2 := by
        rw [← mul_pow, sub_mul, div_mul_cancel₀ _ hΔ.ne', one_mul]
      have h5 : Δ ^ 2 ≤ (1 + c * d / Δ) * w ^ 2 := by
        rw [← h4, ← mul_assoc, mul_div_assoc]
        exact le_mul_of_one_le_left (by positivity) h3
      calc _ ≤ (1 + c * d / Δ) * w ^ 2 / 2 *
            ∑ s ∈ Ico 1 T, Φbar (√(s : ℝ) * (Δ - D ω) - b s) := by gcongr
        _ = (1 + c * d / Δ) * (w ^ 2 / 2 *
            ∑ s ∈ Ico 1 T, Φbar (√(s : ℝ) * (Δ - D ω) - b s)) := by ring
        _ ≤ (1 + c * d / Δ) * Ψ Δ := by gcongr
        _ = _ := mul_comm _ _
  -- the integral of the pointwise bound
  have hint : ∀ s ∈ Ico 1 T, Integrable (fun ω ↦ Φbar (√(s : ℝ) * (Δ - D ω) - b s)) ℙ := by
    intro s _
    refine Integrable.of_bound ((ProbabilityTheory.monotone_cdf _).measurable.comp_aemeasurable
      (by fun_prop)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (ProbabilityTheory.cdf_nonneg _ _)]
    exact ProbabilityTheory.cdf_le_one _ _
  have hintm : Integrable (fun ω ↦ min (max (D ω) 0) Δ) ℙ := by
    refine Integrable.of_bound (by fun_prop) Δ (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (le_max_right _ _) hΔ.le)]
    exact min_le_right _ _
  have hset : NullMeasurableSet {ω | (1 - η) * Δ < D ω} ℙ :=
    nullMeasurableSet_lt aemeasurable_const hDm
  have hinti : Integrable ({ω | (1 - η) * Δ < D ω}.indicator (1 : Ω → ℝ)) ℙ :=
    (integrable_const (1 : ℝ)).indicator₀ hset
  have hdec := frozen_gaussian_decomposition_fall hξ hξind Λ T halg θ ha
  have hkinf : (expFamilyKinf (gaussianReal 0 1) θ a).toReal = Δ ^ 2 / 2 := by
    rw [expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity)]
  rw [hkinf]
  refine (mul_le_mul_of_nonneg_left hdec (by positivity)).trans ?_
  rw [← integral_finsetSum _ hint, ← integral_const_mul]
  refine (integral_mono ((integrable_finsetSum _ hint).const_mul _)
    (((integrable_const _).add ((hintm.const_mul c).div_const Δ)).const_mul _ |>.add
      (hinti.const_mul _)) hpt).trans_eq ?_
  rw [integral_add' (((integrable_const _).add ((hintm.const_mul c).div_const Δ)).const_mul _)
    (hinti.const_mul _), integral_const_mul, integral_const_mul,
    integral_add' (integrable_const _) ((hintm.const_mul c).div_const Δ), integral_div,
    integral_const_mul]
  have h1 : ∫ ω, {ω | (1 - η) * Δ < D ω}.indicator (1 : Ω → ℝ) ω ∂ℙ =
      ℙ.real {ω | (1 - η) * Δ < D ω} := by
    rw [integral_indicator₀ hset]; simp
  rw [h1]
  simp

end Incognita.P009
