/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForLML.Probability.SubGaussianMaximal
public import Incognita.P001.LowerBound
public import Incognita.StochasticBandits.LocalFamily

/-! # P017, `lem:local`: local instances in a rich class

The proof of the frozen statement `Incognita.Statements.P017.local_family` [INC-P017, Lemma
`lem:local`], as in the paper. The law `ν₀` is given by condition (R2), with a variance `Var ν₀`
that is positive and close to `σ̄²` (or infinite).

* `isLocalFamily_expFamily`, case (a) of Definition `def:regular`: the exponential family through
  `ν₀`, moved by `y / (c √T)`, with `c² = Var ν₀` and the score `s(z) = (z - μ₀) / c`. The
  expansions of the cumulant generating function are those of [INC-P001, Theorem `thm:lowEF`]
  (`Incognita/P001/TransferExpFamily.lean`). The difference in (c) is deterministic.
* `isLocalFamily_perturbation`, case (b): the densities `1 + y g / √(I T)`, `I = ∫ g² dν₀`, for the
  truncated and centred identity `g` of `Incognita.P001.exists_perturbation`. The maximum over
  `m ≤ T` of the centred sums of the `s(ζ_i)²` is bounded by the maximal inequality for bounded
  variables (`Incognita.measure_exists_le_abs_sum_le_of_iIndepFun`), in place of Kolmogorov's
  inequality (for convenience).

## Main statements

* `Incognita.P017.local_family` [INC-P017, Lemma `lem:local`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace Incognita.P017

open Incognita.StochasticBandits

/-- `e^{a/T} ≤ 1 + a e^a / T` for `a ≥ 0` and `T ≥ 1`. -/
lemma exp_div_le_one_add {a T : ℝ} (ha : 0 ≤ a) (hT : 1 ≤ T) :
    Real.exp (a / T) ≤ 1 + a * Real.exp a / T := by
  have hx0 : 0 ≤ a / T := by positivity
  have h1 : 1 - a / T ≤ Real.exp (-(a / T)) := by linarith [Real.add_one_le_exp (-(a / T))]
  have h2 : Real.exp (a / T) * Real.exp (-(a / T)) = 1 := by rw [← Real.exp_add]; simp
  have h3 : Real.exp (a / T) ≤ Real.exp a := Real.exp_le_exp.2 (div_le_self ha hT)
  have h4 : a * Real.exp a / T = a / T * Real.exp a := by ring
  rw [h4]
  nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (a / T)).le,
    mul_le_mul_of_nonneg_left h3 hx0]

section ExpFamily

variable {C : Set (Measure ℝ)} {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀]

/-- [INC-P017, Lemma `lem:local`, case (a) of Definition `def:regular`] The exponential family
through `ν₀`, with the natural parameter `y / (σ √T)`, `σ² = ψ''(0)`, is a local family around `ν₀`
with the score `(z - μ₀) / σ` and the constant `σ`, in the directions `D` in which it stays in the
class. -/
lemma isLocalFamily_expFamily (hν₀ : ν₀ ∈ C) (h0 : 0 ∈ interior (integrableExpSet id ν₀)) {σ : ℝ}
    (hσ : 0 < σ) (hσ2 : σ ^ 2 = iteratedDeriv 2 (cgf id ν₀) 0) {D : Set ℝ}
    (hD : D = Set.univ ∨ D = Set.Ici 0 ∨ D = Set.Iic 0)
    (hC : ∀ y ∈ D, ∀ᶠ T : ℕ in atTop, ν₀.expFamily id (y / (σ * √T)) ∈ C) :
    IsLocalFamily C ν₀ D (fun z ↦ (z - ∫ x, x ∂ν₀) / σ) σ
      fun T y z ↦ Real.exp (y / (σ * √T) * z - cgf id ν₀ (y / (σ * √T))) := by
  have h0' : (0 : ℝ) ∈ integrableExpSet id ν₀ := interior_subset h0
  have hsqrt : Tendsto (fun T : ℕ ↦ √(T : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hmom : ∀ p : ℝ≥0, MemLp id p ν₀ := fun p ↦ memLp_of_mem_interior_integrableExpSet h0 p
  have hint : Integrable id ν₀ := by simpa using (hmom 1).integrable (by simp)
  have hcgf0 : cgf id ν₀ 0 = 0 := cgf_zero
  have hμ : deriv (cgf id ν₀) 0 = ∫ x, x ∂ν₀ := by
    have h := Measure.integral_expFamily h0
    rw [Measure.expFamily_zero] at h
    exact h.symm
  have hvar : ∫ z, (z - ∫ x, x ∂ν₀) ^ 2 ∂ν₀ = σ ^ 2 := by
    rw [hσ2, ← P001.variance_id_eq_iteratedDeriv_two_cgf h0,
      variance_eq_integral measurable_id.aemeasurable]
    rfl
  -- the interval `J = [-β, β]` on which `ψ'''` is bounded
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0
  have hJ : Set.Icc (0 - r / 2) (0 + r / 2) ⊆ interior (integrableExpSet id ν₀) := fun θ hθ ↦
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hθ.1, hθ.2])
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, ∀ θ ∈ Set.Icc (0 - r / 2) (0 + r / 2),
      |iteratedDeriv 3 (cgf id ν₀) θ| ≤ C₃ :=
    ⟨_, fun θ hθ ↦ P001.abs_iteratedDeriv_three_le_sSup (P001.analyticOnNhd_cgf_Icc hJ) hθ⟩
  have hβ : 0 < r / 2 := half_pos hr
  have hsmall : ∀ y : ℝ, ∀ᶠ T : ℕ in atTop, |y / (σ * √(T : ℝ))| ≤ r / 2 / 2 := fun y ↦ by
    have h := (P001.tendsto_div_mul_sqrt_natCast y hσ).abs
    rw [abs_zero] at h
    exact h.eventually (ge_mem_nhds (half_pos hβ))
  have hmem : ∀ {θ : ℝ}, |θ| ≤ r / 2 / 2 → θ ∈ interior (integrableExpSet id ν₀) ∧
      2 * θ ∈ interior (integrableExpSet id ν₀) := fun {θ} hθ ↦ by
    have h := P001.add_mem_Icc_of_abs_le_half (θ₀ := 0) hθ
    have h1 := hJ h.1
    have h2 := hJ h.2
    rw [zero_add] at h1 h2
    exact ⟨h1, h2⟩
  have hlaw : ∀ {T : ℕ} {y : ℝ}, |y / (σ * √(T : ℝ))| ≤ r / 2 / 2 → localLaw ν₀
      (fun T y z ↦ Real.exp (y / (σ * √T) * z - cgf id ν₀ (y / (σ * √T)))) T y =
        ν₀.expFamily id (y / (σ * √T)) := fun {T y} hy ↦ by
    have h := Measure.withDensity_expFamily (interior_subset (hmem hy).1) h0'
    rw [Measure.expFamily_zero] at h
    rw [← h, localLaw]
    simp [hcgf0]
  refine ⟨inferInstance, hν₀, hint, hD, by fun_prop, ?_, ?_, ?_, hσ, fun y hy ↦ ?_, fun y _ ↦ ?_,
    fun y _ ↦ ?_, fun y _ δ hδ ↦ ?_⟩
  · have h : ∫ z, (z - ∫ x, x ∂ν₀) ∂ν₀ = ∫ z, z ∂ν₀ - ∫ _, ∫ x, x ∂ν₀ ∂ν₀ :=
      integral_sub hint (integrable_const _)
    rw [integral_div, h]
    simp
  · simp_rw [div_pow]
    rw [integral_div, hvar, div_self (by positivity)]
  · have h4 : MemLp (fun z ↦ (z - ∫ x, x ∂ν₀) / σ) 4 ν₀ :=
      ((show MemLp id 4 ν₀ from hmom 4).sub (memLp_const _)).mul_const σ⁻¹
    refine (h4.integrable_norm_pow (by norm_num)).congr (.of_forall fun z ↦ ?_)
    simp only [Real.norm_eq_abs, Even.pow_abs (show Even 4 by decide)]
  · filter_upwards [hsmall y, hC y hy] with T hT hCT
    rw [hlaw hT]
    exact ⟨by fun_prop, fun z ↦ (Real.exp_pos _).le,
      Measure.isProbabilityMeasure_expFamily (interior_subset (hmem hT).1),
      Measure.integrable_expFamily (hmem hT).1, hCT⟩
  · -- (a) the derivative of `ψ'` at `0`
    have hd : HasDerivAt (deriv (cgf id ν₀)) (σ ^ 2) 0 := by
      have h := (analyticAt_cgf h0).deriv.differentiableAt.hasDerivAt
      rwa [hσ2, iteratedDeriv_succ, iteratedDeriv_one]
    have h := hd.hasFDerivAt.lim (y / σ) (c := fun T : ℕ ↦ √(T : ℝ)) (l := atTop)
      (by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hsqrt)
    have hlim : (ContinuousLinearMap.toSpanSingleton ℝ (σ ^ 2)) (y / σ) = σ * y := by
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      field_simp
    rw [hlim] at h
    refine h.congr' ?_
    filter_upwards [hsmall y] with T hT
    have h1 : ∫ z, z ∂(ν₀.expFamily id (y / (σ * √T))) = deriv (cgf id ν₀) (y / (σ * √T)) :=
      Measure.integral_expFamily (hmem hT).1
    have h2 : 0 + (√(T : ℝ))⁻¹ • (y / σ) = y / (σ * √T) := by
      rw [zero_add, smul_eq_mul]
      ring
    rw [hlaw hT, h1, h2, hμ, smul_eq_mul]
  · -- (b) the second difference of `ψ`
    refine ⟨2 * y ^ 2 * Real.exp (2 * y ^ 2), ?_⟩
    have hη : ∀ᶠ T : ℕ in atTop, C₃ * |y| / (σ ^ 3 * √(T : ℝ)) ≤ 1 / 2 :=
      (P001.tendsto_div_mul_sqrt_natCast (C₃ * |y|) (pow_pos hσ 3)).eventually
        (ge_mem_nhds (by norm_num))
    filter_upwards [hsmall y, hη, eventually_ge_atTop 1] with T hT hηT hT1
    have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
    have hT0 : (0 : ℝ) < T := by linarith
    have hd := P001.mul_cgf_second_diff_le hJ hC₃ hσ hσ2 hβ hT0 le_rfl hT
    have hsq := P001.integral_exp_sq_expFamily (ρ := ν₀) (θ₀ := 0) (δ := y / (σ * √T)) h0'
      (by rw [zero_add]; exact interior_subset (hmem hT).2)
    simp only [zero_add, hcgf0, sub_zero, add_zero, Measure.expFamily_zero] at hd hsq
    have hint2 := Integrable.of_integral_ne_zero (hsq.trans_ne (Real.exp_pos _).ne')
    simp_rw [← ENNReal.ofReal_pow (Real.exp_pos _).le]
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 (.of_forall fun z ↦ by positivity), hsq]
    refine ENNReal.ofReal_le_ofReal
      ((Real.exp_le_exp.2 ?_).trans (exp_div_le_one_add (by positivity) hT1'))
    rw [le_div_iff₀ hT0, mul_comm]
    refine hd.trans ?_
    nlinarith [sq_nonneg y]
  · -- (c) Taylor's formula for `ψ`; the event is empty for `T` large
    have hq : ∀ᶠ T : ℕ in atTop, C₃ * |y| ^ 3 / (6 * σ ^ 3 * √(T : ℝ)) < δ :=
      (P001.tendsto_div_mul_sqrt_natCast (C₃ * |y| ^ 3) (by positivity)).eventually
        (gt_mem_nhds hδ)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsmall y, hq, eventually_gt_atTop 0] with T hT hqT hT0
    have hT0' : (0 : ℝ) < T := by exact_mod_cast hT0
    have ht := P001.mul_abs_cgf_taylor_le hJ hC₃ hσ hσ2 hβ hT0' le_rfl hT
    simp only [zero_add, hcgf0, sub_zero, hμ] at ht
    refine (measure_mono_null (t := ∅) (fun ζ ↦ ?_) measure_empty).symm
    rintro ⟨m, hm, ⟨i, -, hi⟩ | hmδ⟩
    · exact absurd hi (Real.exp_pos _).ne'
    · refine absurd (hmδ.trans ?_) (not_le.2 (ht.trans_lt hqT))
      have hsT : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.2 hT0').ne'
      have hTsq : √(T : ℝ) ^ 2 = T := Real.sq_sqrt hT0'.le
      have e : ∑ i ∈ Finset.range m,
            Real.log (Real.exp (y / (σ * √T) * ζ i - cgf id ν₀ (y / (σ * √T)))) -
          y / √T * ∑ i ∈ Finset.range m, (ζ i - ∫ x, x ∂ν₀) / σ + y ^ 2 * m / (2 * T) =
          -(m * (cgf id ν₀ (y / (σ * √T)) - y / (σ * √T) * ∫ x, x ∂ν₀ -
            σ ^ 2 / 2 * (y / (σ * √T)) ^ 2)) := by
        have h1 : σ ^ 2 / 2 * (y / (σ * √T)) ^ 2 = y ^ 2 / (2 * T) := by
          rw [div_pow, mul_pow, hTsq]
          field_simp
        simp only [Real.log_exp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, h1]
        field_simp
        ring
      rw [e, abs_neg, abs_mul, Nat.abs_cast]
      gcongr

end ExpFamily

section Perturbation

variable {C : Set (Measure ℝ)} {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀]

/-- [INC-P017, Lemma `lem:local`, case (b), proof of (c)] For independent variables `ζ_i` of law
`ν₀` and a bounded Borel `D` with `∫ D dν₀ = 0`, `P(∃ m ≤ T, |∑_{i < m} D(ζ_i)| ≥ κ T) → 0` for
every `κ > 0`. -/
lemma tendsto_measure_exists_le_abs_sum {D : ℝ → ℝ} (hD : Measurable D) {B : ℝ}
    (hB : ∀ z, |D z| ≤ B) (hD0 : ∫ z, D z ∂ν₀ = 0) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun T : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ ν₀)
      {ζ | ∃ m ≤ T, κ * T ≤ |∑ i ∈ Finset.range m, D (ζ i)|}) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set c : ℝ≥0 := (‖(B + 1) - -(B + 1)‖₊ / 2) ^ 2 with hc
  have hc0 : (0 : ℝ) < c := by
    have : (B + 1) - -(B + 1) ≠ 0 := by linarith
    rw [NNReal.coe_pos, hc]
    have := nnNorm_pos.2 this
    positivity
  have hsub : HasSubgaussianMGF D c ν₀ :=
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hD.aemeasurable
      (.of_forall fun z ↦ by
        have := abs_le.1 (hB z)
        exact ⟨by linarith [this.1], by linarith [this.2]⟩) hD0
  have hsub' : ∀ n : ℕ, HasSubgaussianMGF (fun ζ : ℕ → ℝ ↦ D (ζ n)) c
      (Measure.infinitePi fun _ : ℕ ↦ ν₀) := fun n ↦
    HasSubgaussianMGF.of_map (Y := fun ζ : ℕ → ℝ ↦ ζ n) (measurable_pi_apply n).aemeasurable
      (by rwa [Measure.infinitePi_map_eval])
  have hind : iIndepFun (fun (n : ℕ) (ζ : ℕ → ℝ) ↦ D (ζ n)) (Measure.infinitePi fun _ : ℕ ↦ ν₀) :=
    iIndepFun_infinitePi (X := fun _ ↦ D) fun _ ↦ hD
  have hlim : Tendsto (fun T : ℕ ↦ ENNReal.ofReal (2 * Real.exp (-(κ ^ 2 / (2 * c) * T)))) atTop
      (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
        (show 0 < κ ^ 2 / (2 * c) by positivity))).const_mul 2
    simpa using ENNReal.tendsto_ofReal h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  refine (measure_exists_le_abs_sum_le_of_iIndepFun hind hsub' (by positivity) T).trans
    (le_of_eq ?_)
  congr 3
  field_simp

/-- [INC-P017, Lemma `lem:local`, case (b) of Definition `def:regular`] Let `g` be a bounded Borel
function with `∫ g dν₀ = 0`, `I = ∫ g² dν₀ > 0` and `ṁ = ∫ (x - μ₀) g dν₀ > 0`. If the class
contains the bounded perturbations of `ν₀`, the densities `1 + y g / √(I T)` are a local family
around `ν₀`, in every direction, with the score `g / √I` and the constant `ṁ / √I`. -/
lemma isLocalFamily_perturbation (hν₀ : ν₀ ∈ C) (hint : Integrable id ν₀)
    (hC : ContainsPerturbations C ν₀) {g : ℝ → ℝ} (hg : Measurable g)
    (hgb : ∃ B : ℝ, ∀ x, |g x| ≤ B) (hg0 : ∫ x, g x ∂ν₀ = 0) (hI : 0 < ∫ x, g x ^ 2 ∂ν₀)
    (hm : 0 < ∫ x, (x - ∫ y, y ∂ν₀) * g x ∂ν₀) :
    IsLocalFamily C ν₀ Set.univ (fun z ↦ g z / √(∫ x, g x ^ 2 ∂ν₀))
      ((∫ x, (x - ∫ y, y ∂ν₀) * g x ∂ν₀) / √(∫ x, g x ^ 2 ∂ν₀))
      fun T y z ↦ 1 + y / √((∫ x, g x ^ 2 ∂ν₀) * T) * g z := by
  set I := ∫ x, g x ^ 2 ∂ν₀ with hI_def
  set mdot := ∫ x, (x - ∫ y, y ∂ν₀) * g x ∂ν₀ with hmdot
  have hsI : 0 < √I := Real.sqrt_pos.2 hI
  have hIsq : √I ^ 2 = I := Real.sq_sqrt hI.le
  obtain ⟨B, hB⟩ := id hgb
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hδ0 : ∀ y : ℝ, Tendsto (fun T : ℕ ↦ y / √(I * T)) atTop (𝓝 0) := fun y ↦ by
    simpa only [Real.sqrt_mul hI.le] using P001.tendsto_div_mul_sqrt_natCast y hsI
  -- the threshold after which `|y g / √(I T)| ≤ 1/2`
  have hbig : ∀ y : ℝ, ∀ᶠ T : ℕ in atTop, 4 * |y| ^ 2 * ((⨆ x, |g x|) / √I) ^ 2 ≤ (T : ℝ) :=
    fun y ↦ tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hhalf : ∀ {y : ℝ} {T : ℕ}, 4 * |y| ^ 2 * ((⨆ x, |g x|) / √I) ^ 2 ≤ (T : ℝ) →
      ∀ x, |y / √(I * T) * g x| ≤ 1 / 2 := fun hT ↦
    P001.abs_div_sqrt_mul_le_half hgb hI (Nat.cast_nonneg _) hT le_rfl
  have hpos : ∀ {y : ℝ} {T : ℕ}, 4 * |y| ^ 2 * ((⨆ x, |g x|) / √I) ^ 2 ≤ (T : ℝ) →
      ∀ x, 0 < 1 + y / √(I * T) * g x := fun hT x ↦ by
    linarith [(abs_le.1 (hhalf hT x)).1]
  refine ⟨inferInstance, hν₀, hint, .inl rfl, by fun_prop, ?_, ?_, ?_, div_pos hm hsI,
    fun y _ ↦ ?_, fun y _ ↦ ?_, fun y _ ↦ ?_, fun y _ δ hδ ↦ ?_⟩
  · rw [integral_div, hg0, zero_div]
  · simp_rw [div_pow, hIsq]
    rw [integral_div, ← hI_def, div_self hI.ne']
  · refine Integrable.of_bound (by fun_prop) ((B / √I) ^ 4) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_div, abs_of_pos hsI]
    gcongr
    exact hB z
  · obtain ⟨tg, htg, hmemC⟩ := hC g hg hgb hg0
    have h := (hδ0 y).abs
    rw [abs_zero] at h
    filter_upwards [hbig y, h.eventually (ge_mem_nhds htg)] with T hT hTg
    have hp : ∀ x, 0 ≤ 1 + y / √(I * T) * g x := fun x ↦ (hpos hT x).le
    refine ⟨by fun_prop, hp,
      P001.isProbabilityMeasure_withDensity_one_add_of_nonneg hg hgb hg0 hp, ?_, hmemC _ hTg⟩
    rw [localLaw, integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hp _)]
    refine hint.bdd_mul (c := 3 / 2) (by fun_prop) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hp x)]
    linarith [(abs_le.1 (hhalf hT x)).2]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hbig y, eventually_gt_atTop 0] with T hT hT0
    have hsT : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hT0)).ne'
    have hsI' := hsI.ne'
    rw [localLaw, P001.integral_id_withDensity_one_add hint hg hgb hg0 fun x ↦ (hpos hT x).le,
      add_sub_cancel_left, ← hmdot, Real.sqrt_mul hI.le]
    field_simp
  · refine ⟨y ^ 2, ?_⟩
    filter_upwards [hbig y, eventually_gt_atTop 0] with T hT hT0
    have hT0' : (0 : ℝ) < T := by exact_mod_cast hT0
    have hsq := P001.integral_one_add_mul_sq hg hgb hg0 (y / √(I * T))
    rw [← hI_def, div_pow, Real.sq_sqrt (by positivity)] at hsq
    have hint2 : Integrable (fun x ↦ (1 + y / √(I * T) * g x) ^ 2) ν₀ :=
      Integrable.of_integral_ne_zero (by rw [hsq]; positivity)
    simp_rw [← ENNReal.ofReal_pow (hpos hT _).le]
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 (.of_forall fun z ↦ by positivity), hsq]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp
  · -- (c) the logarithm to the second order, then the maximal inequality for `g² / I - 1`
    set κ := δ / (y ^ 2 + 1) with hκ
    have hgg : Integrable (fun x ↦ g x ^ 2) ν₀ :=
      Integrable.of_integral_ne_zero (by rw [← hI_def]; exact hI.ne')
    have hmax := tendsto_measure_exists_le_abs_sum (ν₀ := ν₀) (D := fun z ↦ g z ^ 2 / I - 1)
      (by fun_prop) (B := B ^ 2 / I + 1)
      (fun z ↦ by
        refine (abs_sub _ _).trans ?_
        rw [abs_one, abs_div, abs_pow, abs_of_pos hI]
        gcongr
        exact hB z)
      (by
        rw [integral_sub (hgg.div_const I) (integrable_const _), integral_div, ← hI_def,
          div_self hI.ne']
        simp)
      (show 0 < κ by positivity)
    have hq : ∀ᶠ T : ℕ in atTop,
        2 / 3 * (|y| ^ 3 * ((⨆ x, |g x|) / √I) ^ 3) / (1 * √(T : ℝ)) < δ / 2 :=
      (P001.tendsto_div_mul_sqrt_natCast _ one_pos).eventually (gt_mem_nhds (half_pos hδ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hbig y, hq, eventually_gt_atTop 0] with T hT hqT hT0
    have hT0' : (0 : ℝ) < T := by exact_mod_cast hT0
    have hsT : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.2 hT0').ne'
    refine measure_mono ?_
    rintro ζ ⟨m, hmT, ⟨i, -, hi⟩ | hmδ⟩
    · exact absurd hi (hpos hT (ζ i)).ne'
    refine ⟨m, hmT, ?_⟩
    have hrem := P001.sum_abs_log_one_add_sub_le hgb hI hT le_rfl ζ
    rw [one_mul] at hqT
    set u : ℕ → ℝ := fun i ↦ y / √(I * T) * g (ζ i) with hu
    have e : ∑ i ∈ Finset.range m, Real.log (1 + u i) -
        y / √T * ∑ i ∈ Finset.range m, g (ζ i) / √I + y ^ 2 * m / (2 * T) =
        ∑ i ∈ Finset.range m, (Real.log (1 + u i) - (u i - u i ^ 2 / 2)) -
          y ^ 2 / (2 * T) * ∑ i ∈ Finset.range m, (g (ζ i) ^ 2 / I - 1) := by
      have h1 : y / √T * ∑ i ∈ Finset.range m, g (ζ i) / √I = ∑ i ∈ Finset.range m, u i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hu]
        simp only
        rw [Real.sqrt_mul hI.le]
        field_simp
      have h2 : ∑ i ∈ Finset.range m, u i ^ 2 / 2 =
          y ^ 2 / (2 * T) * ∑ i ∈ Finset.range m, g (ζ i) ^ 2 / I := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hu]
        simp only
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
        field_simp
      rw [h1]
      simp only [Finset.sum_sub_distrib, h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
      ring
    have hR : |∑ i ∈ Finset.range m, (Real.log (1 + u i) - (u i - u i ^ 2 / 2))| < δ / 2 :=
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 hmT) fun _ _ _ ↦ abs_nonneg _)).trans_lt (hrem.trans_lt hqT)
    set S := ∑ i ∈ Finset.range m, (g (ζ i) ^ 2 / I - 1) with hS
    have hS2 : δ / 2 ≤ y ^ 2 / (2 * T) * |S| := by
      have h := hmδ.trans ((le_of_eq (congrArg abs e)).trans (abs_sub _ _))
      rw [abs_mul, abs_of_nonneg (show 0 ≤ y ^ 2 / (2 * (T : ℝ)) by positivity)] at h
      linarith
    have hS3 : δ * T ≤ y ^ 2 * |S| := by
      have h := mul_le_mul_of_nonneg_right hS2 (show 0 ≤ 2 * (T : ℝ) by positivity)
      have h' : y ^ 2 / (2 * T) * |S| * (2 * T) = y ^ 2 * |S| := by field_simp
      rw [h'] at h
      linarith
    rw [hκ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg S]

end Perturbation

/-- [INC-P017, Lemma `lem:local`] (version 2 of the paper) **Local instances.** Let `𝒞` be rich at
variance `σ̄²` and let `ε' > 0`. There is a local family in `𝒞` around a law `ν₀ ∈ 𝒞`
(`IsLocalFamily`: the conclusions (a), (b) and (c) of the lemma, with a constant `c > 0`) with
`c ≥ σ̄ - ε'`. -/
theorem local_family
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ} (hσ : 0 < σbar)
    (hC : Incognita.StochasticBandits.RegularR2 C σbar) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ (ν₀ : MeasureTheory.Measure ℝ) (D : Set ℝ) (s : ℝ → ℝ) (c : ℝ) (p : ℕ → ℝ → ℝ → ℝ),
      Incognita.StochasticBandits.IsLocalFamily C ν₀ D s c p ∧ σbar - ε' ≤ c := by
  -- `s₁ < σ₀ < σ̄` with `s₁ > 0` and `s₁ ≥ σ̄ - ε'`
  set s₁ := max (σbar - ε') (σbar / 4)
  set σ₀ := max (σbar - ε' / 2) (σbar / 2)
  have hs₁ : 0 < s₁ := lt_max_of_lt_right (by positivity)
  have hs₁σ : s₁ < σ₀ := max_lt_max (by linarith) (by linarith)
  obtain ⟨ν₀, hν₀, hprob, hint, hvar, hcase⟩ :=
    hC σ₀ (hs₁.trans hs₁σ) (max_lt (by linarith) (by linarith))
  have hlt : ENNReal.ofReal (s₁ ^ 2) < evariance id ν₀ :=
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (pow_lt_pow_left₀ hs₁σ hs₁.le two_ne_zero)).trans_le hvar
  rcases hcase with ⟨h0, β₀, hβ₀, hside⟩ | hpert
  · have hs2 : s₁ ^ 2 < iteratedDeriv 2 (cgf id ν₀) 0 := by
      rw [← P001.variance_id_eq_iteratedDeriv_two_cgf h0]
      rw [← (memLp_of_mem_interior_integrableExpSet h0 2 : MemLp id 2 ν₀).ofReal_variance_eq] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _)).1 hlt
    set σ := √(iteratedDeriv 2 (cgf id ν₀) 0) with hσdef
    have hsσ : s₁ < σ := (Real.lt_sqrt hs₁.le).2 hs2
    have hσ0 : 0 < σ := hs₁.trans hsσ
    have hσ2 : σ ^ 2 = iteratedDeriv 2 (cgf id ν₀) 0 :=
      Real.sq_sqrt ((sq_nonneg _).trans hs2.le)
    have hsmall : ∀ y : ℝ, ∀ᶠ T : ℕ in atTop, y / (σ * √(T : ℝ)) ∈ Set.Ioo (-β₀) β₀ := fun y ↦
      (P001.tendsto_div_mul_sqrt_natCast y hσ0).eventually
        (Ioo_mem_nhds (neg_lt_zero.2 hβ₀) hβ₀)
    have hc : σbar - ε' ≤ σ := (le_max_left _ _).trans hsσ.le
    rcases hside with h | h | h
    · refine ⟨ν₀, Set.univ, _, σ, _, isLocalFamily_expFamily hν₀ h0 hσ0 hσ2 (.inl rfl)
        fun y _ ↦ ?_, hc⟩
      filter_upwards [hsmall y] with T hT using h _ hT
    · refine ⟨ν₀, Set.Iic 0, _, σ, _, isLocalFamily_expFamily hν₀ h0 hσ0 hσ2 (.inr (.inr rfl))
        fun y hy ↦ ?_, hc⟩
      filter_upwards [hsmall y] with T hT using
        h _ ⟨hT.1, div_nonpos_of_nonpos_of_nonneg hy (by positivity)⟩
    · refine ⟨ν₀, Set.Ici 0, _, σ, _, isLocalFamily_expFamily hν₀ h0 hσ0 hσ2 (.inr (.inl rfl))
        fun y hy ↦ ?_, hc⟩
      filter_upwards [hsmall y] with T hT using h _ ⟨div_nonneg hy (by positivity), hT.2⟩
  · obtain ⟨g, hg, hgb, hg0, hI, hm, hlt'⟩ := P001.exists_perturbation hint hs₁ hlt
    exact ⟨ν₀, Set.univ, _, _, _, isLocalFamily_perturbation hν₀ hint hpert hg hgb hg0 hI hm,
      (le_max_left _ _).trans hlt'.le⟩

end Incognita.P017
