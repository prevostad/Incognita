/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.ProductMeasure

/-! # Local families of laws around a reference law

The objects of [INC-P017, Lemmas `lem:local` and `lem:transfer`]: around a law `ν₀` of a class `𝒞`,
laws `ν^{(T,y)} ∈ 𝒞` at distance `T^{-1/2}` of `ν₀`, whose means move by `c y / √T` and whose
log-likelihood ratios have a quadratic expansion of score `s`.

## Main definitions

* `localLaw ν₀ p T y`: the law `ν^{(T,y)} = p_{T,y} · ν₀`.
* `localInstance ν₀ p T h`: the instance `ν^{(T,h)} = (ν^{(T,h_k)})_k`.
* `IsLocalFamily C ν₀ D s c p`: the conclusion of `lem:local` for `(ν₀, D, s, c, p)`, which is the
  hypothesis of `lem:transfer`.

## Checks (AGENTS.md §6.4)

* `isLocalFamily_gaussian`: a witness, the Gaussian laws of variance `1`.
* `not_isLocalFamily_dirac`: an exclusion, a point mass has no local family.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal NNReal Topology

namespace Incognita.StochasticBandits

/-- The **local law** `ν^{(T,y)}` [INC-P017, Lemma `lem:local`]: the measure of density `p_{T,y}`
with respect to `ν₀`. -/
noncomputable def localLaw (ν₀ : Measure ℝ) (p : ℕ → ℝ → ℝ → ℝ) (T : ℕ) (y : ℝ) : Measure ℝ :=
  ν₀.withDensity fun z ↦ ENNReal.ofReal (p T y z)

/-- The **local instance** `ν^{(T,h)} = (ν^{(T,h_k)})_k` [INC-P017, before Lemma `lem:transfer`]:
the arm `k` has the law `localLaw ν₀ p T (h k)`. -/
noncomputable def localInstance {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν₀ : Measure ℝ) (p : ℕ → ℝ → ℝ → ℝ) (T : ℕ) (h : α → ℝ) :
    Kernel α ℝ :=
  Kernel.ofFunOfCountable fun k ↦ localLaw ν₀ p T (h k)

/-- **Local family** in the class `C` around the law `ν₀` [INC-P017, Lemma `lem:local`]: a set of
directions `D` (`ℝ`, `[0, ∞)` or `(-∞, 0]`), a score `s` that is centred with variance `1` and a
finite fourth moment under `ν₀`, a constant `c > 0`, and densities `p T y`, such that for each `y ∈
D`

* for `T` large, `ν^{(T,y)} = p_{T,y} · ν₀` is a probability of `C` with a finite mean;
* (a) its mean is `μ₀ + c y / √T + o(1/√T)`, where `μ₀` is the mean of `ν₀`;
* (b) `∫ p_{T,y}² dν₀ ≤ 1 + C_y / T` for `T` large;
* (c) for `ζ_0, ζ_1, …` independent of law `ν₀`, `max_{m ≤ T} |∑_{i < m} log p_{T,y}(ζ_i) -
  (y/√T) ∑_{i < m} s(ζ_i) + y² m / (2T)|` tends to `0` in probability.

In (c) the paper's `log 0` is `-∞` and Lean's is `0`: the event of the deviations contains the
sequences that meet a zero of the density before the round `m`. -/
structure IsLocalFamily (C : Set (Measure ℝ)) (ν₀ : Measure ℝ) (D : Set ℝ) (s : ℝ → ℝ) (c : ℝ)
    (p : ℕ → ℝ → ℝ → ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ν₀
  mem : ν₀ ∈ C
  integrable_id : Integrable id ν₀
  directions : D = Set.univ ∨ D = Set.Ici 0 ∨ D = Set.Iic 0
  measurable_score : Measurable s
  integral_score : ∫ z, s z ∂ν₀ = 0
  integral_score_sq : ∫ z, s z ^ 2 ∂ν₀ = 1
  integrable_score_pow : Integrable (fun z ↦ s z ^ 4) ν₀
  pos : 0 < c
  eventually_law : ∀ y ∈ D, ∀ᶠ T in atTop, Measurable (p T y) ∧ (∀ z, 0 ≤ p T y z) ∧
    IsProbabilityMeasure (localLaw ν₀ p T y) ∧ Integrable id (localLaw ν₀ p T y) ∧
      localLaw ν₀ p T y ∈ C
  tendsto_mean : ∀ y ∈ D,
    Tendsto (fun T : ℕ ↦ √T * (∫ z, z ∂localLaw ν₀ p T y - ∫ z, z ∂ν₀)) atTop (𝓝 (c * y))
  lintegral_sq_le : ∀ y ∈ D, ∃ B : ℝ, ∀ᶠ T : ℕ in atTop,
    ∫⁻ z, ENNReal.ofReal (p T y z) ^ 2 ∂ν₀ ≤ ENNReal.ofReal (1 + B / T)
  tendsto_logLikelihood : ∀ y ∈ D, ∀ δ > 0,
    Tendsto (fun T : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ ν₀)
      {ζ | ∃ m ≤ T, (∃ i < m, p T y (ζ i) = 0) ∨
        δ ≤ |∑ i ∈ Finset.range m, Real.log (p T y (ζ i)) -
          y / √T * ∑ i ∈ Finset.range m, s (ζ i) + y ^ 2 * m / (2 * T)|}) atTop (𝓝 0)

/-- **Exclusion**: a point mass has no local family, since no score has variance `1` under it. -/
lemma not_isLocalFamily_dirac (C : Set (Measure ℝ)) (a : ℝ) (D : Set ℝ) (s : ℝ → ℝ) (c : ℝ)
    (p : ℕ → ℝ → ℝ → ℝ) : ¬ IsLocalFamily C (Measure.dirac a) D s c p := fun h ↦ by
  have h0 := h.integral_score
  have h1 := h.integral_score_sq
  rw [integral_dirac] at h0 h1
  simp [h0] at h1

-- upstream: LMLExplore withDensity_ofReal_exp_gaussianReal
-- (in its `main`, not in the pinned version)
/-- **The likelihood ratio of two real Gaussian laws of the same variance** `v ≠ 0`: `𝒩(μ, v)` has
the density `y ↦ exp ((μ - m) (y - (m + μ) / 2) / v)` with respect to `𝒩(m, v)`. -/
lemma _root_.LMLExplore.withDensity_ofReal_exp_gaussianReal {v : ℝ≥0} (m μ : ℝ) (hv : v ≠ 0) :
    (gaussianReal m v).withDensity
      (fun y ↦ ENNReal.ofReal (Real.exp ((μ - m) * (y - (m + μ) / 2) / v))) = gaussianReal μ v := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF m v) (by fun_prop)]
  congr 1
  ext z
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  congr 3
  field_simp
  ring

/-- **Witness**: the Gaussian laws of variance `1` around `𝒩(0, 1)`, in every direction, with the
score `s(z) = z`, the constant `c = 1` and `ν^{(T,y)} = 𝒩(y/√T, 1)`. The difference in (c) is `0`.
-/
lemma isLocalFamily_gaussian {C : Set (Measure ℝ)}
    (hC : ∀ m ∈ Set.Icc (-1 : ℝ) 1, gaussianReal m 1 ∈ C) :
    IsLocalFamily C (gaussianReal 0 1) Set.univ id 1
      fun T y z ↦ Real.exp (y / √T * z - (y / √T) ^ 2 / 2) := by
  have hdens1 : ∀ m : ℝ, (gaussianReal 0 1).withDensity
      (fun z ↦ ENNReal.ofReal (Real.exp (m * z - m ^ 2 / 2))) = gaussianReal m 1 := fun m ↦ by
    rw [← LMLExplore.withDensity_ofReal_exp_gaussianReal 0 m one_ne_zero]
    congr with z
    congr 2
    simp
    ring
  have hlaw : ∀ T y, localLaw (gaussianReal 0 1)
      (fun T y z ↦ Real.exp (y / √T * z - (y / √T) ^ 2 / 2)) T y = gaussianReal (y / √T) 1 :=
    fun T y ↦ hdens1 _
  have hsqrt : Tendsto (fun T : ℕ ↦ √(T : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hint : ∀ m : ℝ, Integrable id (gaussianReal m 1) := fun m ↦
    (memLp_id_gaussianReal 1).integrable le_rfl
  refine ⟨inferInstance, hC 0 (by simp), hint 0, .inl rfl, measurable_id, by simp, ?_, ?_, one_pos,
    fun y _ ↦ ?_, fun y _ ↦ ?_, fun y _ ↦ ?_, fun y _ δ hδ ↦ ?_⟩
  · have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simpa using h
  · have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
    refine h.congr (.of_forall fun z ↦ ?_)
    simp [Even.pow_abs (show Even 4 by decide)]
  · have h0 : Tendsto (fun T : ℕ ↦ y / √(T : ℝ)) atTop (𝓝 0) := hsqrt.const_div_atTop y
    filter_upwards [h0 (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos)] with T hT
    rw [hlaw]
    exact ⟨by fun_prop, fun z ↦ (Real.exp_pos _).le, inferInstance, hint _, hC _ hT⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have : √(T : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hT)).ne'
    rw [hlaw, integral_id_gaussianReal, integral_id_gaussianReal]
    field_simp
    simp
  · refine ⟨y ^ 2 * Real.exp (y ^ 2), ?_⟩
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hsq : (y / √(T : ℝ)) ^ 2 = y ^ 2 / T := by rw [div_pow, Real.sq_sqrt (by linarith)]
    have hdens : ∀ z : ℝ, ENNReal.ofReal (Real.exp (y / √T * z - (y / √T) ^ 2 / 2)) ^ 2 =
        ENNReal.ofReal (Real.exp (y ^ 2 / T)) *
          ENNReal.ofReal (Real.exp (2 * (y / √T) * z - (2 * (y / √T)) ^ 2 / 2)) := fun z ↦ by
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 2
      rw [← hsq]
      push_cast
      ring
    simp_rw [hdens]
    rw [lintegral_const_mul _ (by fun_prop), ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, hdens1, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx0 : 0 ≤ y ^ 2 / T := by positivity
    have hx1 : y ^ 2 / T ≤ y ^ 2 := div_le_self (sq_nonneg y) hT'
    have h1 : 1 - y ^ 2 / T ≤ Real.exp (-(y ^ 2 / T)) := by
      linarith [Real.add_one_le_exp (-(y ^ 2 / (T : ℝ)))]
    have h2 : Real.exp (y ^ 2 / T) * Real.exp (-(y ^ 2 / T)) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : Real.exp (y ^ 2 / T) ≤ Real.exp (y ^ 2) := Real.exp_le_exp.2 hx1
    have h4 : y ^ 2 * Real.exp (y ^ 2) / T = y ^ 2 / T * Real.exp (y ^ 2) := by ring
    rw [h4]
    nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (y ^ 2 / T)).le,
      mul_le_mul_of_nonneg_left h3 hx0]
  · refine tendsto_const_nhds.congr fun T ↦ ?_
    refine (measure_mono_null (t := ∅) (fun ζ ↦ ?_) measure_empty).symm
    rintro ⟨m, -, ⟨i, -, hi⟩ | hm⟩
    · refine absurd ?_ (Real.exp_pos (y / √T * ζ i - (y / √T) ^ 2 / 2)).ne'
      exact hi
    · have : (y / √(T : ℝ)) ^ 2 = y ^ 2 / T := by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
      simp only [Real.log_exp, Finset.sum_sub_distrib, ← Finset.mul_sum, id, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, this] at hm
      ring_nf at hm
      simp at hm
      linarith

end Incognita.StochasticBandits
