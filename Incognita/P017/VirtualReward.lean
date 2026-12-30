/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.SmoothedSum
public import Incognita.StochasticBandits.FollowTheGame
public import LMLExplore.Probability.Distributions.Gaussian.Real
public import LMLExplore.Probability.Moments.KLChernoff
public import LMLExplore.Probability.Moments.SubGaussian.Bounded
public import Statlib.ForMathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Independence.DisjointBlocks
public import TauCeti.Probability.Moments.SubExponential

/-! # P017, `lem:virtual`: the law of a virtual reward

A virtual reward of a block of size `B` is the sum of the first `B` rewards plus a Gaussian noise,
whose variance is `B(δ + (σ̄² - ŝ²)₊)`, where `ŝ²` is the variance estimate `pairVariance` of the
block, computed on other rewards. Main statements:

* `virtual_domination`, [INC-P017, Lemma `lem:virtual`(i)]: away from the outliers, its law is at
  most `1 + C B^{-1/8}` times the Gaussian law of mean `Bμ` and variance `B(σ̄² + δ)`;
* `virtual_tail`, [INC-P017, Lemma `lem:virtual`(ii)]: the probability of the outliers.

Part (ii) is proved as in the paper. In part (i), the density of the sum plus the noise is bounded
at a fixed `ŝ²` (`exists_integral_gaussianPDFReal_sub_le`), then compared with the Gaussian density,
at the cost of a factor `e^{C B^{1/8} |ŝ² - s²|}`. This factor is averaged with an exponential
moment of `ŝ² - s²` (`integral_exp_abs_pairVariance_sub_le`); the paper uses Bernstein's inequality
and an event on which `ŝ²` is close to `s²`. This is for convenience: there is no event to handle.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset

open scoped NNReal ENNReal

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

namespace Incognita.P017

variable {a b σbar σp δ : ℝ} {ν : Measure ℝ} {c : ℝ≥0} {m : ℝ}

/-! ### The sum and the variance estimate -/

/-- The centred rewards of a block are sub-Gaussian. -/
private lemma hasSubgaussianMGF_eval_sub [IsProbabilityMeasure ν]
    (h : HasSubgaussianMGF (fun x ↦ x - m) c ν) (i : ℕ) :
    HasSubgaussianMGF (fun x : ℕ → ℝ ↦ x i - m) c (Measure.infinitePi fun _ ↦ ν) := by
  refine HasSubgaussianMGF.of_map (X := fun x ↦ x - m) (Y := fun x : ℕ → ℝ ↦ x i)
    (measurable_pi_apply i).aemeasurable ?_
  rwa [Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) i]

/-- The centred sum of the first `B` rewards of a block is sub-Gaussian. -/
private lemma hasSubgaussianMGF_sum_sub [IsProbabilityMeasure ν]
    (h : HasSubgaussianMGF (fun x ↦ x - m) c ν) (B : ℕ) :
    HasSubgaussianMGF (fun x : ℕ → ℝ ↦ ∑ i ∈ range B, (x i - m)) (B * c)
      (Measure.infinitePi fun _ ↦ ν) := by
  have := HasSubgaussianMGF.sum_of_iIndepFun (c := fun _ ↦ c) (s := range B)
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ x ↦ x - m) fun _ ↦ by fun_prop)
    fun i _ ↦ hasSubgaussianMGF_eval_sub h i
  simpa using this

/-- The factor of the variance of the noise of a virtual reward is between `δ` and `σ̄² + δ`. -/
private lemma noise_mem_Icc (σbar δ : ℝ) (B : ℕ) (x : ℕ → ℝ) :
    δ + max (σbar ^ 2 - pairVariance δ B x) 0 ∈ Set.Icc δ (σbar ^ 2 + δ) := by
  have h : 0 ≤ pairVariance δ B x := by unfold pairVariance; positivity
  refine ⟨by linarith [le_max_right (σbar ^ 2 - pairVariance δ B x) 0], ?_⟩
  have := max_le (show σbar ^ 2 - pairVariance δ B x ≤ σbar ^ 2 by linarith) (sq_nonneg σbar)
  linarith

private lemma measurable_pairVariance (δ : ℝ) (B : ℕ) : Measurable (pairVariance δ B) := by
  unfold pairVariance
  fun_prop

/-- The virtual reward, centred at `Bm`. -/
private lemma virtualReward_sub (σbar δ : ℝ) (B : ℕ) (x : ℕ → ℝ) (g m : ℝ) :
    virtualReward σbar δ B x g - B * m = ∑ i ∈ range B, (x i - m) +
      √(B * (δ + max (σbar ^ 2 - pairVariance δ B x) 0)) * g := by
  simp only [virtualReward, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  ring

/-! ### The tail of a virtual reward -/

/-- A centred virtual reward is sub-Gaussian. -/
lemma hasSubgaussianMGF_virtualReward_sub [IsProbabilityMeasure ν]
    (h : HasSubgaussianMGF (fun x ↦ x - m) c ν) (hδ : 0 < δ) (B : ℕ) :
    HasSubgaussianMGF (fun p : (ℕ → ℝ) × ℝ ↦ virtualReward σbar δ B p.1 p.2 - B * m)
      (B * (c + (σbar ^ 2 + δ).toNNReal)) (blockLaw ν) := by
  have hS := hasSubgaussianMGF_sum_sub h B
  have hτ : ((σbar ^ 2 + δ).toNNReal : ℝ) = σbar ^ 2 + δ := Real.coe_toNNReal _ (by positivity)
  have hm := (measurable_virtualReward σbar δ B).sub_const (B * m)
  refine HasSubgaussianMGF.of_lintegral_le hm.aemeasurable fun t ↦ ?_
  have hinner : ∀ x, ∫⁻ g, ENNReal.ofReal (exp (t * (virtualReward σbar δ B x g - B * m)))
      ∂(gaussianReal 0 1) ≤ ENNReal.ofReal (exp (B * (σbar ^ 2 + δ) * t ^ 2 / 2) *
        exp (t * ∑ i ∈ range B, (x i - m))) := by
    intro x
    obtain ⟨hv1, hv2⟩ := noise_mem_Icc σbar δ B x
    have e : ∀ g, ENNReal.ofReal (exp (t * (virtualReward σbar δ B x g - B * m))) =
        ENNReal.ofReal (exp (t * ∑ i ∈ range B, (x i - m))) * ENNReal.ofReal (exp
          (t * √(B * (δ + max (σbar ^ 2 - pairVariance δ B x) 0)) * g)) := fun g ↦ by
      rw [virtualReward_sub, mul_add, exp_add, ← mul_assoc, ENNReal.ofReal_mul (exp_pos _).le]
    simp_rw [e]
    rw [lintegral_const_mul _ (by fun_prop), LMLExplore.lintegral_ofReal_exp_mul_gaussianReal,
      ← ENNReal.ofReal_mul (exp_pos _).le, zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow,
      sq_sqrt (mul_nonneg B.cast_nonneg (hδ.le.trans hv1)), mul_comm]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (exp_pos _).le)
    rw [mul_comm (t ^ 2)]
    gcongr
  rw [blockLaw, lintegral_prod _ (hm.const_mul t).exp.ennreal_ofReal.aemeasurable]
  refine (lintegral_mono hinner).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal ((hS.integrable_exp_mul t).const_mul _)
    (ae_of_all _ fun _ ↦ by positivity), integral_const_mul]
  refine ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left (hS.mgf_le t) (exp_pos _).le).trans_eq ?_)
  rw [← exp_add]
  push_cast
  rw [hτ]
  ring_nf

/-- [INC-P017, Lemma `lem:virtual`(ii)] The tail of a virtual reward: the frozen statement
`Incognita.Statements.P017.virtual_tail`. The virtual reward is sub-Gaussian with variance proxy
`B(σ_p² + σ̄² + δ)`, by integration of the noise first. -/
theorem virtual_tail
    {a b σbar σp δ : ℝ} (hσ : 0 < σbar) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ ν ∈ Incognita.StochasticBandits.subGaussClass a b σbar σp,
      ∀ B : ℕ, 1 ≤ B →
        Incognita.StochasticBandits.LimitGame.virtualLaw ν σbar δ B
            {z | (B : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) < |z - B * ∫ x, x ∂ν|} ≤
          ENNReal.ofReal (2 * Real.exp (-c * (B : ℝ) ^ (1 / 8 : ℝ))) := by
  have hδ0 := hδ.1
  refine ⟨(2 * (σp ^ 2 + (σbar ^ 2 + δ)))⁻¹, by positivity, ?_⟩
  rintro ν ⟨hνP, -, -, hsub⟩ B hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have h := hasSubgaussianMGF_virtualReward_sub (σbar := σbar) hsub hδ0 B
  set m := ∫ x, x ∂ν
  set y := (B : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) with hy
  have hy0 : 0 ≤ y := by positivity
  have hexp : -y ^ 2 / (2 * ((B * ((σp ^ 2).toNNReal + (σbar ^ 2 + δ).toNNReal) : ℝ≥0) : ℝ)) =
      -(2 * (σp ^ 2 + (σbar ^ 2 + δ)))⁻¹ * (B : ℝ) ^ (1 / 8 : ℝ) := by
    have e : y ^ 2 = B * (B : ℝ) ^ (1 / 8 : ℝ) := by
      rw [hy, ← rpow_natCast, ← rpow_mul hB0.le, ← rpow_one_add' hB0.le (by norm_num)]
      norm_num
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (by positivity), e]
    field_simp
  have h1 := LMLExplore.measureReal_le_abs_sum_le_of_iIndepFun (s := {()})
    iIndepFun.of_subsingleton (fun _ _ ↦ h) hy0
  simp only [sum_singleton] at h1
  rw [hexp] at h1
  rw [virtualLaw, Measure.map_apply (measurable_virtualReward σbar δ B)
    (measurableSet_lt (by fun_prop) (by fun_prop)), ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal ((measureReal_mono fun _ hp ↦ (Set.mem_ofPred.1 hp).le).trans h1)

/-! ### The variance estimate -/

private lemma measurable_blockSigma_eval {T : Set ℕ} {i : ℕ} (hi : i ∈ T) :
    Measurable[TauCeti.Probability.blockSigma (fun i (x : ℕ → ℝ) ↦ x i) T] fun x ↦ x i :=
  TauCeti.Probability.measurable_blockSigma_of_mem (Z := fun i (x : ℕ → ℝ) ↦ x i) hi

/-- A function of the rewards before the reward `N` is independent of a function of the others. -/
private lemma indepFun_of_blocks (ν : Measure ℝ) [IsProbabilityMeasure ν] (N : ℕ) {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {U : (ℕ → ℝ) → α} {V : (ℕ → ℝ) → β}
    (hU : Measurable[TauCeti.Probability.blockSigma (fun i (x : ℕ → ℝ) ↦ x i) (Set.Iio N)] U)
    (hV : Measurable[TauCeti.Probability.blockSigma (fun i (x : ℕ → ℝ) ↦ x i) (Set.Ici N)] V) :
    U ⟂ᵢ[Measure.infinitePi fun _ ↦ ν] V :=
  TauCeti.Probability.indepFun_of_measurable_blockSigma
    ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ x ↦ x) fun _ ↦ measurable_id).precomp
      Subtype.val_injective) (fun i _ ↦ measurable_pi_apply i)
    (Set.disjoint_left.2 fun _ h1 h2 ↦ (Set.mem_Iio.1 h1).not_ge h2) hU hV

/-- The differences of the pairs of rewards used by the variance estimate are independent. -/
private lemma iIndepFun_pairs (ν : Measure ℝ) [IsProbabilityMeasure ν] (B : ℕ) :
    iIndepFun (fun j (x : ℕ → ℝ) ↦ x (B + 2 * j) - x (B + 2 * j + 1))
      (Measure.infinitePi fun _ ↦ ν) := by
  refine (iIndepFun_nat_iff_forall_indepFun fun _ ↦ Measurable.aemeasurable (by fun_prop)).2
    fun n ↦ (indepFun_of_blocks ν (B + 2 * (n + 1)) ?_ ?_).symm
  · refine @measurable_pi_iff _ _ _ (_) _ _ |>.2 fun i ↦ ?_
    have := mem_Iic.1 i.property
    exact (measurable_blockSigma_eval (Set.mem_Iio.2 (by omega))).sub
      (measurable_blockSigma_eval (Set.mem_Iio.2 (by omega)))
  · exact (measurable_blockSigma_eval (Set.mem_Ici.2 (by omega))).sub
      (measurable_blockSigma_eval (Set.mem_Ici.2 (by omega)))

/-- **The square of a sub-Gaussian variable has an exponential moment**:
`E e^{X²/(4c)} ≤ √2 ≤ 2`. The exponential is written as the moment generating function of a
standard Gaussian variable at `X/√(2c)`. -/
lemma integral_exp_sq_div_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X) (hc : 0 < c)
    (h : HasSubgaussianMGF X c P) :
    Integrable (fun ω ↦ exp (X ω ^ 2 / (4 * c))) P ∧ ∫ ω, exp (X ω ^ 2 / (4 * c)) ∂P ≤ 2 := by
  have hc0 : (0 : ℝ) < c := hc
  set r := (√(2 * c))⁻¹ with hr
  have hr2 : r ^ 2 = (2 * (c : ℝ))⁻¹ := by rw [hr, inv_pow, sq_sqrt (by positivity)]
  have h1 : ∀ ω, ENNReal.ofReal (exp (X ω ^ 2 / (4 * c))) =
      ∫⁻ g, ENNReal.ofReal (exp (r * X ω * g)) ∂(gaussianReal 0 1) := by
    intro ω
    rw [LMLExplore.lintegral_ofReal_exp_mul_gaussianReal, mul_pow, hr2]
    congr 2
    simp only [zero_mul, zero_add, NNReal.coe_one]
    field_simp
    ring
  have h2 : ∀ g : ℝ, ∫⁻ ω, ENNReal.ofReal (exp (r * X ω * g)) ∂P ≤
      ENNReal.ofReal (exp (g ^ 2 / 4)) := by
    intro g
    simp_rw [mul_right_comm r]
    rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable_exp_mul _)
      (ae_of_all _ fun _ ↦ (exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ((h.mgf_le (r * g)).trans_eq ?_)
    rw [mul_pow, hr2]
    field_simp
    norm_num
  have h3 : ∫⁻ g, ENNReal.ofReal (exp (g ^ 2 / 4)) ∂(gaussianReal 0 1) ≤ 2 := by
    have hi := (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 4⁻¹ 1).2
      (by norm_num)
    have hm := TauCeti.Probability.mgf_mul_sq_gaussianReal (t := 1) (w := 4⁻¹) (by norm_num)
    simp only [integrableExpSet, Set.mem_ofPred_eq, mgf, one_mul, inv_mul_eq_div] at hi hm
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (exp_pos _).le), hm,
      ENNReal.ofReal_le_ofNat]
    calc (1 - 2 * 1 / 4 : ℝ) ^ (-1 / 2 : ℝ) ≤ (1 - 2 * 1 / 4 : ℝ) ^ (-1 : ℝ) :=
          rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by norm_num [rpow_neg_one]
  have h4 : ∫⁻ ω, ENNReal.ofReal (exp (X ω ^ 2 / (4 * c))) ∂P ≤ 2 := by
    simp_rw [h1]
    rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
    exact (lintegral_mono h2).trans h3
  have h5 : Integrable (fun ω ↦ exp (X ω ^ 2 / (4 * c))) P := by
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (exp_pos _).le)]
    exact h4.trans_lt (by simp)
  refine ⟨h5, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h5 (ae_of_all _ fun _ ↦ (exp_pos _).le)] at h4
  rwa [ENNReal.ofReal_le_ofNat] at h4

/-- **An exponential moment of the error of the variance estimate**, at a scale of order `√B`:
`E e^{κ|ŝ² - s²|} ≤ 2e⁶` for `κ = √(δB)/(8c)`, where `c` is the variance proxy of the rewards. -/
private lemma integral_exp_abs_pairVariance_sub_le [IsProbabilityMeasure ν] (hc : 0 < c)
    (h : HasSubgaussianMGF (fun x ↦ x - m) c ν) (hδ : 0 < δ) {B : ℕ} (hB : 1 ≤ B) :
    Integrable (fun x ↦ exp (√(δ * B) / (8 * c) *
      |pairVariance δ B x - ∫ y, (y - m) ^ 2 ∂ν|)) (Measure.infinitePi fun _ ↦ ν) ∧
    ∫ x, exp (√(δ * B) / (8 * c) * |pairVariance δ B x - ∫ y, (y - m) ^ 2 ∂ν|)
      ∂(Measure.infinitePi fun _ ↦ ν) ≤ 2 * exp 6 := by
  have hc0 : (0 : ℝ) < c := hc
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  set P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ ν with hP
  set s := ∫ y, (y - m) ^ 2 ∂ν with hs
  set κ := √(δ * B) / (8 * c) with hκ
  set n := ⌈δ * B⌉₊ with hn
  have hn1 : (1 : ℝ) ≤ n := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hn2 : δ * B ≤ n := Nat.le_ceil _
  set D : ℕ → (ℕ → ℝ) → ℝ := fun j x ↦ x (B + 2 * j) - x (B + 2 * j + 1) with hD
  have hDm : ∀ j, Measurable (D j) := fun j ↦ by fun_prop
  have hev : ∀ i, HasSubgaussianMGF (fun x : ℕ → ℝ ↦ x i - m) c P :=
    hasSubgaussianMGF_eval_sub h
  have hind : ∀ {i j : ℕ}, i ≠ j → (fun x : ℕ → ℝ ↦ x i - m) ⟂ᵢ[P] (fun x ↦ x j - m) :=
    fun hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ x ↦ x - m)
      fun _ ↦ by fun_prop).indepFun hij
  have hDs : ∀ j, HasSubgaussianMGF (D j) (c + c) P := fun j ↦
    ((hev (B + 2 * j)).sub_of_indepFun (hev (B + 2 * j + 1)) (hind (by omega))).congr
      (ae_of_all _ fun x ↦ by simp [hD])
  have hvar : ∀ i, Var[fun x : ℕ → ℝ ↦ x i - m; P] = s := fun i ↦ by
    rw [variance_of_integral_eq_zero (hev i).aemeasurable
      ((hev i).hasSubexponentialMGF 0).integral_eq_zero]
    exact integral_comp_eval_infinitePi (μ := fun _ : ℕ ↦ ν) (f := fun y ↦ (y - m) ^ 2)
      (Measurable.aestronglyMeasurable (by fun_prop))
  have hD2 : ∀ j, ∫ x, D j x ^ 2 ∂P = 2 * s := by
    intro j
    have h1 := hev (B + 2 * j)
    have h2 := hev (B + 2 * j + 1)
    have e : D j = fun x ↦ (x (B + 2 * j) - m) - (x (B + 2 * j + 1) - m) := by
      funext x
      simp [hD]
    rw [← variance_of_integral_eq_zero (hDm j).aemeasurable
      ((hDs j).hasSubexponentialMGF 0).integral_eq_zero, e, variance_fun_sub (h1.memLp 2)
      (h2.memLp 2), (hind (by omega)).covariance_eq_zero (h1.memLp 2) (h2.memLp 2), hvar, hvar]
    ring
  -- One square, at the parameters `θ = ± κ / (2n)`.
  have hone : ∀ {θ : ℝ}, 8 * c * |θ| ≤ 1 / 2 → ∀ j,
      Integrable (fun x ↦ exp (θ * (D j x ^ 2 - 2 * s))) P ∧
      mgf (fun x ↦ D j x ^ 2 - 2 * s) P θ ≤ exp (24 * (8 * c) ^ 2 * θ ^ 2) := by
    intro θ hθ j
    obtain ⟨h1, h2⟩ := integral_exp_sq_div_le (hDm j) (by positivity) (hDs j)
    have e : (4 * ((c + c : ℝ≥0) : ℝ)) = 8 * c := by push_cast; ring
    rw [e] at h1 h2
    have := TauCeti.mgf_sub_integral_le_of_nonneg_exp_le_two
      (Y := fun x ↦ D j x ^ 2) ((hDm j).pow_const 2).aemeasurable
      (ae_of_all _ fun x ↦ sq_nonneg _) (by positivity) h1 h2 hθ
    simpa only [hD2] using this
  have hsum : ∀ {θ : ℝ}, 8 * c * |θ| ≤ 1 / 2 →
      Integrable (fun x ↦ exp (θ * ∑ j ∈ range n, (D j x ^ 2 - 2 * s))) P ∧
      ∫ x, exp (θ * ∑ j ∈ range n, (D j x ^ 2 - 2 * s)) ∂P ≤
        exp (n * (24 * (8 * c) ^ 2 * θ ^ 2)) := by
    intro θ hθ
    have hi : iIndepFun (fun j x ↦ D j x ^ 2 - 2 * s) P :=
      (iIndepFun_pairs ν B).comp (fun _ y ↦ y ^ 2 - 2 * s) fun _ ↦ by fun_prop
    have hm' : ∀ j ∈ range n, AEMeasurable (fun x ↦ D j x ^ 2 - 2 * s) P :=
      fun j _ ↦ Measurable.aemeasurable (by fun_prop)
    refine ⟨hi.integrable_exp_mul_sum_of_aemeasurable hm' fun j _ ↦ (hone hθ j).1,
      (hi.mgf_sum_le_exp_sum hm' fun j _ ↦ (hone hθ j).2).trans_eq ?_⟩
    rw [sum_const, card_range, nsmul_eq_mul]
  have hκ0 : 0 ≤ κ := by positivity
  set θ := κ / (2 * n) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hsqn : √(δ * B) ≤ n := by
    refine (sqrt_le_left (by positivity)).2 ?_
    nlinarith
  have hθ1 : 8 * c * |θ| ≤ 1 / 2 := by
    rw [abs_of_nonneg hθ0, hθ, hκ, show 8 * (c : ℝ) * (√(δ * B) / (8 * c) / (2 * n)) =
      √(δ * B) / n / 2 by field_simp]
    have := (div_le_one (by positivity : (0 : ℝ) < n)).2 hsqn
    linarith
  have hθ2 : n * (24 * (8 * c) ^ 2 * θ ^ 2) ≤ 6 := by
    have e : n * (24 * (8 * c) ^ 2 * θ ^ 2) = 6 * (δ * B / n) := by
      rw [hθ, hκ, div_pow, div_pow, sq_sqrt (by positivity)]
      field_simp
      ring
    rw [e]
    have := (div_le_one (by positivity : (0 : ℝ) < n)).2 hn2
    linarith
  have hW : ∀ x, κ * (pairVariance δ B x - s) = θ * ∑ j ∈ range n, (D j x ^ 2 - 2 * s) := by
    intro x
    simp only [pairVariance, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hθ, hD, ← hn]
    field_simp
  obtain ⟨p1, p2⟩ := hsum hθ1
  obtain ⟨q1, q2⟩ := hsum (θ := -θ) (by rwa [abs_neg])
  have hle : ∀ x, exp (κ * |pairVariance δ B x - s|) ≤
      exp (θ * ∑ j ∈ range n, (D j x ^ 2 - 2 * s)) +
        exp (-θ * ∑ j ∈ range n, (D j x ^ 2 - 2 * s)) := by
    intro x
    have := exp_abs_le (κ * (pairVariance δ B x - s))
    rwa [abs_mul, abs_of_nonneg hκ0, hW, ← neg_mul] at this
  have hI : Integrable (fun x ↦ exp (κ * |pairVariance δ B x - s|)) P := by
    refine integrable_exp_mul_abs ?_ ?_
    · simpa only [hW] using p1
    · simpa only [neg_mul, hW] using q1
  refine ⟨hI, (integral_mono hI (p1.add q1) hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add p1 q1]
  rw [neg_sq] at q2
  linarith [exp_le_exp.2 hθ2]

/-! ### The density of a virtual reward -/

/-- The complex moment generating function of the sum of the first `B` rewards. -/
private lemma complexMGF_sum_sub (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℝ) (B : ℕ)
    (z : ℂ) :
    complexMGF (fun x : ℕ → ℝ ↦ ∑ i ∈ range B, (x i - m)) (Measure.infinitePi fun _ ↦ ν) z =
      complexMGF (fun y ↦ y - m) ν z ^ B := by
  have hi := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ x ↦ x)
    fun _ ↦ measurable_id).precomp (Fin.val_injective (n := B))
  have h := hi.integral_fun_prod_comp (f := fun _ y ↦ Complex.exp (z * ((y - m : ℝ) : ℂ)))
    (fun i ↦ (measurable_pi_apply _).aemeasurable)
    (fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
  have h1 := fun i : ℕ ↦ integral_comp_eval_infinitePi (μ := fun _ : ℕ ↦ ν) (i := i)
    (f := fun y ↦ Complex.exp (z * ((y - m : ℝ) : ℂ)))
    (Measurable.aestronglyMeasurable (by fun_prop))
  simp only [h1, prod_const, card_univ, Fintype.card_fin] at h
  rw [complexMGF, complexMGF, ← h]
  congr 1
  funext x
  rw [← Complex.exp_sum, ← mul_sum, ← Complex.ofReal_sum,
    Fin.sum_univ_eq_sum_range (fun i ↦ x i - m) B]

/-- The sum of the first `B` rewards of a block is independent of its variance estimate. -/
private lemma indepFun_sum_pairVariance (ν : Measure ℝ) [IsProbabilityMeasure ν] (m δ : ℝ)
    (B : ℕ) :
    (fun x : ℕ → ℝ ↦ ∑ i ∈ range B, (x i - m)) ⟂ᵢ[Measure.infinitePi fun _ ↦ ν]
      pairVariance δ B := by
  refine indepFun_of_blocks ν B ?_ ?_
  · exact Finset.measurable_fun_sum _ fun i hi ↦
      (measurable_blockSigma_eval (Set.mem_Iio.2 (mem_range.1 hi))).sub_const m
  · refine ((Finset.measurable_fun_sum _ fun j _ ↦ Measurable.pow_const (.sub ?_ ?_) 2).div_const
      _).div_const _ <;> exact measurable_blockSigma_eval (Set.mem_Ici.2 (by omega))

private lemma abs_tilt_le {q τ u : ℝ} (hq : 0 < q) (hτ : 0 < τ) (hu : |u| ≤ 3 * q ^ 9) :
    |u / (q ^ 16 * τ)| ≤ 3 / (q ^ 7 * τ) := by
  rw [abs_div, abs_of_pos (by positivity : 0 < q ^ 16 * τ), div_le_div_iff₀ (by positivity)
    (by positivity)]
  calc |u| * (q ^ 7 * τ) ≤ 3 * q ^ 9 * (q ^ 7 * τ) := by gcongr
    _ = _ := by ring

/-- **The comparison of the bound of `exists_integral_gaussianPDFReal_sub_le` with the density of
`𝒩(0, Bτ)`** at a point `u` with `|u| ≤ 3 B^{9/16}`, for the tilt `l = u/(Bτ)` and `B = q¹⁶`: the
variance `v + s` of the smoothed sum may differ from `τ` by `ε`. -/
private lemma exists_tilted_bound_le {K δ τ : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ q v s u l ε : ℝ, 1 ≤ q → δ ≤ v → 0 ≤ s → |v + s - τ| ≤ ε →
      |u| ≤ 3 * q ^ 9 → l = u / (q ^ 16 * τ) →
      exp (q ^ 16 * (v + s) * l ^ 2 / 2 - l * u + K * (q ^ 16 * |l| ^ 3)) *
          ((√(2 * π))⁻¹ * (q ^ 8)⁻¹ * ((√(v + s))⁻¹ + K * (q ^ 16 * |l| ^ 3 + (q ^ 8)⁻¹))) ≤
        (√(2 * π))⁻¹ * (q ^ 8)⁻¹ * (√τ)⁻¹ * exp (-u ^ 2 / (2 * (q ^ 16 * τ))) *
          (exp (C₁ * (q ^ 2)⁻¹) * exp (C₂ * q ^ 2 * ε)) := by
  refine ⟨K * (27 / τ ^ 3) + √τ * (K * (27 / τ ^ 3 + 1)), 9 / (2 * τ ^ 2) + 1 / δ,
    by positivity, by positivity, ?_⟩
  intro q v s u l ε hq hv hs hε hu hl
  have hq0 : 0 < q := by linarith
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hε
  have hvs : 0 < v + s := by linarith
  have hl1 : |l| ≤ 3 / (q ^ 7 * τ) := hl ▸ abs_tilt_le hq0 hτ hu
  have hl3 : q ^ 16 * |l| ^ 3 ≤ 27 / τ ^ 3 * (q ^ 2)⁻¹ := by
    calc q ^ 16 * |l| ^ 3 ≤ q ^ 16 * (3 / (q ^ 7 * τ)) ^ 3 := by gcongr
      _ = 27 / τ ^ 3 * (q ^ 5)⁻¹ := by field_simp; norm_num
      _ ≤ _ := by gcongr; norm_num
  have hl2 : q ^ 16 * l ^ 2 ≤ 9 / τ ^ 2 * q ^ 2 := by
    calc q ^ 16 * l ^ 2 = q ^ 16 * |l| ^ 2 := by rw [sq_abs]
      _ ≤ q ^ 16 * (3 / (q ^ 7 * τ)) ^ 2 := by gcongr
      _ = _ := by field_simp; norm_num
  have h8 : (q ^ 8)⁻¹ ≤ (q ^ 2)⁻¹ := by gcongr; norm_num
  have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
  -- The exponent.
  have hexp : q ^ 16 * (v + s) * l ^ 2 / 2 - l * u + K * (q ^ 16 * |l| ^ 3) ≤
      -u ^ 2 / (2 * (q ^ 16 * τ)) +
        (K * (27 / τ ^ 3) * (q ^ 2)⁻¹ + 9 / (2 * τ ^ 2) * q ^ 2 * ε) := by
    have e : q ^ 16 * (v + s) * l ^ 2 / 2 - l * u =
        -u ^ 2 / (2 * (q ^ 16 * τ)) + q ^ 16 * l ^ 2 * (v + s - τ) / 2 := by
      rw [hl]; field_simp; ring
    have e1 : q ^ 16 * l ^ 2 * (v + s - τ) ≤ 9 / τ ^ 2 * q ^ 2 * ε :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hε) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hl2 hε0)
    have e2 := mul_le_mul_of_nonneg_left hl3 hK.le
    have e3 : 9 / (2 * τ ^ 2) * q ^ 2 * ε = 9 / τ ^ 2 * q ^ 2 * ε / 2 := by ring
    rw [e, e3]
    linarith
  -- The other factor.
  have hsq : (√(v + s))⁻¹ ≤ (√τ)⁻¹ * (1 + ε / δ) := by
    have h1 : √τ ≤ √(v + s) * (1 + ε / δ) := by
      refine (sqrt_le_left (by positivity)).2 ?_
      rw [mul_pow, sq_sqrt hvs.le]
      have h2 : ε ≤ (v + s) * (ε / δ) := by
        calc ε = δ * (ε / δ) := by field_simp
          _ ≤ _ := by gcongr; linarith
      have h3 : 0 ≤ ε / δ := by positivity
      nlinarith [(abs_le.1 hε).1, mul_nonneg hvs.le (mul_nonneg h3 h3)]
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact h1
  have hfac : (√(v + s))⁻¹ + K * (q ^ 16 * |l| ^ 3 + (q ^ 8)⁻¹) ≤
      (√τ)⁻¹ * exp (√τ * (K * (27 / τ ^ 3 + 1)) * (q ^ 2)⁻¹ + 1 / δ * q ^ 2 * ε) := by
    have h1 : K * (q ^ 16 * |l| ^ 3 + (q ^ 8)⁻¹) ≤ K * ((27 / τ ^ 3 + 1) * (q ^ 2)⁻¹) := by
      gcongr
      linarith
    have h2 : ε / δ ≤ 1 / δ * q ^ 2 * ε := by
      calc ε / δ = 1 / δ * 1 * ε := by ring
        _ ≤ _ := by gcongr
    have h3 := add_one_le_exp (√τ * (K * (27 / τ ^ 3 + 1)) * (q ^ 2)⁻¹ + 1 / δ * q ^ 2 * ε)
    calc _ ≤ (√τ)⁻¹ * (1 + ε / δ) + K * ((27 / τ ^ 3 + 1) * (q ^ 2)⁻¹) := add_le_add hsq h1
      _ = (√τ)⁻¹ * (√τ * (K * (27 / τ ^ 3 + 1)) * (q ^ 2)⁻¹ + ε / δ + 1) := by
        have : √τ ≠ 0 := by positivity
        field_simp
        ring
      _ ≤ _ := by gcongr; linarith
  calc _ ≤ exp (-u ^ 2 / (2 * (q ^ 16 * τ)) +
        (K * (27 / τ ^ 3) * (q ^ 2)⁻¹ + 9 / (2 * τ ^ 2) * q ^ 2 * ε)) *
        ((√(2 * π))⁻¹ * (q ^ 8)⁻¹ * ((√τ)⁻¹ *
          exp (√τ * (K * (27 / τ ^ 3 + 1)) * (q ^ 2)⁻¹ + 1 / δ * q ^ 2 * ε))) := by
        gcongr
    _ = (√(2 * π))⁻¹ * (q ^ 8)⁻¹ * (√τ)⁻¹ * (exp (-u ^ 2 / (2 * (q ^ 16 * τ)) +
        (K * (27 / τ ^ 3) * (q ^ 2)⁻¹ + 9 / (2 * τ ^ 2) * q ^ 2 * ε)) *
          exp (√τ * (K * (27 / τ ^ 3 + 1)) * (q ^ 2)⁻¹ + 1 / δ * q ^ 2 * ε)) := by ring
    _ = _ := by
        rw [← exp_add, ← exp_add, mul_assoc (_ * _) (exp _) (exp _), ← exp_add]
        ring_nf

private lemma exp_mul_le_one_add {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (x : ℝ) :
    exp (t * x) ≤ 1 + t * exp x := by
  linarith [mul_comm t x ▸ LMLExplore.exp_mul_le_one_sub_add_mul_exp ⟨h0, h1⟩ x]

private lemma gaussianPDFReal_mul_toNNReal {B w : ℝ} (hB : 0 ≤ B) (hw : 0 ≤ w) (x : ℝ) :
    gaussianPDFReal 0 (B * w).toNNReal x =
      (√(2 * π))⁻¹ * (√B)⁻¹ * (√w)⁻¹ * exp (-x ^ 2 / (2 * (B * w))) := by
  rw [gaussianPDFReal, Real.coe_toNNReal _ (by positivity), sub_zero, sqrt_mul (by positivity),
    sqrt_mul hB, mul_inv, mul_inv]
  ring

/-- **The blocks of bounded size**: if `B = q¹⁶` with `q² ≤ C`, the density of `𝒩(0, Bv)`, `v ≥ δ`,
is at most a constant times the density of `𝒩(0, Bτ)` at a point `u` with `|u| ≤ 3 B^{9/16}`. -/
private lemma gaussianPDFReal_le_mul {q δ τ C v u : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hq : 0 < q)
    (hC : q ^ 2 ≤ C) (hv : δ ≤ v) (hu : |u| ≤ 3 * q ^ 9) (y : ℝ) :
    gaussianPDFReal 0 (q ^ 16 * v).toNNReal y ≤
      √τ * (√δ)⁻¹ * exp (9 * C / (2 * τ)) * gaussianPDFReal 0 (q ^ 16 * τ).toNNReal u := by
  refine (TauCeti.Probability.gaussianPDFReal_le_self _ _ _).trans ?_
  rw [gaussianPDFReal_mul_toNNReal (by positivity) (hδ.le.trans hv),
    gaussianPDFReal_mul_toNNReal (by positivity) hτ.le]
  have h2 : exp (-0 ^ 2 / (2 * (q ^ 16 * v))) ≤
      exp (9 * C / (2 * τ)) * exp (-u ^ 2 / (2 * (q ^ 16 * τ))) := by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have h4 : u ^ 2 / (2 * (q ^ 16 * τ)) ≤ 9 * C / (2 * τ) := by
      calc _ = |u| ^ 2 / (2 * (q ^ 16 * τ)) := by rw [sq_abs]
        _ ≤ (3 * q ^ 9) ^ 2 / (2 * (q ^ 16 * τ)) := by gcongr
        _ = 9 * q ^ 2 / (2 * τ) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    rw [neg_div, neg_div, zero_pow two_ne_zero, zero_div, neg_zero]
    linarith
  calc _ ≤ (√(2 * π))⁻¹ * (√(q ^ 16))⁻¹ * (√δ)⁻¹ *
        (exp (9 * C / (2 * τ)) * exp (-u ^ 2 / (2 * (q ^ 16 * τ)))) := by gcongr
    _ = _ := by
      have : √τ ≠ 0 := by positivity
      field_simp

/-- **The density of a virtual reward** at a distance at most `3 B^{9/16}` of its mean: it is at
most `1 + C B^{-1/8}` times the density of `𝒩(0, B(σ̄² + δ))`. -/
private lemma exists_lintegral_gaussianPDFReal_le (hσ : 0 < σbar) (hδ : 0 < δ) (c : ℝ≥0)
    (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (m : ℝ),
      HasSubgaussianMGF (fun y ↦ y - m) c ν → ∫ y, (y - m) ^ 2 ∂ν ≤ σbar ^ 2 →
      ∀ B : ℕ, 1 ≤ B → ∀ u : ℝ, |u| ≤ 3 * (B : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) →
      ∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0
          (B * (δ + max (σbar ^ 2 - pairVariance δ B x) 0)).toNNReal
          (u - ∑ i ∈ range B, (x i - m))) ∂(Measure.infinitePi fun _ ↦ ν) ≤
        ENNReal.ofReal ((1 + C * (B : ℝ) ^ (-(1 / 8) : ℝ)) *
          gaussianPDFReal 0 (B * (σbar ^ 2 + δ)).toNNReal u) := by
  have hc0 : (0 : ℝ) < c := hc
  set τ := σbar ^ 2 + δ with hτdef
  have hτ : 0 < τ := by positivity
  obtain ⟨K, hK, HK⟩ := exists_integral_gaussianPDFReal_sub_le c hδ
  obtain ⟨C₁, C₂, hC₁, hC₂, H⟩ := exists_tilted_bound_le hK hδ hτ
  set C₃ := 8 * c * C₂ / √δ with hC₃
  set C₄ := C₃ + 3 / τ with hC₄
  set M := √τ * (√δ)⁻¹ * exp (9 * C₄ / (2 * τ)) with hM
  set a := exp C₁ with ha
  set b := C₃ * (2 * exp 6) with hb
  have hC₃0 : 0 < C₃ := by positivity
  have hC₄0 : 0 < C₄ := by positivity
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  refine ⟨a + b + a * b + M * C₄, by positivity, ?_⟩
  intro ν _ m hsub hs B hB u hu
  -- Everything is a power of `q = B^{1/16}`.
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by linarith
  set q := (B : ℝ) ^ (1 / 16 : ℝ) with hq
  have hq1 : 1 ≤ q := one_le_rpow hB1 (by norm_num)
  have hq0 : 0 < q := by linarith
  have hqB : (B : ℝ) = q ^ 16 := by
    rw [hq, ← rpow_natCast, ← rpow_mul hB0.le]; norm_num
  have hq8 : √(B : ℝ) = q ^ 8 := by
    rw [hqB, show q ^ 16 = (q ^ 8) ^ 2 by ring, sqrt_sq (by positivity)]
  have hq9 : (B : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) = q ^ 9 := by
    rw [hq, ← rpow_natCast, ← rpow_mul hB0.le]; norm_num
  have hqr : (B : ℝ) ^ (-(1 / 8) : ℝ) = (q ^ 2)⁻¹ := by
    rw [rpow_neg hB0.le, hq, ← rpow_natCast, ← rpow_mul hB0.le]; norm_num
  rw [hq9] at hu
  rw [hqr]
  set ρ := (q ^ 2)⁻¹ with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hq1)
  set P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ ν with hP
  set S : (ℕ → ℝ) → ℝ := fun x ↦ ∑ i ∈ range B, (x i - m) with hS
  set v : ℝ → ℝ := fun y ↦ δ + max (σbar ^ 2 - y) 0 with hv
  set s := ∫ y, (y - m) ^ 2 ∂ν with hsdef
  have hs0 : 0 ≤ s := integral_nonneg fun _ ↦ sq_nonneg _
  have hSm : Measurable S := by fun_prop
  have hVm := measurable_pairVariance δ B
  have hvδ : ∀ y, δ ≤ v y := fun y ↦ le_add_of_nonneg_right (le_max_right _ _)
  set φ := gaussianPDFReal 0 (B * τ).toNNReal u with hφ
  have hφe : φ = (√(2 * π))⁻¹ * (q ^ 8)⁻¹ * (√τ)⁻¹ * exp (-u ^ 2 / (2 * (q ^ 16 * τ))) := by
    rw [hφ, gaussianPDFReal_mul_toNNReal hB0.le hτ.le, hq8, ← hqB]
  have hφ0 : 0 < φ := by rw [hφe]; positivity
  rcases le_or_gt (C₄ * ρ) 1 with hsmall | hlarge
  · -- The main case.
    set l := u / (q ^ 16 * τ) with hl
    have hl1 : |l| ≤ 1 := by
      calc |l| ≤ 3 / (q ^ 7 * τ) := abs_tilt_le hq0 hτ hu
        _ ≤ 3 / (q ^ 2 * τ) := by gcongr; norm_num
        _ = 3 / τ * ρ := by rw [hρ]; field_simp
        _ ≤ C₄ * ρ := by gcongr; exact le_add_of_nonneg_left hC₃0.le
        _ ≤ 1 := hsmall
    set F : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (gaussianPDFReal 0 (B * v p.2).toNNReal (u - p.1)) with hF
    have hFm : Measurable F := by
      simp only [hF, hv, gaussianPDFReal]
      fun_prop
    -- The sum and the variance estimate are independent.
    have hind := (indepFun_iff_map_prod_eq_prod_map_map hSm.aemeasurable hVm.aemeasurable).1
      (indepFun_sum_pairVariance ν m δ B)
    have hsplit : ∫⁻ x, F (S x, pairVariance δ B x) ∂P =
        ∫⁻ y, ∫⁻ x, F (S x, pairVariance δ B y) ∂P ∂P := by
      rw [← lintegral_map hFm (hSm.prodMk hVm), hind, lintegral_prod_symm' _ hFm,
        lintegral_map hFm.lintegral_prod_left' hVm]
      refine lintegral_congr fun y ↦ ?_
      exact lintegral_map (f := fun x ↦ F (x, pairVariance δ B y)) (by fun_prop) hSm
    have hinner : ∀ y, ∫⁻ x, F (S x, pairVariance δ B y) ∂P ≤
        ENNReal.ofReal (φ * exp (C₁ * ρ) * exp (C₂ * q ^ 2 * |pairVariance δ B y - s|)) := by
      intro y
      set w := pairVariance δ B y with hw
      have hint : Integrable (fun x ↦ gaussianPDFReal 0 (B * v w).toNNReal (u - S x)) P := by
        refine Integrable.of_bound (C := (√(2 * π * (B * v w).toNNReal))⁻¹)
          (Measurable.aestronglyMeasurable
            ((measurable_gaussianPDFReal _ _).comp (by fun_prop))) (ae_of_all _ fun x ↦ ?_)
        rw [norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
        exact TauCeti.Probability.gaussianPDFReal_le _ _ _
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hε : |v w + s - τ| ≤ |w - s| := by
        calc |v w + s - τ| = |max (σbar ^ 2 - w) 0 - max (σbar ^ 2 - s) 0| := by
              rw [max_eq_left (sub_nonneg.2 hs)]; simp only [hv, hτdef]; ring_nf
          _ ≤ |σbar ^ 2 - w - (σbar ^ 2 - s)| := abs_max_sub_max_le_abs _ _ _
          _ = |w - s| := by rw [sub_sub_sub_cancel_left, abs_sub_comm]
      have h1 := HK hsub hSm (hasSubgaussianMGF_sum_sub hsub B).integrable_exp_mul B hB
        (complexMGF_sum_sub ν m B) (v w) (hvδ w) l hl1 u
      have h2 := H q (v w) s u l _ hq1 (hvδ w) hs0 hε hu hl
      rw [← hsdef, hq8] at h1
      rw [← hqB] at h2
      refine h1.trans (h2.trans_eq ?_)
      rw [hφe, ← hqB]
      ring
    -- The error of the variance estimate is averaged.
    obtain ⟨hI, hE⟩ := integral_exp_abs_pairVariance_sub_le hc hsub hδ hB
    rw [← hP, ← hsdef] at hI hE
    set κ := √(δ * B) / (8 * c) with hκ
    have hκ0 : 0 < κ := by positivity
    have hκq : C₂ * q ^ 2 ≤ C₃ * ρ * κ := by
      have e : C₃ * ρ * κ = C₂ * q ^ 6 := by
        rw [hκ, sqrt_mul hδ.le, hq8, hC₃, hρ]
        have : √δ ≠ 0 := by positivity
        field_simp
      rw [e]
      gcongr
      norm_num
    have hC₃ρ : C₃ * ρ ≤ 1 := by
      refine le_trans ?_ hsmall
      gcongr
      rw [hC₄]
      exact le_add_of_nonneg_right (by positivity)
    have hpt : ∀ y, exp (C₂ * q ^ 2 * |pairVariance δ B y - s|) ≤
        1 + C₃ * ρ * exp (κ * |pairVariance δ B y - s|) := by
      intro y
      refine le_trans (exp_le_exp.2 ?_) (exp_mul_le_one_add (by positivity) hC₃ρ _)
      rw [← mul_assoc]
      gcongr
    have hJ : Integrable (fun y ↦ 1 + C₃ * ρ * exp (κ * |pairVariance δ B y - s|)) P :=
      (integrable_const _).add (hI.const_mul _)
    calc ∫⁻ x, F (S x, pairVariance δ B x) ∂P
        ≤ ∫⁻ y, ENNReal.ofReal (φ * exp (C₁ * ρ) *
            (1 + C₃ * ρ * exp (κ * |pairVariance δ B y - s|))) ∂P := by
          rw [hsplit]
          refine lintegral_mono fun y ↦ (hinner y).trans (ENNReal.ofReal_le_ofReal ?_)
          gcongr
          exact hpt y
      _ = ENNReal.ofReal (φ * exp (C₁ * ρ) *
            (1 + C₃ * ρ * ∫ y, exp (κ * |pairVariance δ B y - s|) ∂P)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hJ.const_mul _)
            (ae_of_all _ fun _ ↦ by positivity), integral_const_mul,
            integral_add (integrable_const _) (hI.const_mul _), integral_const_mul]
          simp
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : exp (C₁ * ρ) ≤ 1 + a * ρ := by
            rw [mul_comm C₁, ha, mul_comm (exp C₁)]
            exact exp_mul_le_one_add hρ0.le hρ1 _
          have h2 : 1 + C₃ * ρ * ∫ y, exp (κ * |pairVariance δ B y - s|) ∂P ≤ 1 + b * ρ := by
            have := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ C₃ * ρ)
            rw [hb]
            linarith
          have h3 : 0 ≤ M * C₄ * ρ := by positivity
          have h4 : a * b * (ρ * ρ) ≤ a * b * (ρ * 1) := by gcongr
          calc _ ≤ φ * (1 + a * ρ) * (1 + b * ρ) := by gcongr
            _ = φ * (1 + (a + b) * ρ + a * b * (ρ * ρ)) := by ring
            _ ≤ φ * (1 + (a + b + a * b + M * C₄) * ρ) :=
                mul_le_mul_of_nonneg_left (by linarith) hφ0.le
            _ = _ := mul_comm _ _
  · -- `B` is bounded: the two densities are comparable.
    have hq2 : q ^ 2 ≤ C₄ := by
      rw [hρ, ← div_eq_mul_inv, one_lt_div (by positivity)] at hlarge
      exact hlarge.le
    have hmain : ∀ x, gaussianPDFReal 0 (B * v (pairVariance δ B x)).toNNReal (u - S x) ≤
        M * φ := by
      intro x
      rw [hφ, hqB]
      exact gaussianPDFReal_le_mul hδ hτ hq0 hq2 (hvδ _) hu _
    refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hmain x)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : M * 1 ≤ M * (C₄ * ρ) := by gcongr
    have h2 : 0 ≤ (a + b + a * b) * ρ := by positivity
    gcongr
    linarith

/-- The law of a virtual reward, as a mixture of Gaussian laws. -/
private lemma virtualLaw_apply [IsProbabilityMeasure ν] (hδ : 0 < δ) (m : ℝ) {B : ℕ} (hB : 1 ≤ B)
    {A : Set ℝ} (hA : MeasurableSet A) :
    virtualLaw ν σbar δ B A = ∫⁻ z in A, ∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0
      (B * (δ + max (σbar ^ 2 - pairVariance δ B x) 0)).toNNReal
        (z - B * m - ∑ i ∈ range B, (x i - m))) ∂(Measure.infinitePi fun _ ↦ ν) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hVm := measurable_pairVariance δ B
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by
    simp only [gaussianPDFReal]; fun_prop)), virtualLaw,
    Measure.map_apply (measurable_virtualReward σbar δ B) hA, blockLaw,
    Measure.prod_apply (measurable_virtualReward σbar δ B hA)]
  refine lintegral_congr fun x ↦ ?_
  set w := B * (δ + max (σbar ^ 2 - pairVariance δ B x) 0) with hw
  have hw0 : 0 < w := mul_pos hB0 (hδ.trans_le (noise_mem_Icc σbar δ B x).1)
  set t := B * m + ∑ i ∈ range B, (x i - m) with ht
  have hmap : (gaussianReal 0 1).map (fun g ↦ virtualReward σbar δ B x g) =
      gaussianReal t w.toNNReal := by
    have e : (fun g ↦ virtualReward σbar δ B x g) = (t + ·) ∘ (√w * ·) := by
      funext g
      have := virtualReward_sub σbar δ B x g m
      simp only [Function.comp_apply, ht]
      linarith
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
      TauCeti.Probability.gaussianReal_zero_one_map_const_mul _ (v := w.toNNReal)
        (by simp [sq_sqrt hw0.le, hw0.le]), gaussianReal_map_const_add, zero_add]
  have hgm : Measurable fun g ↦ virtualReward σbar δ B x g :=
    (measurable_virtualReward σbar δ B).comp measurable_prodMk_left
  change gaussianReal 0 1 ((fun g ↦ virtualReward σbar δ B x g) ⁻¹' A) = _
  rw [← Measure.map_apply hgm hA, hmap, gaussianReal_apply _ (by simpa using hw0)]
  refine lintegral_congr fun z ↦ ?_
  rw [gaussianPDF, sub_sub, gaussianPDFReal_sub, zero_add]

/-- [INC-P017, Lemma `lem:virtual`(i)] A virtual reward is dominated by a Gaussian law, away from
the outliers: the frozen statement `Incognita.Statements.P017.virtual_domination`. The densities are
compared at every point `z` with `|z - Bμ| ≤ 3 B^{9/16}`
(`exists_lintegral_gaussianPDFReal_le`). -/
theorem virtual_domination
    {a b σbar σp δ : ℝ} (hσ : 0 < σbar) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ ν ∈ Incognita.StochasticBandits.subGaussClass a b σbar σp,
      ∀ B : ℕ, 1 ≤ B →
      ∀ A : Set ℝ, MeasurableSet A →
        A ⊆ {z | |z - B * ∫ x, x ∂ν| ≤ 3 * (B : ℝ) ^ (1 / 2 + 1 / 16 : ℝ)} →
        Incognita.StochasticBandits.LimitGame.virtualLaw ν σbar δ B A ≤
          ENNReal.ofReal (1 + C * (B : ℝ) ^ (-(1 / 8) : ℝ)) *
            ProbabilityTheory.gaussianReal (B * ∫ x, x ∂ν)
              (B * (σbar ^ 2 + δ)).toNNReal A := by
  have hδ0 := hδ.1
  obtain ⟨C, hC, H⟩ := exists_lintegral_gaussianPDFReal_le hσ hδ0 ((σp ^ 2).toNNReal + 1)
    (by positivity)
  refine ⟨C, hC, ?_⟩
  rintro ν ⟨hνP, -, hvar, hsub⟩ B hB A hA hAB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hs : ∫ y, (y - ∫ x, x ∂ν) ^ 2 ∂ν ≤ σbar ^ 2 := by
    have h1 : variance id ν ≤ σbar ^ 2 := ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hvar
    rwa [variance_eq_integral aemeasurable_id] at h1
  have hw : (B * (σbar ^ 2 + δ)).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  rw [virtualLaw_apply hδ0 (∫ x, x ∂ν) hB hA, gaussianReal_apply _ hw,
    ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
  refine setLIntegral_mono' hA fun z hz ↦ ?_
  refine (H ν _ (hsub.mono le_self_add) hs B hB _ (hAB hz)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), gaussianPDF, gaussianPDFReal_sub, zero_add]

end Incognita.P017
