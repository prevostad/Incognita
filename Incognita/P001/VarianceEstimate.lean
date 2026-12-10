/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # P001, `lem:u-var`: the empirical variance

The proof of the frozen statement `Incognita.Statements.P001.variance_estimate`, as in the paper:
`σ̂² - σ² = (N⁻¹ ∑_i (X_i - μ)² - σ²) - (X̄ - μ)²`, Chebyshev's inequality for the first term
(with `Var((X - μ)²) ≤ E(X - μ)⁴ ≤ 16 σ_p⁴`) and for `X̄` (with `Var(X) = σ² ≤ σ̄²`), and a union
bound (`measure_le_abs_mean_sub_le`: Chebyshev's inequality for the mean of independent
variables).

The fourth-moment bound `(eq:u-moments)` of the paper, `E(X - μ)⁴ ≤ 16 σ_p⁴` for a
`σ_p²`-sub-Gaussian centred law, is `integral_pow_four_le_of_hasSubgaussianMGF`, from
`x⁴/24 ≤ cosh x - 1` and the bound on the moment generating function at `t = 2/σ_p` (it gives
`(3/2)(e² - 1) σ_p⁴ ≤ 16 σ_p⁴`).

## Main statements

* `Incognita.P001.variance_estimate` [INC-P001, Lemma `lem:u-var`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal NNReal

namespace Incognita.P001

/-- `x⁴/24 ≤ cosh x - 1`, from the series of `cosh`. -/
lemma pow_four_div_le_cosh_sub_one (x : ℝ) : x ^ 4 / 24 ≤ Real.cosh x - 1 := by
  have hle := sum_le_hasSum ({0, 2} : Finset ℕ) (fun n _ ↦
    div_nonneg (by rw [pow_mul]; positivity) (by positivity)) (Real.hasSum_cosh x)
  norm_num [Finset.sum_pair, Nat.factorial] at hle
  linarith

/-- The fourth moment of a `c`-sub-Gaussian variable: `E[Y⁴] ≤ 16 c²` (the bound
`(eq:u-moments)` of [INC-P001, Appendix `sec:app-u-screen`]; the proof gives
`(3/2)(e² - 1) c²`). -/
lemma integral_pow_four_le_of_hasSubgaussianMGF {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF Y c P) : ∫ ω, Y ω ^ 4 ∂P ≤ 16 * (c : ℝ) ^ 2 := by
  have hint4 : Integrable (fun ω ↦ Y ω ^ 4) P := by
    have := (h.memLp 4).integrable_norm_pow' (p := 4)
    simpa [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using this
  rcases eq_or_ne c 0 with rfl | hc
  · rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      (h.ae_eq_zero_of_hasSubgaussianMGF_zero.mono fun ω hω ↦ by simp [hω])]
    simp
  have hc0 : (0 : ℝ) < c := by positivity
  set t := 2 / √(c : ℝ) with ht
  have ht2 : t ^ 2 = 4 / c := by rw [ht, div_pow, Real.sq_sqrt hc0.le]; norm_num
  have ht4 : t ^ 4 = 16 / c ^ 2 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2]; ring
  have hpt : ∀ ω, t ^ 4 / 24 * Y ω ^ 4 ≤
      (Real.exp (t * Y ω) + Real.exp ((-t) * Y ω)) / 2 - 1 := fun ω ↦ by
    have := pow_four_div_le_cosh_sub_one (t * Y ω)
    rw [Real.cosh_eq, neg_mul_eq_neg_mul] at this
    linarith [show (t * Y ω) ^ 4 / 24 = t ^ 4 / 24 * Y ω ^ 4 by ring]
  have hi1 := h.integrable_exp_mul t
  have hi2 := h.integrable_exp_mul (-t)
  have hA : Integrable (fun ω ↦ (Real.exp (t * Y ω) + Real.exp ((-t) * Y ω)) / 2) P :=
    (hi1.add hi2).div_const 2
  have hB : Integrable (fun ω ↦ (Real.exp (t * Y ω) + Real.exp ((-t) * Y ω)) / 2 - 1) P :=
    hA.sub (integrable_const 1)
  have hmain : t ^ 4 / 24 * ∫ ω, Y ω ^ 4 ∂P ≤ (mgf Y P t + mgf Y P (-t)) / 2 - 1 := by
    rw [← integral_const_mul]
    refine (integral_mono (hint4.const_mul _) hB hpt).trans_eq ?_
    rw [integral_sub hA (integrable_const 1), integral_div, integral_add hi1 hi2,
      integral_const]
    simp [mgf]
  have hm1 := h.mgf_le t
  have hm2 := h.mgf_le (-t)
  have hexp : Real.exp ((c : ℝ) * t ^ 2 / 2) = Real.exp 1 ^ 2 := by
    rw [ht2, ← Real.exp_natCast_mul]; congr 1; field_simp; norm_num
  rw [neg_sq, hexp] at hm2
  rw [hexp] at hm1
  have he : Real.exp 1 ^ 2 < 7.4 := by
    have := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  rw [ht4] at hmain
  have hY : 0 ≤ ∫ ω, Y ω ^ 4 ∂P :=
    integral_nonneg fun ω ↦ by positivity
  have key : 16 / (c : ℝ) ^ 2 / 24 * ∫ ω, Y ω ^ 4 ∂P ≤ 6.4 := by linarith
  have hc2 : (0 : ℝ) < (c : ℝ) ^ 2 := by positivity
  rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at key
  nlinarith

/-- Chebyshev's inequality for the mean of `N ≥ 1` independent square-integrable variables with
the same mean `m` and variances at most `V`:
`P(c ≤ |N⁻¹ ∑_i U_i - m|) ≤ V / (N c²)`. -/
lemma measure_le_abs_mean_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : 1 ≤ N) {U : Fin N → Ω → ℝ}
    (hU : ∀ i, MemLp (U i) 2 P) (hind : iIndepFun U P) {m V c : ℝ} (hm : ∀ i, P[U i] = m)
    (hV : ∀ i, variance (U i) P ≤ V) (hc : 0 < c) :
    P {ω | c ≤ |(1 / N : ℝ) * ∑ i, U i ω - m|} ≤ ENNReal.ofReal (V / (N * c ^ 2)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hS : MemLp (fun ω ↦ (1 / N : ℝ) * ∑ i, U i ω) 2 P := by
    have := (memLp_finsetSum' univ fun i _ ↦ hU i).const_mul (1 / N : ℝ)
    simpa [Finset.sum_apply] using this
  have hmean : P[fun ω ↦ (1 / N : ℝ) * ∑ i, U i ω] = m := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (hU i).integrable one_le_two]
    simp only [hm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hvar : variance (fun ω ↦ (1 / N : ℝ) * ∑ i, U i ω) P ≤ V / N := by
    have h1 := variance_const_mul (1 / N : ℝ) (∑ i, U i) P
    simp only [Finset.sum_apply] at h1
    rw [h1, IndepFun.variance_sum (fun i _ ↦ hU i) (fun i _ j _ hij ↦ hind.indepFun hij)]
    calc (1 / N : ℝ) ^ 2 * ∑ i, variance (U i) P ≤ (1 / N : ℝ) ^ 2 * ∑ _i : Fin N, V := by
          gcongr with i; exact hV i
      _ = V / N := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hcheb := meas_ge_le_variance_div_sq hS hc
  rw [hmean] at hcheb
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  calc variance (fun ω ↦ (1 / N : ℝ) * ∑ i, U i ω) P / c ^ 2 ≤ V / N / c ^ 2 := by gcongr
    _ = V / (N * c ^ 2) := by rw [div_div]

/-- [INC-P001, Lemma `lem:u-var`] For `N ≥ 1` i.i.d. variables of law `ν ∈ 𝒞(a, b, σ̄, σ_p)` with
variance `σ²` and `η ∈ (0, 1]`, the empirical variance `σ̂²` satisfies
`P(|σ̂² - σ²| > η σ̄²) ≤ 64 σ_p⁴ / (N η² σ̄⁴) + 2 / (N η)`. As in the paper: Chebyshev's
inequality for `N⁻¹ ∑_i (X_i - μ)²` and for `X̄`, and a union bound. The hypotheses `a < b`,
`μ ∈ [a, b]` and `η ≤ 1` are not used. -/
theorem variance_estimate
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (a b σbar σp : ℝ) (_hab : a < b) (hσbar : 0 < σbar)
    (hσp : σbar ≤ σp) (ν : MeasureTheory.Measure ℝ)
    (hν : ν ∈ Incognita.StochasticBandits.subGaussClass a b σbar σp)
    (N : ℕ) (hN : 1 ≤ N) (X : Fin N → Ω → ℝ) (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) ν P) (η : ℝ) (hη : η ∈ Set.Ioc 0 1) :
    P {ω | η * σbar ^ 2 <
        |(1 / N : ℝ) * ∑ i, (X i ω - (1 / N : ℝ) * ∑ j, X j ω) ^ 2 -
          ProbabilityTheory.variance id ν|} ≤
      ENNReal.ofReal (64 * σp ^ 4 / (N * η ^ 2 * σbar ^ 4) + 2 / (N * η)) := by
  obtain ⟨hνP, -, hvar, hsub⟩ := hν
  set μ0 := ∫ y, y ∂ν with hμ0
  set σ2 := variance id ν with hσ2def
  have hη0 : 0 < η := hη.1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hσp0 : 0 < σp := hσbar.trans_le hσp
  -- Moments under `ν`.
  have hmemY : MemLp (fun x ↦ x - μ0) 4 ν := by exact_mod_cast hsub.memLp 4
  have hmemid : MemLp id 2 ν := by
    have := (hsub.memLp 2).add (memLp_const μ0)
    have e : ((fun x ↦ x - μ0) + fun _ ↦ μ0 : ℝ → ℝ) = id := by funext x; simp
    rw [e] at this
    exact_mod_cast this
  have hint4 : Integrable (fun x ↦ (x - μ0) ^ 4) ν := by
    have := hmemY.integrable_norm_pow' (p := 4)
    simpa [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using this
  have h4 : ∫ x, (x - μ0) ^ 4 ∂ν ≤ 16 * σp ^ 4 := by
    have := integral_pow_four_le_of_hasSubgaussianMGF hsub
    rw [Real.coe_toNNReal _ (sq_nonneg _)] at this
    linarith [show (σp ^ 2) ^ 2 = σp ^ 4 by ring]
  have hσ2 : σ2 ≤ σbar ^ 2 := ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hvar
  have hσ2' : σ2 = ∫ x, (x - μ0) ^ 2 ∂ν := by
    rw [hσ2def, variance_eq_integral aemeasurable_id]
    rfl
  -- The variables `Z_i = (X_i - μ)²`.
  set Z : Fin N → Ω → ℝ := fun i ω ↦ (X i ω - μ0) ^ 2 with hZ
  have hZind : iIndepFun Z P :=
    hindep.comp (fun _ x ↦ (x - μ0) ^ 2) fun _ ↦ by fun_prop
  have hZmem : ∀ i, MemLp (Z i) 2 P := fun i ↦ by
    have hf : MemLp (fun x : ℝ ↦ (x - μ0) ^ 2) 2 ν := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      simpa [← pow_mul] using hint4
    exact (hlaw i).memLp_comp hf
  have hZm : ∀ i, P[Z i] = σ2 := fun i ↦ by
    rw [hσ2']
    exact (hlaw i).integral_comp (f := fun x : ℝ ↦ (x - μ0) ^ 2) (by fun_prop)
  have hZv : ∀ i, variance (Z i) P ≤ 16 * σp ^ 4 := fun i ↦ by
    refine (variance_le_expectation_sq (hZmem i).aestronglyMeasurable).trans ?_
    have : P[Z i ^ 2] = ∫ x, (x - μ0) ^ 4 ∂ν := by
      rw [← (hlaw i).integral_comp (f := fun x : ℝ ↦ (x - μ0) ^ 4) (by fun_prop)]
      congr 1
      funext ω
      simp only [hZ, Pi.pow_apply, Function.comp_apply]
      ring
    rw [this]
    exact h4
  -- The variables `X_i`.
  have hXmem : ∀ i, MemLp (X i) 2 P := fun i ↦ (hlaw i).memLp hmemid
  have hXm : ∀ i, P[X i] = μ0 := fun i ↦ (hlaw i).integral_eq
  have hXv : ∀ i, variance (X i) P ≤ σbar ^ 2 := fun i ↦ (hlaw i).variance_eq ▸ hσ2
  -- Two Chebyshev bounds.
  set c1 := η * σbar ^ 2 / 2 with hc1
  have hc1_pos : 0 < c1 := by positivity
  have hE1 := measure_le_abs_mean_sub_le hN hZmem hZind hZm hZv hc1_pos
  have hE2 := measure_le_abs_mean_sub_le hN hXmem hindep hXm hXv (Real.sqrt_pos.2 hc1_pos)
  rw [Real.sq_sqrt hc1_pos.le] at hE2
  -- The inclusion.
  have hincl : {ω | η * σbar ^ 2 <
      |(1 / N : ℝ) * ∑ i, (X i ω - (1 / N : ℝ) * ∑ j, X j ω) ^ 2 - σ2|} ⊆
      {ω | c1 ≤ |(1 / N : ℝ) * ∑ i, Z i ω - σ2|} ∪
        {ω | √c1 ≤ |(1 / N : ℝ) * ∑ i, X i ω - μ0|} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon hω
    obtain ⟨h1, h2⟩ := hcon
    set xb := (1 / N : ℝ) * ∑ j, X j ω with hxb
    have hsumX : ∑ i, (X i ω - μ0) = N * (xb - μ0) := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hxb]
      field_simp
    have hid : (1 / N : ℝ) * ∑ i, (X i ω - xb) ^ 2 =
        (1 / N : ℝ) * ∑ i, Z i ω - (xb - μ0) ^ 2 := by
      have : ∑ i, (X i ω - xb) ^ 2 =
          ∑ i, Z i ω - 2 * (xb - μ0) * ∑ i, (X i ω - μ0) + N * (xb - μ0) ^ 2 := by
        rw [mul_sum, ← sum_sub_distrib]
        have hc : (N : ℝ) * (xb - μ0) ^ 2 = ∑ _i : Fin N, (xb - μ0) ^ 2 := by
          simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hc, ← sum_add_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [hZ]
        ring
      rw [this, hsumX]
      field_simp
      ring
    rw [hid] at hω
    have hsq : (xb - μ0) ^ 2 < c1 := by
      have := (abs_lt.1 h2)
      have h0 : 0 ≤ √c1 := Real.sqrt_nonneg _
      nlinarith [Real.sq_sqrt hc1_pos.le, sq_nonneg (xb - μ0)]
    have := abs_sub (((1 / N : ℝ) * ∑ i, Z i ω) - σ2) ((xb - μ0) ^ 2)
    rw [abs_of_nonneg (sq_nonneg (xb - μ0))] at this
    have heq : (1 / N : ℝ) * ∑ i, Z i ω - (xb - μ0) ^ 2 - σ2 =
        ((1 / N : ℝ) * ∑ i, Z i ω - σ2) - (xb - μ0) ^ 2 := by ring
    rw [heq] at hω
    linarith
  refine (measure_mono hincl).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hE1 hE2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hb1 : 16 * σp ^ 4 / (N * c1 ^ 2) = 64 * σp ^ 4 / (N * η ^ 2 * σbar ^ 4) := by
    rw [hc1]; field_simp; ring
  have hb2 : σbar ^ 2 / (N * c1) = 2 / (N * η) := by
    rw [hc1]; field_simp
  rw [hb1, hb2]

end Incognita.P001
