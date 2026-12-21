/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.MeasureTheory.Integral.ExpTail
public import Incognita.ForLML.Probability.VilleIID
public import Incognita.P000.Deviations
public import Incognita.P009.RobbinsMixture

/-! # P009, `lem:robbins`(ii): the expected excess of the windowed likelihood ratio

[INC-P009, Lemma `lem:robbins`(ii)]: with `n₀ ≥ 8 / (v₋ |W⁻|²)`,
`E_λ[sup_{n ≥ n₀} (𝒢_n(λ) - ½ log (n / n₀))₊] ≤ 6.16 + log (1 + 2r)`
(`robbins_expected_excess`).

The proof is the paper's, with `n₁ = n₀ / 2` in `robbins_mixture`:

* `measureReal_gaussian_Icc_zero_one_ge`: `p₁ ≥ P(0 ≤ Z ≤ 1) ≥ 0.34 ≥ e^{-1.08}` (the paper's
  `log (1 / p₁) ≤ 1.076`, rounded up to `1.08`, which the constant `6.16` allows);
* `excess_le_of_mixture`: the paper's Step 3, for one count `n` (the deterministic inequality);
* `lintegral_iSup_sum_llr_le_one`: Step 4, `E V_± ≤ 1` by Ville's inequality for the likelihood
  ratio of the fixed alternative `w_±`;
* `MeasureTheory.lintegral_le_one_of_measure_lt_le_exp`: `E Q ≤ 1` from Ville's inequality for
  the mixture martingale `M`.
-/

@[expose] public section

open MeasureTheory Real Set

open ProbabilityTheory (gaussianReal gaussianPDFReal cgf integrableExpSet HasLaw)

open scoped ENNReal NNReal

namespace Incognita.P009

/-- `e^{-u} ≥ 1 - u + u²/2 - 2u³/9` for `0 ≤ u ≤ 1` (`Real.exp_bound` at order `3`). -/
lemma one_sub_add_sub_le_exp_neg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - u + u ^ 2 / 2 - 2 * u ^ 3 / 9 ≤ exp (-u) := by
  have h := Real.exp_bound (x := -u) (by rw [abs_neg, abs_of_nonneg hu0]; exact hu1)
    (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, abs_of_nonneg hu0] at h
  norm_num [Nat.factorial] at h
  have h2 := (abs_le.1 h).1
  nlinarith

/-- **The mass `P(0 ≤ Z ≤ 1) ≥ 0.34`** of the standard Gaussian law (`0.3413…`): the integral of
`(2π)^{-1/2} (1 - x²/2 + x⁴/8 - x⁶/36)` on `[0, 1]` and `π < 3.15`. -/
lemma measureReal_gaussian_Icc_zero_one_ge :
    (0.34 : ℝ) ≤ (gaussianReal 0 1).real (Icc 0 1) := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral _ hv,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun _ _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hpi : √(2 * π) ≤ 2.51 := by
    rw [sqrt_le_left (by norm_num)]
    nlinarith [pi_lt_d2]
  have hpi0 : 0 < √(2 * π) := sqrt_pos.2 (by positivity)
  have hpoly : ∀ x ∈ Icc (0 : ℝ) 1,
      (√(2 * π))⁻¹ * (1 - x ^ 2 / 2 + x ^ 4 / 8 - x ^ 6 / 36) ≤
        (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) := by
    intro x hx
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hpi0.le)
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have h := one_sub_add_sub_le_exp_neg (u := x ^ 2 / 2) (by positivity) (by linarith)
    rw [show -x ^ 2 / 2 = -(x ^ 2 / 2) by ring]
    convert h using 1
    ring
  have hint : ∫ x in (0 : ℝ)..1, (√(2 * π))⁻¹ * (1 - x ^ 2 / 2 + x ^ 4 / 8 - x ^ 6 / 36) =
      (√(2 * π))⁻¹ * (1 - 1 / 6 + 1 / 40 - 1 / 252) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x - x ^ 3 / 6 + x ^ 5 / 40 - x ^ 7 / 252) (fun x _ ↦ ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · norm_num
    · have h := (((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 40)).sub ((hasDerivAt_pow 7 x).div_const 252)
      convert h using 1
      norm_num
      ring
  calc (0.34 : ℝ) ≤ (√(2 * π))⁻¹ * (1 - 1 / 6 + 1 / 40 - 1 / 252) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hpi0]
        nlinarith
    _ = ∫ x in (0 : ℝ)..1, (√(2 * π))⁻¹ * (1 - x ^ 2 / 2 + x ^ 4 / 8 - x ^ 6 / 36) := hint.symm
    _ ≤ ∫ x in (0 : ℝ)..1, (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) :=
        intervalIntegral.integral_mono_on zero_le_one
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) hpoly

/-- `e^{-1.08} ≤ 0.34`: `e^{1.08} = e · e^{0.08} ≥ 2.7182 · 1.0832`. -/
lemma exp_neg_one_point_zero_eight_le : exp (-1.08) ≤ (0.34 : ℝ) := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.quadratic_le_exp_of_nonneg (x := (0.08 : ℝ)) (by norm_num)
  have h3 : exp (1.08) = exp 1 * exp 0.08 := by rw [← exp_add]; norm_num
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num), h3]
  nlinarith

/-- **Step 3 of the proof of [INC-P009, Lemma `lem:robbins`(ii)]**, for one count: if
`s = n / n₀ ≥ 1`, `r ≥ 0`, `c ≥ 0` and (`eq:robbins-K1`) gives
`𝒢 (1 - 1/(2s)) ≤ q + c + ½ log (1 + 2rs)` (`q = log M_n`, `c ≥ log (1/p₁)`), then
`𝒢 - ½ log s ≤ 2 q₊ + 2c + log (1 + 2r)`. The paper's two bounds:
`log (1 + 2rs) - log s ≤ log (1 + 2r)` and `log (1 + 2rs) ≤ (2s - 1) log (1 + 2r)` (Bernoulli's
inequality, instead of the monotonicity of `log (1 + 2rs) / (2s - 1)`). -/
lemma excess_le_of_mixture {G q s r c : ℝ} (hs : 1 ≤ s) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h : G * (1 - 1 / (2 * s)) ≤ q + c + 1 / 2 * log (1 + 2 * r * s)) :
    G - 1 / 2 * log s ≤ 2 * max q 0 + 2 * c + log (1 + 2 * r) := by
  set L := log (1 + 2 * r * s) with hL
  set d := 2 * s - 1 with hd
  have hd1 : 1 ≤ d := by linarith
  have hs0 : 0 < s := by linarith
  have hrs : 0 < 1 + 2 * r * s := by positivity
  have hL1 : L - log s ≤ log (1 + 2 * r) := by
    rw [hL, ← log_div hrs.ne' hs0.ne']
    refine log_le_log (div_pos hrs hs0) ?_
    rw [div_le_iff₀ hs0]
    nlinarith
  have hL2 : L ≤ d * log (1 + 2 * r) := by
    rw [hL, ← log_rpow (by positivity)]
    refine log_le_log hrs ?_
    have := one_add_mul_self_le_rpow_one_add (s := 2 * r) (by linarith) hd1
    nlinarith
  have hq : q ≤ max q 0 := le_max_left _ _
  have hq0 : 0 ≤ max q 0 := le_max_right _ _
  -- `𝒢 (2s - 1) ≤ 2s (q + c) + s L ≤ 2 (2s - 1) (q₊ + c) + s L`
  have hGd : G * d ≤ 2 * (max q 0 + c) * d + L * s := by
    have e : G * d = G * (1 - 1 / (2 * s)) * (2 * s) := by
      rw [hd]; field_simp
    rw [e]
    have h1 := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 * s)
    nlinarith
  have hfin : (G - 1 / 2 * log s) * d ≤ (2 * max q 0 + 2 * c + log (1 + 2 * r)) * d := by
    have e : L * s = (L * d + L) / 2 := by rw [hd]; ring
    nlinarith [mul_le_mul_of_nonneg_left hL1 (by linarith : (0 : ℝ) ≤ d)]
  exact le_of_mul_le_mul_right hfin (by linarith)

/-- **Step 4 of the proof of [INC-P009, Lemma `lem:robbins`(ii)]**: for natural parameters `a`
and `λ` and `X` i.i.d. of law `P_λ`, the supremum over `m` of the positive part of the
log-likelihood ratio `∑_{i < m} ((a - λ) X_i - ψ(a) + ψ(λ))` of `P_a` against `P_λ` has expectation
at most `1`: its tail is `e^{-t}` by Ville's inequality
(`Incognita.measure_exists_le_prod_le_of_iIndepFun`). -/
lemma lintegral_iSup_sum_llr_le_one (𝔪 : Measure ℝ) [NeZero 𝔪] {a l : ℝ}
    (ha : a ∈ integrableExpSet id 𝔪) (hl : l ∈ integrableExpSet id 𝔪)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hX : ∀ i, HasLaw (X i) (𝔪.expFamily id l) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) :
    ∫⁻ ω, ⨆ m : ℕ, ENNReal.ofReal
      (∑ i ∈ Finset.range m, ((a - l) * X i ω + cgf id 𝔪 l - cgf id 𝔪 a)) ∂ℙ ≤ 1 := by
  set ψ := cgf id 𝔪
  refine lintegral_le_one_of_measure_lt_le_exp
    (Measurable.aemeasurable (Measurable.iSup fun m ↦ ENNReal.measurable_ofReal.comp
      (Finset.measurable_sum _ fun i _ ↦ by fun_prop))) fun t ht ↦ ?_
  -- Ville's inequality for the likelihood ratio of `P_a` against `P_λ`
  set e : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (exp ((a - l) * x + ψ l - ψ a)) with hedef
  have he : Measurable e := by fun_prop
  have heμ : ∫⁻ x, e x ∂(𝔪.expFamily id l) ≤ 1 := by
    have h := Measure.withDensity_expFamily ha hl
    have := Measure.isProbabilityMeasure_expFamily ha (ρ := 𝔪) (T := id)
    have h1 : ∫⁻ x, e x ∂(𝔪.expFamily id l) = (𝔪.expFamily id a) Set.univ := by
      rw [← h, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      rfl
    rw [h1, measure_univ]
  have hV := Incognita.measure_exists_le_prod_le_of_iIndepFun hX hXind he heμ
    (ENNReal.ofReal (exp t))
  rw [← ENNReal.ofReal_inv_of_pos (exp_pos _), ← exp_neg] at hV
  refine (measure_mono fun ω hω ↦ ?_).trans hV
  obtain ⟨m, hm⟩ := lt_iSup_iff.1 (show ENNReal.ofReal t < _ from hω)
  have hm' : t < ∑ i ∈ Finset.range m, ((a - l) * X i ω + ψ l - ψ a) :=
    ((ENNReal.ofReal_lt_ofReal_iff'.1 hm).1)
  refine ⟨m, ?_⟩
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (exp_pos _).le, ← exp_sum]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 hm'.le)

/-- [INC-P009, Lemma `lem:robbins`(ii)] for measurable samples (the frozen statement,
`robbins_expected_excess`, follows by a measurable modification). With `n₁ = n₀ / 2`,
`robbins_mixture` gives the mixture martingale `M` and (`eq:robbins-K1`); for each `n ≥ n₀`,
either the maximiser of `Λ_{x̄_n}(·; λ)` over the window is interior and Step 3
(`excess_le_of_mixture`, `p₁ ≥ e^{-1.08}`) bounds the excess by `2Q + 2.16 + log (1 + 2r)`,
`Q = sup_n (log M_n)_+`, or it is an end `w_±` of the window and `𝒢_n(λ) ≤ V_±` (Step 4). Then
`E Q ≤ 1` (Ville's inequality for `M`) and `E V_± ≤ 1` (`lintegral_iSup_sum_llr_le_one`). -/
theorem robbins_expected_excess_of_measurable (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {wm wp : ℝ} (hw : wm < wp)
    (hW : Set.Icc wm wp ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {vm vp : ℝ} (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Set.Icc wm wp, vm ≤ iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t)
    (hvpW : ∀ t ∈ Set.Icc wm wp, iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t ≤ vp)
    {l : ℝ} (hl : l ∈ Set.Icc wm wp)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id l) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) {n₀ : ℝ} (hn₀ : 0 < n₀)
    (hn₀W : 8 / (vm * (wp - wm) ^ 2) ≤ n₀) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let r := vp / vm
    let G : ℕ → Ω → ℝ := fun n ω ↦ ⨆ t : Set.Icc wm wp,
      n * ((t - l) * ((∑ i ∈ Finset.range n, X i ω) / n) - ψ t + ψ l)
    ∫⁻ ω, ⨆ (n : ℕ) (_ : n₀ ≤ n), ENNReal.ofReal (G n ω - 1 / 2 * Real.log (n / n₀)) ∂ℙ ≤
      ENNReal.ofReal (6.16 + Real.log (1 + 2 * r)) := by
  intro ψ r G
  set n₁ := n₀ / 2 with hn₁def
  have hn₁ : 0 < n₁ := by positivity
  have hRM := robbins_mixture 𝔪 h𝔪 hw hW hvm hvmW hvpW hl hXm hX hXind hn₁
  set Λ : ℝ → ℝ → ℝ := fun x t ↦ (t - l) * x - ψ t + ψ l with hΛ
  set σ₁ := (n₁ * vm) ^ (-(1 / 2) : ℝ) with hσ₁
  set p₁ := (gaussianReal 0 1).real (Icc 0 ((wp - wm) * √(n₁ * vm) / 2)) with hp₁
  set M : ℕ → Ω → ℝ := fun n ω ↦ ∫ η in wm..wp,
    exp (n * Λ ((∑ i ∈ Finset.range n, X i ω) / n) η) *
      gaussianPDFReal 0 (σ₁ ^ 2).toNNReal (η - l) with hM
  have hpos : ∀ n : ℕ, 1 ≤ n → ∀ ω, 0 < M n ω := hRM.1
  obtain ⟨ℱ, hmart⟩ : ∃ ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω),
      Martingale (fun k ↦ M (k + 1)) ℱ ℙ := ⟨_, hRM.2.1⟩
  have hmean : ∀ n : ℕ, 1 ≤ n → ∫ ω, M n ω ∂ℙ ≤ 1 := hRM.2.2.1
  have hK1 : ∀ n : ℕ, 1 ≤ n → ∀ ω,
      (∃ t ∈ Ioo wm wp, ∀ t' ∈ Icc wm wp,
        Λ ((∑ i ∈ Finset.range n, X i ω) / n) t' ≤ Λ ((∑ i ∈ Finset.range n, X i ω) / n) t) →
      p₁ * (1 + r * n / n₁) ^ (-(1 / 2) : ℝ) * exp (G n ω * (1 - n₁ / n)) ≤ M n ω :=
    hRM.2.2.2
  -- constants
  have hvmp : vm ≤ vp := (hvmW l hl).trans (hvpW l hl)
  have hr : 0 ≤ r := div_nonneg (hvm.le.trans hvmp) hvm.le
  have hψc : ContinuousOn ψ (Icc wm wp) :=
    ProbabilityTheory.analyticOnNhd_cgf.continuousOn.mono hW
  have hp₁ : exp (-1.08) ≤ p₁ := by
    refine exp_neg_one_point_zero_eight_le.trans
      (measureReal_gaussian_Icc_zero_one_ge.trans (measureReal_mono (Icc_subset_Icc le_rfl ?_)))
    have h8 : 8 ≤ n₀ * (vm * (wp - wm) ^ 2) := by
      rwa [div_le_iff₀ (by have := sub_pos.2 hw; positivity)] at hn₀W
    have hw0 : 0 < wp - wm := sub_pos.2 hw
    have h2 : 2 / (wp - wm) ≤ √(n₁ * vm) := by
      rw [le_sqrt (by positivity) (by positivity), div_pow, div_le_iff₀ (by positivity), hn₁def]
      nlinarith
    rw [div_le_iff₀ hw0] at h2
    linarith
  have hp₁0 : 0 < p₁ := (exp_pos _).trans_le hp₁
  -- the two supremums `Q` and `V_±`
  set Q : Ω → ℝ≥0∞ := fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal (log (M (k + 1) ω)) with hQ
  set V : ℝ → Ω → ℝ≥0∞ := fun a ω ↦ ⨆ m : ℕ,
    ENNReal.ofReal (∑ i ∈ Finset.range m, ((a - l) * X i ω + ψ l - ψ a)) with hV
  set C := 2 * 1.08 + log (1 + 2 * r) with hC
  have hC0 : 0 ≤ C := by
    have : 0 ≤ log (1 + 2 * r) := log_nonneg (by linarith)
    rw [hC]; linarith
  -- the pointwise bound (Steps 3 and 4)
  have hpt : ∀ ω, ⨆ (n : ℕ) (_ : n₀ ≤ n), ENNReal.ofReal (G n ω - 1 / 2 * log (n / n₀)) ≤
      2 * Q ω + ENNReal.ofReal C + V wm ω + V wp ω := by
    intro ω
    refine iSup₂_le fun n hn ↦ ?_
    have hn0 : (0 : ℝ) < n := hn₀.trans_le hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := Nat.cast_pos.1 hn0; omega⟩
    set S := ∑ i ∈ Finset.range (k + 1), X i ω with hS
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hw.le)
      (f := fun t ↦ Λ (S / (k + 1 : ℕ)) t) (by simp only [hΛ]; fun_prop)
    have hmax' : ∀ t' ∈ Icc wm wp, Λ (S / (k + 1 : ℕ)) t' ≤ Λ (S / (k + 1 : ℕ)) t :=
      fun t' ht' ↦ hmax ht'
    have : Nonempty (Icc wm wp) := ⟨⟨t, ht⟩⟩
    have hGt : G (k + 1) ω = (k + 1 : ℕ) * Λ (S / (k + 1 : ℕ)) t := by
      refine le_antisymm
        (ciSup_le fun t' ↦ mul_le_mul_of_nonneg_left (hmax' t' t'.property) hn0.le) ?_
      refine le_ciSup (f := fun t' : Icc wm wp ↦ ((k + 1 : ℕ) : ℝ) * Λ (S / (k + 1 : ℕ)) t')
        ⟨((k + 1 : ℕ) : ℝ) * Λ (S / (k + 1 : ℕ)) t, ?_⟩ ⟨t, ht⟩
      rintro _ ⟨t', rfl⟩
      exact mul_le_mul_of_nonneg_left (hmax' t' t'.property) hn0.le
    have hlogs : 0 ≤ log ((k + 1 : ℕ) / n₀) := log_nonneg ((one_le_div hn₀).2 hn)
    by_cases hti : t ∈ Ioo wm wp
    · -- interior maximiser: Step 3
      have hk := hK1 (k + 1) (by omega) ω ⟨t, hti, hmax'⟩
      set s := ((k + 1 : ℕ) : ℝ) / n₀ with hs
      have hs1 : 1 ≤ s := (one_le_div hn₀).2 hn
      have e1 : r * ((k + 1 : ℕ) : ℝ) / n₁ = 2 * r * s := by
        rw [hs, hn₁def]; field_simp
      have e2 : n₁ / ((k + 1 : ℕ) : ℝ) = 1 / (2 * s) := by
        rw [hs, hn₁def]; field_simp
      rw [e1, e2] at hk
      have hMpos := hpos (k + 1) (by omega) ω
      have h1 : 0 < 1 + 2 * r * s := by positivity
      have hlog := log_le_log (by positivity) hk
      rw [log_mul (by positivity) (exp_pos _).ne', log_mul hp₁0.ne' (by positivity),
        log_rpow h1, log_exp] at hlog
      have hlp : -1.08 ≤ log p₁ := by rwa [le_log_iff_exp_le hp₁0]
      have hex := excess_le_of_mixture (G := G (k + 1) ω) (q := log (M (k + 1) ω))
        (c := 1.08) hs1 hr (by norm_num) (by linarith)
      have hQk : ENNReal.ofReal (max (log (M (k + 1) ω)) 0) ≤ Q ω := by
        rcases le_total (log (M (k + 1) ω)) 0 with hq | hq
        · rw [max_eq_right hq, ENNReal.ofReal_zero]; exact zero_le
        · rw [max_eq_left hq]; exact le_iSup (fun k ↦ ENNReal.ofReal (log (M (k + 1) ω))) k
      calc ENNReal.ofReal (G (k + 1) ω - 1 / 2 * log s)
          ≤ ENNReal.ofReal (2 * max (log (M (k + 1) ω)) 0 + C) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hC]; linarith
        _ ≤ 2 * ENNReal.ofReal (max (log (M (k + 1) ω)) 0) + ENNReal.ofReal C := by
            refine ENNReal.ofReal_add_le.trans_eq ?_
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        _ ≤ 2 * Q ω + ENNReal.ofReal C := by gcongr
        _ ≤ 2 * Q ω + ENNReal.ofReal C + V wm ω + V wp ω := le_add_right (le_add_right le_rfl)
    · -- maximiser at an end `w_±` of the window: Step 4
      have hsum : ((k + 1 : ℕ) : ℝ) * Λ (S / (k + 1 : ℕ)) t =
          ∑ i ∈ Finset.range (k + 1), ((t - l) * X i ω + ψ l - ψ t) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hS]
        simp only [hΛ, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
        ring
      have hGV : ENNReal.ofReal (G (k + 1) ω - 1 / 2 * log ((k + 1 : ℕ) / n₀)) ≤ V t ω := by
        refine (ENNReal.ofReal_le_ofReal (show _ ≤ G (k + 1) ω by linarith)).trans ?_
        rw [hGt, hsum]
        exact le_iSup (fun m ↦ ENNReal.ofReal
          (∑ i ∈ Finset.range m, ((t - l) * X i ω + ψ l - ψ t))) (k + 1)
      have hend : t = wm ∨ t = wp := by
        by_contra hne
        push Not at hne
        exact hti ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
      rcases hend with rfl | rfl
      · exact hGV.trans (le_add_right le_add_self)
      · exact hGV.trans le_add_self
  -- measurability
  have hMm : ∀ k, Measurable (M (k + 1)) := fun k ↦ ((hmart.1 k).mono (ℱ.le k)).measurable
  have hQm : Measurable Q := Measurable.iSup fun k ↦
    ENNReal.measurable_ofReal.comp (measurable_log.comp (hMm k))
  have hVm : ∀ a, Measurable (V a) := fun a ↦ Measurable.iSup fun m ↦
    ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ ↦ by fun_prop)
  -- `E Q ≤ 1`: Ville's inequality for the mixture martingale
  have hEQ : ∫⁻ ω, Q ω ∂ℙ ≤ 1 := by
    refine lintegral_le_one_of_measure_lt_le_exp hQm.aemeasurable fun t ht ↦ ?_
    have hville := hmart.supermartingale.measure_exists_le_le
      (fun k ↦ ae_of_all _ fun ω ↦ (hpos (k + 1) (by omega) ω).le) (exp_pos t)
    refine (measure_mono fun ω hω ↦ ?_).trans (hville.trans (ENNReal.ofReal_le_ofReal ?_))
    · obtain ⟨k, hk⟩ := lt_iSup_iff.1 (show ENNReal.ofReal t < Q ω from hω)
      have hk' := (ENNReal.ofReal_lt_ofReal_iff'.1 hk).1
      exact ⟨k, ((lt_log_iff_exp_lt (hpos (k + 1) (by omega) ω)).1 hk').le⟩
    · rw [exp_neg, ← one_div]
      exact div_le_div_of_nonneg_right (hmean 1 le_rfl) (exp_pos t).le
  have hΘ : ∀ a ∈ Icc wm wp, a ∈ integrableExpSet id 𝔪 := fun a ha ↦ interior_subset (hW ha)
  have hEV : ∀ a ∈ Icc wm wp, ∫⁻ ω, V a ω ∂ℙ ≤ 1 := fun a ha ↦
    lintegral_iSup_sum_llr_le_one 𝔪 (hΘ a ha) (hΘ l hl) hXm hX hXind
  calc ∫⁻ ω, ⨆ (n : ℕ) (_ : n₀ ≤ n), ENNReal.ofReal (G n ω - 1 / 2 * log (n / n₀)) ∂ℙ
      ≤ ∫⁻ ω, (2 * Q ω + ENNReal.ofReal C + V wm ω + V wp ω) ∂ℙ := lintegral_mono hpt
    _ = 2 * ∫⁻ ω, Q ω ∂ℙ + ENNReal.ofReal C + ∫⁻ ω, V wm ω ∂ℙ + ∫⁻ ω, V wp ω ∂ℙ := by
        rw [lintegral_add_right _ (hVm wp), lintegral_add_right _ (hVm wm),
          lintegral_add_right _ measurable_const, lintegral_const_mul _ hQm, lintegral_const,
          measure_univ, mul_one]
    _ ≤ 2 * 1 + ENNReal.ofReal C + 1 + 1 := by
        gcongr ?_ + _ + ?_ + ?_
        · exact mul_le_mul_right hEQ 2
        · exact hEV wm ⟨le_rfl, hw.le⟩
        · exact hEV wp ⟨hw.le, le_rfl⟩
    _ = ENNReal.ofReal (6.16 + log (1 + 2 * r)) := by
        rw [show (6.16 : ℝ) + log (1 + 2 * r) = 4 + C by rw [hC]; ring,
          ENNReal.ofReal_add (by norm_num) hC0, ENNReal.ofReal_ofNat]
        ring

/-- **[INC-P009, Lemma `lem:robbins`(ii)]** Let `W⁻ = [w₋, w₊] ⊆ Θ` with `w₋ < w₊`,
`0 < v₋ ≤ ψ'' ≤ v₊` on `W⁻`, `r = v₊ / v₋`, `λ ∈ W⁻`, `X_1, X_2, …` i.i.d. of law `P_λ`, and
`n₀ > 0` with `n₀ ≥ 8 / (v₋ |W⁻|²)`. Then
`E_λ[sup_{n ≥ n₀} (𝒢_n(λ) - ½ log (n / n₀))₊] ≤ 6.16 + log (1 + 2r)`.

`robbins_expected_excess_of_measurable` applied to a measurable modification of the samples
(`Incognita.P000.exists_measurable_hasLaw`); the supremum is the same almost surely. -/
theorem robbins_expected_excess (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {wm wp : ℝ} (hw : wm < wp)
    (hW : Set.Icc wm wp ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {vm vp : ℝ} (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Set.Icc wm wp, vm ≤ iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t)
    (hvpW : ∀ t ∈ Set.Icc wm wp, iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t ≤ vp)
    {l : ℝ} (hl : l ∈ Set.Icc wm wp)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id l) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) {n₀ : ℝ} (hn₀ : 0 < n₀)
    (hn₀W : 8 / (vm * (wp - wm) ^ 2) ≤ n₀) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let r := vp / vm
    let G : ℕ → Ω → ℝ := fun n ω ↦ ⨆ t : Set.Icc wm wp,
      n * ((t - l) * ((∑ i ∈ Finset.range n, X i ω) / n) - ψ t + ψ l)
    ∫⁻ ω, ⨆ (n : ℕ) (_ : n₀ ≤ n), ENNReal.ofReal (G n ω - 1 / 2 * Real.log (n / n₀)) ∂ℙ ≤
      ENNReal.ofReal (6.16 + Real.log (1 + 2 * r)) := by
  intro ψ r G
  obtain ⟨X', hX'm, hae, hX'ind, hX'⟩ := Incognita.P000.exists_measurable_hasLaw hXind hX
  refine le_of_eq_of_le (lintegral_congr_ae ?_)
    (robbins_expected_excess_of_measurable 𝔪 h𝔪 hw hW hvm hvmW hvpW hl hX'm hX' hX'ind hn₀ hn₀W)
  filter_upwards [hae] with ω hω
  simp only [G, ψ, hω]

end Incognita.P009
