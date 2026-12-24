/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TransferExpFamily
public import Incognita.P009.GaussMixture
public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:robbins`(i): the windowed Robbins mixture martingale

[INC-P009, Lemma `lem:robbins`(i)]: on a window `W⁻ = [w₋, w₊]` of the natural parameters where
`v₋ ≤ ψ'' ≤ v₊`, the mixture `M_n = ∫_{W⁻} e^{n Λ_{x̄_n}(η; λ)} φ_{σ₁}(η - λ) dη` of the likelihood
ratios is a positive martingale with `E M_n ≤ 1`, and, when the maximiser of `Λ_{x̄_n}(·; λ)` over
the window is interior, `M_n ≥ p₁ (1 + r n / n₁)^{-1/2} e^{𝒢_n(λ) (1 - n₁ / n)}`
(`robbins_mixture`).

The proof is the paper's:

* `sub_sub_deriv_mul_le`: Taylor's formula of order one, `v₋ d² / 2 ≤ ψ(x) - ψ(x₀) - ψ'(x₀) d ≤
  v₊ d² / 2` with `d = x - x₀` (from P001's `exists_taylor_of_analyticOnNhd`); it gives the paper's
  bound on the integrand and the position of the estimator;
* `exp_mul_gaussianPDFReal_eq`: the Gaussian integral, as the completion of the square
  `e^{-a (η - t)² / 2} φ_{σ²}(η - λ) = q^{-1/2} e^{-a (t - λ)² / (2q)} φ_{σ²/q}(η - m)`,
  `q = 1 + a σ²`, `m = (λ + a σ² t) / q`;
* `measureReal_Icc_le_intervalIntegral_gaussianPDFReal`: the restriction to the window keeps at
  least `p₁` of the mass of `𝒩(m, s²)` when `m ∈ W⁻` and `s ≤ σ₁`;
* `integral_intervalIntegral_mixture`: the step of the martingale (Fubini's theorem), from
  `integral_exp_mul_expFamily`: `∫ e^{(η - λ) x} dP_λ(x) = e^{ψ(η) - ψ(λ)}`. The martingale
  property is checked step by step, as in `gauss_mixture_martingale`, instead of mixing the
  martingales `d P_η / d P_λ`.
-/

@[expose] public section

open MeasureTheory Real Set

open ProbabilityTheory (gaussianReal gaussianPDFReal gaussianPDFReal_nonneg gaussianPDFReal_pos
  cgf mgf integrableExpSet HasLaw)

open scoped ENNReal NNReal

namespace Incognita.P009

/-- Taylor's formula of order one with the Lagrange remainder: if `f` is analytic on `[a, b]` with
`v₋ ≤ f'' ≤ v₊` there, then `v₋ d² / 2 ≤ f(x) - f(x₀) - f'(x₀) d ≤ v₊ d² / 2`, `d = x - x₀`, for
`x₀, x ∈ [a, b]` (the paper's (`eq:quad`)). -/
lemma sub_sub_deriv_mul_le {f : ℝ → ℝ} {a b vm vp : ℝ} (hf : AnalyticOnNhd ℝ f (Icc a b))
    (hvm : ∀ t ∈ Icc a b, vm ≤ iteratedDeriv 2 f t)
    (hvp : ∀ t ∈ Icc a b, iteratedDeriv 2 f t ≤ vp) {x₀ x : ℝ} (hx₀ : x₀ ∈ Icc a b)
    (hx : x ∈ Icc a b) :
    vm * (x - x₀) ^ 2 / 2 ≤ f x - f x₀ - deriv f x₀ * (x - x₀) ∧
      f x - f x₀ - deriv f x₀ * (x - x₀) ≤ vp * (x - x₀) ^ 2 / 2 := by
  obtain ⟨z, hz, h⟩ :=
    Incognita.P001.exists_taylor_of_analyticOnNhd hf (uIcc_subset_Icc hx₀ hx) 1
  have hz' : z ∈ Icc a b := uIcc_subset_Icc hx₀ hx hz
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, iteratedDeriv_zero,
    iteratedDeriv_one, pow_zero, pow_one, Nat.factorial, Nat.cast_one, Nat.cast_ofNat,
    Nat.succ_eq_add_one, zero_add, Nat.reduceAdd, Nat.reduceMul] at h
  have he : f x - f x₀ - deriv f x₀ * (x - x₀) = iteratedDeriv 2 f z * (x - x₀) ^ 2 / 2 := by
    rw [h]; norm_num; ring
  rw [he]
  have hsq := sq_nonneg (x - x₀)
  constructor <;> nlinarith [hvm z hz', hvp z hz']

/-- **Completing the square** (the Gaussian integral of the proof of [INC-P009, Lemma
`lem:robbins`(i)]): with `q = 1 + a σ²` and `m = (λ + a σ² t) / q`,
`e^{-a (η - t)² / 2} φ_{σ²}(η - λ) = q^{-1/2} e^{-a (t - λ)² / (2q)} φ_{σ²/q}(η - m)`. -/
lemma exp_mul_gaussianPDFReal_eq {a σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (t l η : ℝ) :
    exp (-(a * (η - t) ^ 2 / 2)) * gaussianPDFReal 0 (σ ^ 2).toNNReal (η - l) =
      (√(1 + a * σ ^ 2))⁻¹ * exp (-(a * (t - l) ^ 2 / (2 * (1 + a * σ ^ 2)))) *
        gaussianPDFReal 0 (σ ^ 2 / (1 + a * σ ^ 2)).toNNReal
          (η - (l + a * σ ^ 2 * t) / (1 + a * σ ^ 2)) := by
  have hq : 0 < 1 + a * σ ^ 2 := by positivity
  have hσ2 : 0 < σ ^ 2 := by positivity
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hσ2.le,
    Real.coe_toNNReal _ (div_pos hσ2 hq).le]
  rw [show 2 * π * (σ ^ 2 / (1 + a * σ ^ 2)) = 2 * π * σ ^ 2 / (1 + a * σ ^ 2) by ring,
    sqrt_div' _ hq.le]
  have hS : 0 < √(2 * π * σ ^ 2) := sqrt_pos.2 (by positivity)
  have hQ : 0 < √(1 + a * σ ^ 2) := sqrt_pos.2 hq
  have hpre : (√(1 + a * σ ^ 2))⁻¹ * (√(2 * π * σ ^ 2) / √(1 + a * σ ^ 2))⁻¹ =
      (√(2 * π * σ ^ 2))⁻¹ := by
    field_simp
  have key : -(a * (η - t) ^ 2 / 2) + -(η - l - 0) ^ 2 / (2 * σ ^ 2) =
      -(a * (t - l) ^ 2 / (2 * (1 + a * σ ^ 2))) +
        -(η - (l + a * σ ^ 2 * t) / (1 + a * σ ^ 2) - 0) ^ 2 /
          (2 * (σ ^ 2 / (1 + a * σ ^ 2))) := by
    field_simp
    ring
  calc exp (-(a * (η - t) ^ 2 / 2)) * ((√(2 * π * σ ^ 2))⁻¹ *
        exp (-(η - l - 0) ^ 2 / (2 * σ ^ 2)))
      = (√(2 * π * σ ^ 2))⁻¹ *
          exp (-(a * (η - t) ^ 2 / 2) + -(η - l - 0) ^ 2 / (2 * σ ^ 2)) := by
        rw [exp_add]; ring
    _ = _ := by
        rw [key, exp_add, ← hpre]
        ring

/-- **The restriction to the window** (proof of [INC-P009, Lemma `lem:robbins`(i)]): if
`m ∈ [w₋, w₊]` and `0 < s ≤ σ`, the law `𝒩(m, s²)` gives `[w₋, w₊]` at least the mass
`P(0 ≤ Z ≤ (w₊ - w₋) / (2σ))`, `Z ∼ 𝒩(0, 1)`: one of the halves `[m, m + |W⁻|/2]`,
`[m - |W⁻|/2, m]` lies in the window. -/
lemma measureReal_Icc_le_intervalIntegral_gaussianPDFReal {wm wp m s σ : ℝ}
    (hm : m ∈ Icc wm wp) (hs : 0 < s) (hsσ : s ≤ σ) :
    (gaussianReal 0 1).real (Icc 0 ((wp - wm) / (2 * σ))) ≤
      ∫ η in wm..wp, gaussianPDFReal 0 (s ^ 2).toNNReal (η - m) := by
  have hw : wm ≤ wp := hm.1.trans hm.2
  have hv : (s ^ 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  -- the integral is the mass of the window under `𝒩(m, s²)`
  have hint : ∫ η in wm..wp, gaussianPDFReal 0 (s ^ 2).toNNReal (η - m) =
      (gaussianReal m (s ^ 2).toNNReal).real (Ioc wm wp) := by
    rw [intervalIntegral.integral_of_le hw, measureReal_def,
      ProbabilityTheory.gaussianReal_apply_eq_integral _ hv,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
        fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
    simp_rw [ProbabilityTheory.gaussianPDFReal_sub, zero_add]
  rw [hint]
  -- `𝒩(m, s²)` is the law of `m + c Z` for `c = s` and `c = -s`
  have hlaw : ∀ c : ℝ, c ^ 2 = s ^ 2 →
      HasLaw (fun z ↦ m + c * z) (gaussianReal m (s ^ 2).toNNReal) (gaussianReal 0 1) := by
    intro c hc
    have h := ProbabilityTheory.gaussianReal_const_add
      (ProbabilityTheory.gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) c) m
    convert h using 2
    all_goals first
      | rfl
      | ring1
      | (apply NNReal.eq
         simp [Real.coe_toNNReal _ (sq_nonneg s), hc])
  set c := (wp - wm) / (2 * s) with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) (by positivity)
  have hcσ : (wp - wm) / (2 * σ) ≤ c :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  -- the open interval `(0, c)` is mapped into the window by `z ↦ m + s z` or `z ↦ m - s z`
  have hsub : ∃ c' : ℝ, c' ^ 2 = s ^ 2 ∧ Ioo 0 c ⊆ (fun z ↦ m + c' * z) ⁻¹' Ioc wm wp := by
    by_cases hright : m + (wp - wm) / 2 ≤ wp
    · refine ⟨s, rfl, fun z hz ↦ ?_⟩
      have h1 : s * z < (wp - wm) / 2 := by
        have := hz.2; rw [hc, lt_div_iff₀ (by positivity)] at this; linarith
      have h2 : 0 < s * z := mul_pos hs hz.1
      constructor <;> linarith [hm.1]
    · refine ⟨-s, by ring, fun z hz ↦ ?_⟩
      have h1 : s * z < (wp - wm) / 2 := by
        have := hz.2; rw [hc, lt_div_iff₀ (by positivity)] at this; linarith
      have h2 : 0 < s * z := mul_pos hs hz.1
      constructor <;> nlinarith [hm.2]
  obtain ⟨c', hc', hsub⟩ := hsub
  have hN := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0)
    (v := 1) one_ne_zero
  calc (gaussianReal 0 1).real (Icc 0 ((wp - wm) / (2 * σ)))
      ≤ (gaussianReal 0 1).real (Icc 0 c) := measureReal_mono (Icc_subset_Icc le_rfl hcσ)
    _ = (gaussianReal 0 1).real (Ioo 0 c) := by
        rw [measureReal_def, measureReal_def, measure_congr Ioo_ae_eq_Icc]
    _ ≤ (gaussianReal 0 1).real ((fun z ↦ m + c' * z) ⁻¹' Ioc wm wp) := measureReal_mono hsub
    _ = (gaussianReal m (s ^ 2).toNNReal).real (Ioc wm wp) := by
        rw [← (hlaw c' hc').map_eq, map_measureReal_apply (by fun_prop) measurableSet_Ioc]

/-- `∫ e^{(η - λ) x} dP_λ(x) = e^{ψ(η) - ψ(λ)}` for natural parameters `λ` and `η`, and the
integrand is integrable (LMLExplore's `mgf_expFamily`). -/
lemma integral_exp_mul_expFamily (𝔪 : Measure ℝ) [NeZero 𝔪] {l η : ℝ}
    (hl : l ∈ integrableExpSet id 𝔪) (hη : η ∈ integrableExpSet id 𝔪) :
    Integrable (fun x ↦ exp ((η - l) * x)) (𝔪.expFamily id l) ∧
      ∫ x, exp ((η - l) * x) ∂𝔪.expFamily id l = exp (cgf id 𝔪 η - cgf id 𝔪 l) := by
  have hi : Integrable (fun x ↦ exp ((η - l) * id x)) (𝔪.expFamily id l) :=
    (Measure.integrable_exp_mul_expFamily_iff hl).2 (by simpa using hη)
  refine ⟨hi, ?_⟩
  have h := Measure.mgf_expFamily (ρ := 𝔪) (T := id) (η := l) (t := η - l)
  simp only [mgf, id, add_sub_cancel] at h
  rw [h, exp_sub, ProbabilityTheory.exp_cgf hη, ProbabilityTheory.exp_cgf hl]
  rfl

/-- **The step of the mixture** (Fubini's theorem): if `∫ e^{(η - λ) x} dμ(x) = e^{c(η)}` for
`η ∈ [w₋, w₊]`, then, for every `a` and `s`,
`∫ (∫_{w₋}^{w₊} e^{(η - λ)(s + x) - a c(η)} φ(η) dη) dμ(x) =
∫_{w₋}^{w₊} e^{(η - λ) s - (a - 1) c(η)} φ(η) dη`. -/
lemma integral_intervalIntegral_mixture {μ : Measure ℝ} [IsProbabilityMeasure μ] {wm wp l : ℝ}
    (hw : wm ≤ wp) {c φ : ℝ → ℝ} (hc : Continuous c) (hφ : Continuous φ)
    (hint : ∀ η ∈ Icc wm wp, Integrable (fun x ↦ exp ((η - l) * x)) μ)
    (hmgf : ∀ η ∈ Icc wm wp, ∫ x, exp ((η - l) * x) ∂μ = exp (c η)) (a s : ℝ) :
    ∫ x, (∫ η in wm..wp, exp ((η - l) * (s + x) - a * c η) * φ η) ∂μ =
      ∫ η in wm..wp, exp ((η - l) * s - (a - 1) * c η) * φ η := by
  set g : ℝ × ℝ → ℝ := fun p ↦ exp ((p.2 - l) * (s + p.1) - a * c p.2) * φ p.2 with hg
  have hsplit : ∀ x η, exp ((η - l) * (s + x) - a * c η) * φ η =
      exp ((η - l) * s - a * c η) * φ η * exp ((η - l) * x) := by
    intro x η
    rw [mul_right_comm, ← exp_add]
    ring_nf
  have hexp : ∀ η, exp ((η - l) * s - a * c η) * exp (c η) =
      exp ((η - l) * s - (a - 1) * c η) := by
    intro η
    rw [← exp_add]
    ring_nf
  have hgint : Integrable g (μ.prod (volume.restrict (Ioc wm wp))) := by
    refine (integrable_prod_iff' (Continuous.aestronglyMeasurable (by fun_prop))).2 ⟨?_, ?_⟩
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun η hη ↦ ?_
      simp only [hg, hsplit]
      exact (hint η (Ioc_subset_Icc_self hη)).const_mul _
    · have hcont : Continuous fun η ↦ exp ((η - l) * s - (a - 1) * c η) * |φ η| := by fun_prop
      refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
        (fun η hη ↦ ?_) measurableSet_Ioc
      simp only [hg, hsplit, norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      rw [integral_const_mul, hmgf η (Ioc_subset_Icc_self hη), mul_right_comm, hexp]
  rw [intervalIntegral.integral_of_le hw]
  simp_rw [intervalIntegral.integral_of_le hw]
  rw [show (fun x ↦ ∫ η in Ioc wm wp, exp ((η - l) * (s + x) - a * c η) * φ η) =
      fun x ↦ ∫ η, g (x, η) ∂volume.restrict (Ioc wm wp) from rfl,
    integral_integral_swap hgint]
  refine setIntegral_congr_fun measurableSet_Ioc fun η hη ↦ ?_
  simp only [hg, hsplit]
  rw [integral_const_mul, hmgf η (Ioc_subset_Icc_self hη), mul_right_comm, hexp]

/-- **The lower bound (`eq:robbins-K1`) of [INC-P009, Lemma `lem:robbins`(i)]**, for a fixed sample
mean `x`: if `ψ` is analytic on `W⁻ = [w₋, w₊]` with `0 < v₋ ≤ ψ'' ≤ v₊` there, `λ ∈ W⁻`, `n > 0`,
`n₁ > 0`, and `Λ_x(·; λ) = (· - λ) x - ψ(·) + ψ(λ)` attains its maximum over `W⁻` at an interior
point `t`, then, with `𝒢 = sup_{W⁻} n Λ_x(·; λ)`, `σ₁ = (n₁ v₋)^{-1/2}` and
`p₁ = P(0 ≤ Z ≤ |W⁻| √(n₁ v₋) / 2)`,
`p₁ (1 + r n / n₁)^{-1/2} e^{𝒢 (1 - n₁ / n)} ≤ ∫_{W⁻} e^{n Λ_x(η; λ)} φ_{σ₁}(η - λ) dη`. -/
lemma mixture_lower_of_isMaxOn {ψ : ℝ → ℝ} {wm wp vm vp l : ℝ}
    (hψ : AnalyticOnNhd ℝ ψ (Icc wm wp)) (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Icc wm wp, vm ≤ iteratedDeriv 2 ψ t)
    (hvpW : ∀ t ∈ Icc wm wp, iteratedDeriv 2 ψ t ≤ vp) (hl : l ∈ Icc wm wp)
    {n n₁ x : ℝ} (hn : 0 < n) (hn₁ : 0 < n₁) {t : ℝ} (ht : t ∈ Ioo wm wp)
    (hmax : ∀ t' ∈ Icc wm wp, (t' - l) * x - ψ t' + ψ l ≤ (t - l) * x - ψ t + ψ l) :
    (gaussianReal 0 1).real (Icc 0 ((wp - wm) * √(n₁ * vm) / 2)) *
        (1 + vp / vm * n / n₁) ^ (-(1 / 2) : ℝ) *
        exp ((⨆ t' : Icc wm wp, n * ((t' - l) * x - ψ t' + ψ l)) * (1 - n₁ / n)) ≤
      ∫ η in wm..wp, exp (n * ((η - l) * x - ψ η + ψ l)) *
        gaussianPDFReal 0 (((n₁ * vm) ^ (-(1 / 2) : ℝ)) ^ 2).toNNReal (η - l) := by
  set Λ : ℝ → ℝ := fun t' ↦ (t' - l) * x - ψ t' + ψ l with hΛ
  set σ₁ := (n₁ * vm) ^ (-(1 / 2) : ℝ) with hσ₁
  set p₁ := (gaussianReal 0 1).real (Icc 0 ((wp - wm) * √(n₁ * vm) / 2)) with hp₁
  have htI : t ∈ Icc wm wp := Ioo_subset_Icc_self ht
  have hw : wm ≤ wp := hl.1.trans hl.2
  have hnv : 0 < n₁ * vm := mul_pos hn₁ hvm
  -- the first-order condition `x = ψ'(t)`
  have hderiv : x = deriv ψ t := by
    have hloc : IsLocalMax Λ t :=
      IsMaxOn.isLocalMax (fun t' ht' ↦ hmax t' ht') (Icc_mem_nhds ht.1 ht.2)
    have hψd : HasDerivAt ψ (deriv ψ t) t := (hψ t htI).differentiableAt.hasDerivAt
    have hd : HasDerivAt Λ (1 * x - deriv ψ t) t :=
      ((((hasDerivAt_id t).sub_const l).mul_const x).sub hψd).add_const (ψ l)
    have := hloc.hasDerivAt_eq_zero hd
    linarith
  -- `𝒢 = n Λ(t)`
  have : Nonempty (Icc wm wp) := ⟨⟨t, htI⟩⟩
  have hbdd : BddAbove (Set.range fun t' : Icc wm wp ↦ n * Λ t') :=
    ⟨n * Λ t, by rintro _ ⟨t', rfl⟩; exact mul_le_mul_of_nonneg_left (hmax t' t'.property) hn.le⟩
  have hG : (⨆ t' : Icc wm wp, n * Λ t') = n * Λ t :=
    le_antisymm (ciSup_le fun t' ↦ mul_le_mul_of_nonneg_left (hmax t' t'.property) hn.le)
      (le_ciSup hbdd ⟨t, htI⟩)
  rw [show (⨆ t' : Icc wm wp, n * ((t' - l) * x - ψ t' + ψ l)) = ⨆ t' : Icc wm wp, n * Λ t'
    from rfl, hG]
  set G := n * Λ t with hGdef
  -- the integrand: `n Λ(η) ≥ 𝒢 - n v₊ (η - t)² / 2`
  have hint_lb : ∀ η ∈ Icc wm wp, G - n * vp * (η - t) ^ 2 / 2 ≤ n * Λ η := by
    intro η hη
    have h := (sub_sub_deriv_mul_le hψ hvmW hvpW htI hη).2
    have : Λ t - Λ η = ψ η - ψ t - deriv ψ t * (η - t) := by
      simp only [hΛ, hderiv]; ring
    have h2 : n * (Λ t - Λ η) ≤ n * (vp * (η - t) ^ 2 / 2) := by
      rw [this]; exact mul_le_mul_of_nonneg_left h hn.le
    simp only [hGdef]
    nlinarith
  -- the position of the estimator: `n v₋ (t - λ)² / 2 ≤ 𝒢`
  have hpos : n * vm * (t - l) ^ 2 / 2 ≤ G := by
    have h := (sub_sub_deriv_mul_le hψ hvmW hvpW htI hl).1
    have : Λ t = ψ l - ψ t - deriv ψ t * (l - t) := by
      simp only [hΛ, hderiv]; ring
    have h2 : n * (vm * (l - t) ^ 2 / 2) ≤ n * Λ t := by
      rw [this]; exact mul_le_mul_of_nonneg_left h hn.le
    simp only [hGdef]
    nlinarith [sq_nonneg (l - t), sq_nonneg (t - l)]
  have hG0 : 0 ≤ G := le_trans (by positivity) hpos
  have hvmp : vm ≤ vp := (hvmW t htI).trans (hvpW t htI)
  have hvp : 0 < vp := hvm.trans_le hvmp
  -- `σ₁² = 1 / (n₁ v₋)` and `a σ₁² = r n / n₁` with `a = n v₊`
  have hσpos : 0 < σ₁ := rpow_pos_of_pos hnv _
  have hσ2 : σ₁ ^ 2 = (n₁ * vm)⁻¹ := by
    rw [hσ₁, ← rpow_natCast, ← rpow_mul hnv.le,
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, rpow_neg_one]
  set a := n * vp with ha
  have ha0 : 0 ≤ a := by positivity
  set q := 1 + a * σ₁ ^ 2 with hq
  have hq' : q = 1 + vp / vm * n / n₁ := by
    rw [hq, hσ2, ha]; field_simp
  have hq0 : 0 < q := by positivity
  have hq1 : 1 ≤ √q := by
    rw [one_le_sqrt]; simp only [hq]; nlinarith [sq_nonneg σ₁]
  -- the factor `(1 + r n / n₁)^{-1/2} = q^{-1/2}`
  have hfac : (1 + vp / vm * n / n₁) ^ (-(1 / 2) : ℝ) = (√q)⁻¹ := by
    rw [← hq', sqrt_eq_rpow, rpow_neg hq0.le]
  -- the exponent: `a (t - λ)² / (2q) ≤ 𝒢 n₁ / n`
  have hexp : a * (t - l) ^ 2 / (2 * q) ≤ G * (n₁ / n) := by
    set d := (t - l) ^ 2 with hd
    have hd0 : 0 ≤ d := sq_nonneg _
    have h1 : n * vp * d * n ≤ 2 * G * vp * n / vm := by
      rw [le_div_iff₀ hvm]
      have : n * vm * d ≤ 2 * G := by linarith
      nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ vp * n)]
    rw [div_le_iff₀ (by positivity), hq', ha]
    have e : G * (n₁ / n) * (2 * (1 + vp / vm * n / n₁)) = 2 * G * n₁ / n + 2 * G * vp / vm := by
      field_simp
    rw [e, ← sub_nonneg]
    have e2 : 2 * G * n₁ / n + 2 * G * vp / vm - n * vp * d =
        2 * G * n₁ / n + (2 * G * vp * n / vm - n * vp * d * n) / n := by
      field_simp
      ring
    rw [e2]
    have : 0 ≤ 2 * G * n₁ / n := by positivity
    have : 0 ≤ (2 * G * vp * n / vm - n * vp * d * n) / n := div_nonneg (by linarith) hn.le
    linarith
  -- the Gaussian integral, restricted to the window
  set m := (l + a * σ₁ ^ 2 * t) / q with hm
  have hmI : m ∈ Icc wm wp := by
    have hconv : m = (1 / q) * l + (a * σ₁ ^ 2 / q) * t := by rw [hm]; ring
    have hsum : 1 / q + a * σ₁ ^ 2 / q = 1 := by rw [hq]; field_simp
    have h1 : 0 ≤ 1 / q := by positivity
    have h2 : 0 ≤ a * σ₁ ^ 2 / q := by positivity
    constructor <;> rw [hconv]
    · calc wm = (1 / q) * wm + (a * σ₁ ^ 2 / q) * wm := by rw [← add_mul, hsum, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hl.1 h1)
            (mul_le_mul_of_nonneg_left htI.1 h2)
    · calc _ ≤ (1 / q) * wp + (a * σ₁ ^ 2 / q) * wp :=
            add_le_add (mul_le_mul_of_nonneg_left hl.2 h1) (mul_le_mul_of_nonneg_left htI.2 h2)
        _ = wp := by rw [← add_mul, hsum, one_mul]
  set s := σ₁ / √q with hs
  have hs0 : 0 < s := by positivity
  have hsσ : s ≤ σ₁ := div_le_self hσpos.le hq1
  have hs2 : s ^ 2 = σ₁ ^ 2 / q := by rw [hs, div_pow, sq_sqrt hq0.le]
  have hwin : p₁ ≤ ∫ η in wm..wp, gaussianPDFReal 0 (s ^ 2).toNNReal (η - m) := by
    have h := measureReal_Icc_le_intervalIntegral_gaussianPDFReal hmI hs0 hsσ
    have e : (wp - wm) / (2 * σ₁) = (wp - wm) * √(n₁ * vm) / 2 := by
      rw [hσ₁, sqrt_eq_rpow, rpow_neg hnv.le]
      field_simp
    rwa [e] at h
  have hgauss : p₁ * ((√q)⁻¹ * exp (-(a * (t - l) ^ 2 / (2 * q)))) ≤
      ∫ η in wm..wp, exp (-(a * (η - t) ^ 2 / 2)) *
        gaussianPDFReal 0 (σ₁ ^ 2).toNNReal (η - l) := by
    simp_rw [exp_mul_gaussianPDFReal_eq ha0 hσpos t l]
    rw [intervalIntegral.integral_const_mul, ← hq, ← hm, ← hs2, mul_comm p₁]
    exact mul_le_mul_of_nonneg_left hwin (by positivity)
  -- the integrals are continuous on the window
  have hφc : Continuous fun η ↦ gaussianPDFReal 0 (σ₁ ^ 2).toNNReal (η - l) := by
    simp only [gaussianPDFReal]; fun_prop
  have hψc : ContinuousOn ψ (Icc wm wp) := hψ.continuousOn
  have hii : IntervalIntegrable (fun η ↦ exp (n * Λ η) *
      gaussianPDFReal 0 (σ₁ ^ 2).toNNReal (η - l)) volume wm wp := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hw]
    have : ContinuousOn Λ (Icc wm wp) := by
      simp only [hΛ]; fun_prop
    exact ((this.const_smul n).rexp).mul hφc.continuousOn
  have hii' : IntervalIntegrable (fun η ↦ exp G * (exp (-(a * (η - t) ^ 2 / 2)) *
      gaussianPDFReal 0 (σ₁ ^ 2).toNNReal (η - l))) volume wm wp := by
    refine (Continuous.intervalIntegrable ?_ _ _)
    exact continuous_const.mul
      ((by fun_prop : Continuous fun η ↦ exp (-(a * (η - t) ^ 2 / 2))).mul hφc)
  calc p₁ * (1 + vp / vm * n / n₁) ^ (-(1 / 2) : ℝ) * exp (G * (1 - n₁ / n))
      = exp G * (p₁ * ((√q)⁻¹ * exp (-(G * (n₁ / n))))) := by
        rw [hfac, mul_sub, mul_one, sub_eq_add_neg, exp_add]; ring
    _ ≤ exp G * (p₁ * ((√q)⁻¹ * exp (-(a * (t - l) ^ 2 / (2 * q))))) := by
        gcongr
    _ ≤ exp G * ∫ η in wm..wp, exp (-(a * (η - t) ^ 2 / 2)) *
          gaussianPDFReal 0 (σ₁ ^ 2).toNNReal (η - l) := by gcongr
    _ = ∫ η in wm..wp, exp G * (exp (-(a * (η - t) ^ 2 / 2)) *
          gaussianPDFReal 0 (σ₁ ^ 2).toNNReal (η - l)) :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ η in wm..wp, exp (n * Λ η) * gaussianPDFReal 0 (σ₁ ^ 2).toNNReal (η - l) := by
        refine intervalIntegral.integral_mono_on hw hii' hii fun η hη ↦ ?_
        rw [← mul_assoc, ← exp_add]
        refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (gaussianPDFReal_nonneg _ _ _)
        have := hint_lb η hη
        simp only [ha] at this ⊢
        linarith

/-- **[INC-P009, Lemma `lem:robbins`(i)]** Let `W⁻ = [w₋, w₊] ⊆ Θ` with `w₋ < w₊`,
`0 < v₋ ≤ ψ'' ≤ v₊` on `W⁻`, `r = v₊ / v₋`, `λ ∈ W⁻`, `X_1, X_2, …` i.i.d. of law `P_λ`, `n₁ > 0`,
`σ₁ = (n₁ v₋)^{-1/2}`, `p₁ = P(0 ≤ Z ≤ |W⁻| √(n₁ v₋) / 2)` and
`M_n = ∫_{W⁻} e^{n Λ_{x̄_n}(η; λ)} φ_{σ₁}(η - λ) dη`. Then `M_n > 0` and `E M_n ≤ 1` for `n ≥ 1`,
`(M_{k+1})_k` is a martingale for the natural filtration of `(S_{k+1})_k`, and, when the maximiser
of `Λ_{x̄_n}(·; λ)` over `W⁻` is interior, `M_n ≥ p₁ (1 + r n / n₁)^{-1/2} e^{𝒢_n(λ) (1 - n₁ / n)}`.

The martingale property is checked step by step: `M_n = F_n(S_n)` with
`F_n(s) = ∫_{W⁻} e^{(η - λ) s - n (ψ(η) - ψ(λ))} φ_{σ₁}(η - λ) dη`, and
`∫ F_{n+1}(s + x) dP_λ(x) = F_n(s)` (`integral_intervalIntegral_mixture`); the lower bound is
`mixture_lower_of_isMaxOn`. The non-degeneracy and the σ-finiteness of `𝔪` are not used. -/
@[nolint unusedArguments]
theorem robbins_mixture (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (_h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {wm wp : ℝ} (hw : wm < wp)
    (hW : Set.Icc wm wp ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {vm vp : ℝ} (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Set.Icc wm wp, vm ≤ iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t)
    (hvpW : ∀ t ∈ Set.Icc wm wp, iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) t ≤ vp)
    {l : ℝ} (hl : l ∈ Set.Icc wm wp)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id l) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) {n₁ : ℝ} (hn₁ : 0 < n₁) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let r := vp / vm
    let Λ : ℝ → ℝ → ℝ := fun x t ↦ (t - l) * x - ψ t + ψ l
    let G : ℕ → Ω → ℝ := fun n ω ↦ ⨆ t : Set.Icc wm wp,
      n * Λ ((∑ i ∈ Finset.range n, X i ω) / n) t
    let σ₁ := (n₁ * vm) ^ (-(1 / 2) : ℝ)
    let p₁ := (ProbabilityTheory.gaussianReal 0 1).real
      (Set.Icc 0 ((wp - wm) * √(n₁ * vm) / 2))
    let M : ℕ → Ω → ℝ := fun n ω ↦ ∫ η in wm..wp,
      Real.exp (n * Λ ((∑ i ∈ Finset.range n, X i ω) / n) η) *
        ProbabilityTheory.gaussianPDFReal 0 (σ₁ ^ 2).toNNReal (η - l)
    (∀ n : ℕ, 1 ≤ n → ∀ ω, 0 < M n ω) ∧
      MeasureTheory.Martingale (fun k ↦ M (k + 1))
        (MeasureTheory.Filtration.natural (fun k ω ↦ ∑ i ∈ Finset.range (k + 1), X i ω)
          fun k ↦ (Finset.measurable_sum (Finset.range (k + 1)) fun i _ ↦ hXm i).stronglyMeasurable)
        ℙ ∧
      (∀ n : ℕ, 1 ≤ n → ∫ ω, M n ω ∂ℙ ≤ 1) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ ω,
        (∃ t ∈ Set.Ioo wm wp, ∀ t' ∈ Set.Icc wm wp,
          Λ ((∑ i ∈ Finset.range n, X i ω) / n) t' ≤ Λ ((∑ i ∈ Finset.range n, X i ω) / n) t) →
        p₁ * (1 + r * n / n₁) ^ (-(1 / 2) : ℝ) * Real.exp (G n ω * (1 - n₁ / n)) ≤ M n ω := by
  intro ψ r Λ G σ₁ p₁ M
  have hw' : wm ≤ wp := hw.le
  have hΘ : ∀ η ∈ Icc wm wp, η ∈ integrableExpSet id 𝔪 := fun η hη ↦ interior_subset (hW hη)
  have hlΘ : l ∈ integrableExpSet id 𝔪 := hΘ l hl
  have hψan : AnalyticOnNhd ℝ ψ (Icc wm wp) := ProbabilityTheory.analyticOnNhd_cgf.mono hW
  have hψc : ContinuousOn ψ (Icc wm wp) := hψan.continuousOn
  have : IsProbabilityMeasure (𝔪.expFamily id l) := Measure.isProbabilityMeasure_expFamily hlΘ
  -- a continuous extension of `ψ` outside the window
  set ψt : ℝ → ℝ := fun η ↦ ψ (max wm (min wp η)) with hψt
  have hψtc : Continuous ψt :=
    hψc.comp_continuous (by fun_prop) fun η ↦ ⟨le_max_left _ _, max_le hw' (min_le_left _ _)⟩
  have hψtI : ∀ η ∈ Icc wm wp, ψt η = ψ η := fun η hη ↦ by
    simp only [hψt, min_eq_right hη.2, max_eq_right hη.1]
  have hnv : 0 < n₁ * vm := mul_pos hn₁ hvm
  have hσ : 0 < σ₁ := rpow_pos_of_pos hnv _
  have hv : (σ₁ ^ 2).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  set φ : ℝ → ℝ := fun η ↦ gaussianPDFReal 0 (σ₁ ^ 2).toNNReal (η - l) with hφ
  have hφc : Continuous φ := by simp only [hφ, gaussianPDFReal]; fun_prop
  -- `M_n = F_n(S_n)`
  set S : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, X i ω with hS
  have hSm : ∀ n, Measurable (S n) := fun n ↦ Finset.measurable_sum _ fun i _ ↦ hXm i
  set F : ℕ → ℝ → ℝ := fun k s ↦
    ∫ η in wm..wp, exp ((η - l) * s - k * (ψt η - ψ l)) * φ η with hF
  have hMF : ∀ n, 1 ≤ n → ∀ ω, M n ω = F n (S n ω) := by
    intro n hn ω
    have hn' : (n : ℝ) ≠ 0 := by positivity
    refine intervalIntegral.integral_congr fun η hη ↦ ?_
    rw [uIcc_of_le hw'] at hη
    simp only [Λ, hψtI η hη, hφ]
    rw [show (n : ℝ) * ((η - l) * (S n ω / n) - ψ η + ψ l) =
      (η - l) * S n ω - n * (ψ η - ψ l) by field_simp; ring]
  have hFc : ∀ k, Continuous (F k) := fun k ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
  -- the step of the mixture
  have hstep : ∀ k s, ∫ x, F (k + 1) (s + x) ∂(𝔪.expFamily id l) = F k s := by
    intro k s
    have h := integral_intervalIntegral_mixture (μ := 𝔪.expFamily id l) hw'
      (c := fun η ↦ ψt η - ψ l) (by fun_prop) hφc
      (fun η hη ↦ (integral_exp_mul_expFamily 𝔪 hlΘ (hΘ η hη)).1)
      (fun η hη ↦ by rw [(integral_exp_mul_expFamily 𝔪 hlΘ (hΘ η hη)).2, hψtI η hη])
      ((k + 1 : ℕ) : ℝ) s
    rw [show ((k + 1 : ℕ) : ℝ) - 1 = k by push_cast; ring] at h
    exact h
  -- integrability: `F_n(s) ≤ |W⁻| C (e^{(w₋ - λ) s} + e^{(w₊ - λ) s})`
  have hint : ∀ n, 1 ≤ n → Integrable (M n) ℙ := by
    intro n hn
    rw [show M n = fun ω ↦ F n (S n ω) from funext (hMF n hn)]
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := wm) (b := wp)).exists_bound_of_continuousOn
      (f := fun η ↦ exp (-(n * (ψt η - ψ l))) * φ η) (by fun_prop : Continuous _).continuousOn
    have hbound : ∀ s, ‖F n s‖ ≤ (wp - wm) * C * (exp ((wm - l) * s) + exp ((wp - l) * s)) := by
      intro s
      have hnn : 0 ≤ F n s := intervalIntegral.integral_nonneg hw' fun η _ ↦
        mul_nonneg (exp_pos _).le (gaussianPDFReal_nonneg _ _ _)
      rw [Real.norm_of_nonneg hnn]
      calc F n s ≤ ∫ _ in wm..wp, C * (exp ((wm - l) * s) + exp ((wp - l) * s)) := by
            refine intervalIntegral.integral_mono_on hw'
              (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
              fun η hη ↦ ?_
            have h1 := hC η hη
            rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (gaussianPDFReal_nonneg _ _ _))]
              at h1
            have h2 : exp ((η - l) * s) ≤ exp ((wm - l) * s) + exp ((wp - l) * s) := by
              rcases le_total 0 s with hs | hs
              · exact (exp_le_exp.2 (by nlinarith [hη.2])).trans
                  (le_add_of_nonneg_left (exp_pos _).le)
              · exact (exp_le_exp.2 (by nlinarith [hη.1])).trans
                  (le_add_of_nonneg_right (exp_pos _).le)
            calc exp ((η - l) * s - n * (ψt η - ψ l)) * φ η =
                exp ((η - l) * s) * (exp (-(n * (ψt η - ψ l))) * φ η) := by
                  rw [sub_eq_add_neg, exp_add]; ring
              _ ≤ (exp ((wm - l) * s) + exp ((wp - l) * s)) * C :=
                  mul_le_mul h2 h1 (mul_nonneg (exp_pos _).le (gaussianPDFReal_nonneg _ _ _))
                    (by positivity)
              _ = C * (exp ((wm - l) * s) + exp ((wp - l) * s)) := by ring
        _ = (wp - wm) * C * (exp ((wm - l) * s) + exp ((wp - l) * s)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hie : ∀ w ∈ Icc wm wp, Integrable (fun ω ↦ exp ((w - l) * S n ω)) ℙ := by
      intro w hwI
      have h := ProbabilityTheory.iIndepFun.integrable_exp_mul_sum_of_hasLaw_expFamily
        (s := Finset.range n) (t := w - l) hXind measurable_id.aemeasurable (fun i _ ↦ hX i) hlΘ
        (by simpa using hΘ w hwI)
      simpa [S] using h
    exact Integrable.mono' (((hie wm ⟨le_rfl, hw'⟩).add (hie wp ⟨hw', le_rfl⟩)).const_mul
      ((wp - wm) * C)) ((hFc n).measurable.comp (hSm n)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ hbound (S n ω))
  -- the filtration and the independence of the next sample
  set ℱ := Filtration.natural (fun k ω ↦ ∑ i ∈ Finset.range (k + 1), X i ω)
    (fun k ↦ (Finset.measurable_sum (Finset.range (k + 1)) fun i _ ↦ hXm i).stronglyMeasurable)
    with hℱ
  have hadapt : ∀ k, Measurable[ℱ k] (S (k + 1)) := fun k ↦
    (Filtration.stronglyAdapted_natural
      (fun k ↦ (Finset.measurable_sum (Finset.range (k + 1)) fun i _ ↦ hXm i).stronglyMeasurable)
      k).measurable
  have hindep : ∀ k, ProbabilityTheory.Indep (MeasurableSpace.comap (X (k + 1)) inferInstance)
      (ℱ k) ℙ := by
    intro k
    have hi := (ProbabilityTheory.iIndepFun_iff_iIndep _ X ℙ).1 hXind
    have h := ProbabilityTheory.indep_iSup_of_disjoint (fun i ↦ (hXm i).comap_le) hi
      (S := {k + 1}) (T := {i | i < k + 1}) (Set.disjoint_singleton_left.2 (by simp))
    rw [iSup_singleton] at h
    refine ProbabilityTheory.indep_of_indep_of_le_right h ?_
    refine iSup₂_le fun j hj ↦ Measurable.comap_le ?_
    refine Finset.measurable_sum _ fun i hi ↦ Measurable.of_comap_le ?_
    exact le_iSup₂ (f := fun i (_ : i ∈ {i | i < k + 1}) ↦
      MeasurableSpace.comap (X i) inferInstance)
      i (show i < k + 1 from lt_of_lt_of_le (Finset.mem_range.1 hi) (Nat.succ_le_succ hj))
  have hmart : Martingale (fun k ↦ M (k + 1)) ℱ ℙ := by
    refine martingale_nat (fun k ↦ ?_) (fun k ↦ hint (k + 1) (by omega)) (fun k ↦ ?_)
    · rw [show M (k + 1) = fun ω ↦ F (k + 1) (S (k + 1) ω) from funext (hMF (k + 1) (by omega))]
      exact (hFc (k + 1)).comp_stronglyMeasurable (hadapt k).stronglyMeasurable
    · set f : ℝ × ℝ → ℝ := fun p ↦ F (k + 1 + 1) (p.1 + p.2) with hf
      have hMs : M (k + 1 + 1) = fun ω ↦ f (S (k + 1) ω, X (k + 1) ω) := by
        funext ω
        rw [hMF _ (by omega)]
        simp only [hf, hS, Finset.sum_range_succ]
      have hst := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep (ℱ.le k)
        (hadapt k) (hXm (k + 1)) (hindep k) (f := f)
        ((hFc (k + 1 + 1)).comp continuous_add).stronglyMeasurable
        (hMs ▸ hint (k + 1 + 1) (by omega))
      rw [hMs]
      refine (hst.trans (ae_of_all _ fun ω ↦ ?_)).symm
      simp only [hf]
      rw [(hX (k + 1)).map_eq, hstep (k + 1) (S (k + 1) ω), hMF (k + 1) (by omega)]
  refine ⟨fun n hn ω ↦ ?_, hmart, fun n hn ↦ ?_, fun n hn ω ⟨t, ht, hmax⟩ ↦ ?_⟩
  · -- positivity
    rw [hMF n hn ω]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun η _ ↦ mul_pos (exp_pos _) (gaussianPDFReal_pos _ _ _ hv)) hw
  · -- `E M_n = E M_1 = ∫_{W⁻} φ_{σ₁}(η - λ) dη ≤ 1`
    have h1 : ∫ ω, M 1 ω ∂ℙ ≤ 1 := by
      rw [show M 1 = F 1 ∘ X 0 from funext fun ω ↦ by
        rw [hMF 1 le_rfl]; simp [hS]]
      rw [(hX 0).integral_comp (hFc 1).aestronglyMeasurable]
      have h0 := hstep 0 0
      simp only [zero_add] at h0
      rw [h0]
      simp only [hF, hφ, mul_zero, Nat.cast_zero, zero_mul, sub_zero, exp_zero, one_mul]
      rw [intervalIntegral.integral_of_le hw']
      simp_rw [ProbabilityTheory.gaussianPDFReal_sub, zero_add]
      calc ∫ η in Ioc wm wp, gaussianPDFReal l (σ₁ ^ 2).toNNReal η
          ≤ ∫ η, gaussianPDFReal l (σ₁ ^ 2).toNNReal η :=
            setIntegral_le_integral (ProbabilityTheory.integrable_gaussianPDFReal _ _)
              (ae_of_all _ (gaussianPDFReal_nonneg _ _))
        _ = 1 := ProbabilityTheory.integral_gaussianPDFReal_eq_one l hv
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := hmart.setIntegral_eq (Nat.zero_le k) MeasurableSet.univ
    simp only [setIntegral_univ, zero_add] at h
    rw [← h]
    exact h1
  · -- the lower bound
    exact mixture_lower_of_isMaxOn hψan hvm hvmW hvpW hl (by positivity) hn₁ ht hmax

end Incognita.P009
