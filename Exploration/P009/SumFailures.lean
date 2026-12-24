/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.GaussianTails
public import Incognita.P009.MillsBound
public import LMLExplore.Analysis.Real.Sqrt
public import Mathlib.Probability.HasLawExists

/-! # P009, `lem:sum-failures`: the sum of the failure probabilities of the restricted index

Draft (not reviewed, namespace `Incognita.Exploration.P009`): complete proof of
`Incognita.Statements.P009.sum_failures`, kept here only because of the size limit of the pull
request of `mills_bound` and `mills_gaussian_zone`. The next proof pull request moves it to
`Incognita/P009/SumFailures.lean`, in the namespace `Incognita.P009`.

`sum_failures` [INC-P009, Lemma `lem:sum-failures`]: `I(w, θ) ∑_{n ≥ 1} P_θ(U^ℓ_n < w)` is at most
`A_F e^{-ℓ} ℓ^{-3/2}`. As in the paper, each probability is `e^{-ℓ} e^{-D_n} Q_n`
(`mills_identity`), bounded in the Gaussian zone by `mills_gaussian_zone` and in the restricted zone
by `mills_bound` and `mills_restricted_zone` (`prob_failure_le`); the counts of the Gaussian zone
are summed with `∑_{n ≥ 1} e^{-α √n} ≤ 2 / α²`, those of the restricted zone, `n ≤ ℓ / I(a₁, w)`,
with `∑_{n ≤ N} n^{-1/2} ≤ 2 √N`.
-/

@[expose] public section

open MeasureTheory

namespace Incognita.Exploration.P009

open Incognita.P009

section Elementary

open Real

/-- `∑_{n = 1}^N e^{-α √n} ≤ 2 / α²` for `α > 0`. -/
private lemma sum_range_exp_neg_mul_sqrt_le_two_div {α : ℝ} (hα : 0 < α) (N : ℕ) :
    ∑ n ∈ Finset.range N, exp (-(α * √((n : ℝ) + 1))) ≤ 2 / α ^ 2 := by
  obtain ⟨hs, h⟩ := tsum_exp_neg_mul_sqrt_le hα
  refine (hs.sum_le_tsum _ fun n _ ↦ (exp_pos _).le).trans (h.trans ?_)
  have h1 := quadratic_le_exp_of_nonneg hα.le
  have h2 : exp (-α) * exp α = 1 := by rw [← exp_add]; simp
  rw [le_div_iff₀ (by positivity)]
  calc exp (-α) * (1 + 2 * (1 + α) / α ^ 2) * α ^ 2
      = 2 * (exp (-α) * (1 + α + α ^ 2 / 2)) := by field_simp; ring
    _ ≤ 2 * (exp (-α) * exp α) := by gcongr
    _ = 2 := by rw [h2, mul_one]

/-- The sum over the restricted zone: `∑_{n ≤ N, n I ≤ ℓ} n^{-1/2} ≤ 2 √(ℓ / I)`. -/
private lemma sum_range_ite_inv_sqrt_le {I ℓ : ℝ} (hI : 0 < I) (hℓ : 0 < ℓ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (if I ≤ ℓ / ((n : ℝ) + 1) then (√((n : ℝ) + 1))⁻¹ else 0) ≤
      2 * √(ℓ / I) := by
  rw [← Finset.sum_filter]
  have hsub : (Finset.range N).filter (fun n : ℕ ↦ I ≤ ℓ / ((n : ℝ) + 1)) ⊆
      Finset.range ⌊ℓ / I⌋₊ := fun n hn ↦ by
    have h1 := (Finset.mem_filter.mp hn).2
    rw [Finset.mem_range, Nat.lt_iff_add_one_le, Nat.le_floor_iff (by positivity)]
    push_cast
    rw [le_div_iff₀ hI]
    rwa [le_div_iff₀' (by positivity)] at h1
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ by positivity).trans ?_
  refine (sum_range_inv_sqrt_add_one_le _).trans ?_
  gcongr
  exact Nat.floor_le (by positivity)

/-- `y² e^{-y} ≤ 4 / e²` for `y ≥ 0`. -/
private lemma sq_mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) : y ^ 2 * exp (-y) ≤ 4 / exp 1 ^ 2 := by
  have h2 : y / 2 * exp (-(y / 2)) ≤ (exp 1)⁻¹ :=
    exp_neg 1 ▸ mul_exp_neg_le_exp_neg_one _
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 : exp (-y) = exp (-(y / 2)) ^ 2 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  rw [h4]
  calc y ^ 2 * exp (-(y / 2)) ^ 2 = 4 * (y / 2 * exp (-(y / 2))) ^ 2 := by ring
    _ ≤ 4 * (exp 1)⁻¹ ^ 2 := by gcongr
    _ = _ := by field_simp

/-- The final computation of [INC-P009, proof of Lemma `lem:sum-failures`]: with `I ≤ v₊ g² / 2`,
the two sums give `A_F e^{-ℓ} ℓ^{-3/2}`. -/
private lemma failure_constants_le {vm vp C ℓ g d I : ℝ} (hvm : 0 < vm) (hvp : 0 < vp)
    (hC : 0 ≤ C) (hℓ : 0 < ℓ) (hg : 0 < g) (hd : 0 < d) (hI : I ≤ vp * g ^ 2 / 2) :
    I * (exp (-ℓ) * (C * √(vp / (2 * ℓ))) * (2 / (g * vm * √(2 * ℓ / vp)) ^ 2) +
        exp (-ℓ) * exp (-(g * ℓ / d)) * (C / (g + d)) * (2 * √(2 * ℓ / (vm * d ^ 2)))) ≤
      C * (vp ^ (5 / 2 : ℝ) / (2 * √2 * vm ^ 2) + 4 * √2 * vp / (exp 1 ^ 2 * √vm)) *
        exp (-ℓ) * ℓ ^ (-(3 / 2) : ℝ) := by
  have hsp : 0 < √vp := sqrt_pos.mpr hvp
  have hsm : 0 < √vm := sqrt_pos.mpr hvm
  have hsℓ : 0 < √ℓ := sqrt_pos.mpr hℓ
  have hs2 : 0 < √(2 : ℝ) := by positivity
  have e1 : vp ^ (5 / 2 : ℝ) = vp ^ 2 * √vp := by
    rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, rpow_add hvp, rpow_natCast, sqrt_eq_rpow]
  have e2 : ℓ ^ (-(3 / 2) : ℝ) = 1 / (ℓ * √ℓ) := by
    rw [rpow_neg hℓ.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hℓ, rpow_one,
      ← sqrt_eq_rpow, one_div]
  have e3 : √(vp / (2 * ℓ)) = √vp / (√2 * √ℓ) := by
    rw [sqrt_div hvp.le, sqrt_mul (by norm_num)]
  have e4 : (g * vm * √(2 * ℓ / vp)) ^ 2 = g ^ 2 * vm ^ 2 * (2 * ℓ / vp) := by
    rw [mul_pow, mul_pow, sq_sqrt (by positivity)]
  have e5 : √(2 * ℓ / (vm * d ^ 2)) = √2 * √ℓ / (√vm * d) := by
    rw [sqrt_div (by positivity), sqrt_mul (by norm_num), sqrt_mul hvm.le, sqrt_sq hd.le]
  have hy := sq_mul_exp_neg_le (y := g * ℓ / d) (by positivity)
  rw [e1, e2, e3, e4, e5]
  refine (mul_le_mul_of_nonneg_right hI (by positivity)).trans ?_
  rw [mul_add]
  have hA : vp * g ^ 2 / 2 * (exp (-ℓ) * (C * (√vp / (√2 * √ℓ))) *
      (2 / (g ^ 2 * vm ^ 2 * (2 * ℓ / vp)))) =
      C * (vp ^ 2 * √vp / (2 * √2 * vm ^ 2)) * exp (-ℓ) * (1 / (ℓ * √ℓ)) := by
    field_simp
  have hB : vp * g ^ 2 / 2 * (exp (-ℓ) * exp (-(g * ℓ / d)) * (C / (g + d)) *
      (2 * (√2 * √ℓ / (√vm * d)))) ≤
      C * (4 * √2 * vp / (exp 1 ^ 2 * √vm)) * exp (-ℓ) * (1 / (ℓ * √ℓ)) := by
    calc _ ≤ vp * g ^ 2 / 2 * (exp (-ℓ) * exp (-(g * ℓ / d)) * (C / d) *
          (2 * (√2 * √ℓ / (√vm * d)))) := by
          gcongr
          linarith
      _ = C * (√2 * vp / √vm) * exp (-ℓ) * (√ℓ / ℓ ^ 2) *
          ((g * ℓ / d) ^ 2 * exp (-(g * ℓ / d))) := by field_simp
      _ ≤ C * (√2 * vp / √vm) * exp (-ℓ) * (√ℓ / ℓ ^ 2) * (4 / exp 1 ^ 2) := by gcongr
      _ = _ := by
          have h1 : √ℓ / ℓ ^ 2 = 1 / (ℓ * √ℓ) := by
            rw [div_eq_div_iff (by positivity) (by positivity)]
            linear_combination ℓ * mul_self_sqrt hℓ.le
          rw [h1]; field_simp
  rw [hA]
  refine (add_le_add_right hB _).trans (le_of_eq ?_)
  ring

end Elementary

/-- **The probability of one failure** [INC-P009, proof of Lemma `lem:sum-failures`]: for `n ≥ 1`,
`w > a₁`, `g = θ - w` and `d = w - a₁`, `P_θ(U^ℓ_n < w)` is at most
`e^{-ℓ} C_J √(v₊/(2ℓ)) e^{-α √n}`, `α = g v₋ √(2ℓ/v₊)`, plus, in the restricted zone
`I(a₁, w) ≤ ℓ/n` only, `e^{-ℓ} e^{-g ℓ/d} C_J / ((g + d) √n)`. -/
private lemma prob_failure_le (𝔪 : Measure ℝ) [SigmaFinite 𝔪] [NeZero 𝔪]
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {w θ ℓ : ℝ} (hw : a₁ < w) (hwθ : w < θ) (hθ : θ ≤ a₂) (hℓ : 0 < ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id θ) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) {vm vp ρ C : ℝ}
    (hvm : sInf (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) '' Set.Icc a₁ a₂) = vm)
    (hvp : sSup (iteratedDeriv 2 (ProbabilityTheory.cgf id 𝔪) '' Set.Icc a₁ a₂) = vp)
    (hρ : sSup ((fun t ↦ ∫ x, |x - deriv (ProbabilityTheory.cgf id 𝔪) t| ^ 3
      ∂(𝔪.expFamily id t)) '' Set.Icc a₁ a₂) = ρ)
    (hC : Real.exp 1 / (Real.exp 1 - 1) *
      (1 / √(2 * Real.pi * vm) + 2 * 0.4748 * ρ * (a₂ - a₁) / vm ^ (3 / 2 : ℝ)) = C)
    (hC0 : 0 ≤ C) {n : ℕ} (hn : 1 ≤ n) :
    ℙ.real {ω | Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ n
        ((∑ i ∈ Finset.range n, X i ω) / n) < w} ≤
      Real.exp (-ℓ) * (C * √(vp / (2 * ℓ))) *
          Real.exp (-((θ - w) * vm * √(2 * ℓ / vp) * √n)) +
        Real.exp (-ℓ) * Real.exp (-((θ - w) * ℓ / (w - a₁))) * (C / ((θ - w) + (w - a₁))) *
          (if (InformationTheory.klDiv (𝔪.expFamily id a₁) (𝔪.expFamily id w)).toReal ≤ ℓ / n
            then (√n)⁻¹ else 0) := by
  have hwmem : w ∈ Set.Ioc a₁ a₂ := ⟨hw, hwθ.le.trans hθ⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hg : 0 < θ - w := sub_pos.mpr hwθ
  have hd : 0 < w - a₁ := sub_pos.mpr hw
  obtain ⟨lam, hlam, hmax⟩ := (glr_index_halfLine 𝔪 h𝔪 h₁₂ hA hℓ hn hwmem).1
  have hlamI := hA ⟨hlam.1, hlam.2.le.trans hwmem.2⟩
  have hprob := Measure.isProbabilityMeasure_expFamily (T := id) (ρ := 𝔪) (interior_subset hlamI)
  obtain ⟨Ω', mΩ', ℙ', Y, -, hY, hYind, hℙ'⟩ :=
    ProbabilityTheory.exists_hasLaw_indepFun (fun _ : ℕ ↦ ℝ) fun _ ↦ 𝔪.expFamily id lam
  have ha := (mills_identity 𝔪 h𝔪 h₁₂ hA hw hwθ hθ hℓ hn hlam hmax hX hXind hY hYind).2.1
  have hb := (mills_bound 𝔪 h𝔪 h₁₂ hA hw hwθ hθ hℓ hn hlam hmax hY hYind).trans
    (min_le_right _ _)
  simp only [hvm, hρ, hC] at hb
  rw [ha]
  set Q := ∫ ω', (if ∑ i ∈ Finset.range n, Y i ω' < n * ((ProbabilityTheory.cgf id 𝔪 w -
      ProbabilityTheory.cgf id 𝔪 lam - ℓ / n) / (w - lam)) then
      Real.exp (-((θ - lam) * (n * ((ProbabilityTheory.cgf id 𝔪 w -
      ProbabilityTheory.cgf id 𝔪 lam - ℓ / n) / (w - lam)) - ∑ i ∈ Finset.range n, Y i ω')))
        else 0) ∂ℙ' with hQ
  set D := n * (InformationTheory.klDiv (𝔪.expFamily id w) (𝔪.expFamily id θ)).toReal +
    n * (θ - w) * (deriv (ProbabilityTheory.cgf id 𝔪) w - (ProbabilityTheory.cgf id 𝔪 w -
      ProbabilityTheory.cgf id 𝔪 lam - ℓ / n) / (w - lam)) with hD
  rcases lt_or_ge (ℓ / n)
    (InformationTheory.klDiv (𝔪.expFamily id a₁) (𝔪.expFamily id w)).toReal with hz | hz
  · -- the Gaussian zone
    obtain ⟨hQle, hDle⟩ :=
      mills_gaussian_zone 𝔪 h𝔪 h₁₂ hA hw hwθ hθ hℓ hn hlam hmax hz hY hYind
    simp only [hvm, hvp, hρ, hC] at hQle hDle
    rw [← hQ] at hQle
    rw [← hD] at hDle
    rw [ite_eq_right (not_le.mpr hz), mul_zero, add_zero]
    have h1 : (θ - w) * vm * √(2 * ℓ / vp) * √n ≤ D := by
      have h2 : √(2 * ℓ * n / vp) = √(2 * ℓ / vp) * √n := by
        rw [← Real.sqrt_mul' _ hn'.le]; congr 1; ring
      rw [h2, ← mul_assoc] at hDle
      have h3 : 0 ≤ n * (InformationTheory.klDiv (𝔪.expFamily id w)
        (𝔪.expFamily id θ)).toReal := by positivity
      linarith
    calc Real.exp (-ℓ) * Real.exp (-D) * Q
        ≤ Real.exp (-ℓ) * Real.exp (-D) * (C * √(vp / (2 * ℓ))) := by gcongr
      _ = Real.exp (-ℓ) * (C * √(vp / (2 * ℓ))) * Real.exp (-D) := by ring
      _ ≤ _ := by gcongr
  · -- the restricted zone
    obtain ⟨hDle, hγ⟩ := mills_restricted_zone 𝔪 h𝔪 h₁₂ hA hw hwθ hθ hℓ hn hlam hmax hz
    rw [← hD] at hDle
    rw [hγ] at hb
    rw [ite_eq_left hz]
    have h1 : 0 ≤ Real.exp (-ℓ) * (C * √(vp / (2 * ℓ))) *
        Real.exp (-((θ - w) * vm * √(2 * ℓ / vp) * √n)) := by positivity
    refine le_trans ?_ (le_add_of_nonneg_left h1)
    have h2 : C / ((θ - w + (w - a₁)) * √n) = C / ((θ - w) + (w - a₁)) * (√n)⁻¹ := by
      rw [← div_div, div_eq_mul_inv _ (√(n : ℝ))]
    rw [h2] at hb
    calc Real.exp (-ℓ) * Real.exp (-D) * Q
        ≤ Real.exp (-ℓ) * Real.exp (-D) * (C / ((θ - w) + (w - a₁)) * (√n)⁻¹) := by gcongr
      _ ≤ Real.exp (-ℓ) * Real.exp (-((θ - w) * ℓ / (w - a₁))) *
          (C / ((θ - w) + (w - a₁)) * (√n)⁻¹) := by gcongr
      _ = _ := by ring

/-- [INC-P009, Lemma `lem:sum-failures`] Let `𝒜 = [a₁, a₂]` be compact and
`A_F = C_J [v₊^{5/2} / (2 √2 v₋²) + 4 √2 v₊ / (e² √v₋)]`, with `v₋ = min_𝒜 ψ''`,
`v₊ = max_𝒜 ψ''` and `C_J` the constant of `lem:mills`(b). For all `a₁ ≤ w < θ ≤ a₂` and `ℓ > 0`,
with `X_1, X_2, …` i.i.d. of law `P_θ`, `I(w, θ) ∑_{n ≥ 1} P_θ(U^ℓ_n < w) ≤ A_F e^{-ℓ} ℓ^{-3/2}`.

For `w = a₁` the events are empty (`glr_index_event`). Otherwise the bound of each term is
`prob_failure_le`, and the two sums and the quadratic bounds of the divergence give the constant
(`failure_constants_le`). -/
theorem sum_failures (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {w θ ℓ : ℝ} (hw : a₁ ≤ w) (hwθ : w < θ) (hθ : θ ≤ a₂) (hℓ : 0 < ℓ)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (𝔪.expFamily id θ) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let vmin := sInf (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let vmax := sSup (iteratedDeriv 2 ψ '' Set.Icc a₁ a₂)
    let ρbar := sSup ((fun t ↦ ∫ x, |x - deriv ψ t| ^ 3 ∂(𝔪.expFamily id t)) '' Set.Icc a₁ a₂)
    let CJ := Real.exp 1 / (Real.exp 1 - 1) *
      (1 / √(2 * Real.pi * vmin) + 2 * 0.4748 * ρbar * (a₂ - a₁) / vmin ^ (3 / 2 : ℝ))
    let AF := CJ * (vmax ^ (5 / 2 : ℝ) / (2 * √2 * vmin ^ 2) +
      4 * √2 * vmax / (Real.exp 1 ^ 2 * √vmin))
    ENNReal.ofReal (InformationTheory.klDiv (𝔪.expFamily id w) (𝔪.expFamily id θ)).toReal *
        ∑' n : ℕ, ℙ {ω | Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ (n + 1)
          ((∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℕ)) < w} ≤
      ENNReal.ofReal (AF * Real.exp (-ℓ) * ℓ ^ (-(3 / 2) : ℝ)) := by
  intro ψ vmin vmax ρbar CJ AF
  rcases hw.eq_or_lt with rfl | hw'
  · -- `w = a₁`: the events are empty
    have h0 : ∀ n : ℕ, {ω | Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ (n + 1)
        ((∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℕ)) < a₁} = ∅ := fun n ↦
      Set.eq_empty_iff_forall_notMem.mpr fun ω ↦
        (((glr_index_event 𝔪 h𝔪 h₁₂ hA _).2.2.2 (n + 1) (by omega)).2 ℓ hℓ).2.1
    simp only [h0, measure_empty, tsum_zero, mul_zero, zero_le]
  have hwA : w ∈ Set.Icc a₁ a₂ := ⟨hw, hwθ.le.trans hθ⟩
  have hθA : θ ∈ Set.Icc a₁ a₂ := ⟨hw.trans hwθ.le, hθ⟩
  obtain ⟨hv0, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 h₁₂.le hA
    (vm := vmin) (vp := vmax) rfl rfl
  have hvp : 0 < vmax := by
    have := iteratedDeriv_two_cgf_mem_Icc hA (vm := vmin) (vp := vmax) rfl rfl hwA
    exact hv0.trans_le (this.1.trans this.2)
  have hCJ : 0 ≤ CJ := by
    have he : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hρ : 0 ≤ ρbar := Real.sSup_nonneg (by
      rintro _ ⟨t, -, rfl⟩
      exact integral_nonneg fun x ↦ by positivity)
    have h12 : 0 ≤ a₂ - a₁ := sub_nonneg.mpr h₁₂.le
    positivity
  set g := θ - w with hg
  set d := w - a₁ with hd
  have hg0 : 0 < g := sub_pos.mpr hwθ
  have hd0 : 0 < d := sub_pos.mpr hw'
  set I₀ := (InformationTheory.klDiv (𝔪.expFamily id a₁) (𝔪.expFamily id w)).toReal with hI₀
  have hI₀le : vmin * d ^ 2 / 2 ≤ I₀ := (hquad a₁ ⟨le_rfl, h₁₂.le⟩ w hwA).1
  have hI₀pos : 0 < I₀ := lt_of_lt_of_le (by positivity) hI₀le
  set S := Real.exp (-ℓ) * (CJ * √(vmax / (2 * ℓ))) * (2 / (g * vmin * √(2 * ℓ / vmax)) ^ 2) +
    Real.exp (-ℓ) * Real.exp (-(g * ℓ / d)) * (CJ / (g + d)) *
      (2 * √(2 * ℓ / (vmin * d ^ 2))) with hS
  have hsum : ∑' n : ℕ, ℙ {ω | Incognita.StochasticBandits.glrIndex 𝔪 a₁ a₂ ℓ (n + 1)
      ((∑ i ∈ Finset.range (n + 1), X i ω) / (n + 1 : ℕ)) < w} ≤ ENNReal.ofReal S := by
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    rw [Finset.sum_congr rfl fun n _ ↦ (ofReal_measureReal (measure_ne_top ℙ _)).symm,
      ← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ measureReal_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Finset.sum_le_sum fun n _ ↦ prob_failure_le 𝔪 h𝔪 h₁₂ hA hw' hwθ hθ hℓ hX hXind
      (vm := vmin) (vp := vmax) (ρ := ρbar) (C := CJ) rfl rfl rfl rfl hCJ
      (n := n + 1) (by omega)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    push_cast
    have h1 := sum_range_exp_neg_mul_sqrt_le_two_div (α := g * vmin * √(2 * ℓ / vmax))
      (by positivity) N
    have h2 := sum_range_ite_inv_sqrt_le hI₀pos hℓ N
    have h3 : √(ℓ / I₀) ≤ √(2 * ℓ / (vmin * d ^ 2)) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ hI₀pos (by positivity)]
      nlinarith
    rw [hS]
    gcongr
    exact h2.trans (by gcongr)
  refine (mul_le_mul_of_nonneg_left hsum zero_le).trans ?_
  rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal
    (failure_constants_le hv0 hvp hCJ hℓ hg0 hd0 (hquad w hwA θ hθA).2)

end Incognita.Exploration.P009
