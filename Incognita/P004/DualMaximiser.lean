/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.IMED

/-! # P004, Lemma `lem:optimizer`(b): the first-order condition at a dual maximiser

For `P ∈ 𝒮` (`semiBoundedLaws`), `m(P) < μ < 1` and `λ_max = 1/(1 - μ)`, the dual function
`L(λ) = E_P log (1 - λ (X - μ))` (`dualObjective P μ`) on `[0, λ_max]`. With `Z = X - μ`,
`φ(λ) = E_P log (1 - λ Z)` (a Bochner integral, for `λ < λ_max`) and `D(λ) = E_P[Z/(1 - λ Z)]`:

* `integrable_log_one_sub_mul`, `integrable_sub_div_one_sub_mul`: for `λ ∈ [0, λ_max)` the
  integrands of `φ` and `D` are integrable (`|log (1 - λ Z)| ≤ |log c| + λ |Z|` and
  `|Z/(1 - λ Z)| ≤ |Z|/c`, `c = 1 - λ(1 - μ) > 0`): only a finite mean is used.
* `dualObjective_eq_integral`, `dualObjective_le_integral`: `L` is the Bochner integral where the
  argument of the logarithm is positive almost surely, and is at most `∫ f` for every integrable
  `f` above the logarithm.
* `dualObjective_le_tangent`: the supergradient inequality `L(λ') ≤ φ(λ) - (λ' - λ) D(λ)` for
  `λ < λ_max` and `λ' ≤ λ_max` (from `log y ≤ y - 1`), which replaces the derivative of Step 4 of
  the paper's proof.
* `lintegral_inv_one_sub_mul`: `E_P[1/(1 - λ Z)] = 1 + λ D(λ)` for `λ < λ_max`.
* `continuousOn_integral_sub_div`: `D` is continuous on `[0, b]` for `b < λ_max` (dominated
  convergence).
* `Incognita.P004.dual_maximiser` ([INC-P004, Lemma `lem:optimizer`(b)]).

The proof follows Steps 3–5 of the paper's proof, with the derivative `L'(λ) = -D(λ)` replaced by
the supergradient inequality and the continuity of `D`: a maximiser `λ⋆` has `D ≤ 0` on
`[0, λ⋆)` and `D ≥ 0` on `(λ⋆, λ_max)`; since `D(0) = m(P) - μ < 0`, `λ⋆ > 0`; Fatou's lemma
along `λ ↑ λ⋆` gives `E_P[1/(1 - λ⋆ Z)] ≤ 1`, and the continuity of `D` at an interior `λ⋆` gives
`D(λ⋆) = 0`, that is the expectation `1`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

open scoped ENNReal

namespace Incognita.P004

open Incognita.StochasticBandits

variable {P : Measure ℝ} {μ : ℝ}

/-- The factor of the dual function is bounded below on `(-∞, 1]`: for `λ ≥ 0` and `x ≤ 1`,
`1 - λ (1 - μ) ≤ 1 - λ (x - μ)`. -/
lemma one_sub_mul_le_one_sub_mul_sub {lam x : ℝ} (hl0 : 0 ≤ lam) (hx : x ≤ 1) :
    1 - lam * (1 - μ) ≤ 1 - lam * (x - μ) := by
  nlinarith

/-- A semi-bounded law integrates `|x - μ|`. -/
lemma integrable_abs_sub (hP : P ∈ semiBoundedLaws) (μ : ℝ) :
    Integrable (fun x ↦ |x - μ|) P := by
  have := hP.1
  exact (hP.2.2.sub (integrable_const μ)).abs

/-- The integrand `log (1 - λ (x - μ))` of the dual function is integrable for `P ∈ 𝒮`, `λ ≥ 0`
and `λ (1 - μ) < 1`: it lies between `log (1 - λ (1 - μ))` and `λ |x - μ|`. -/
lemma integrable_log_one_sub_mul (hP : P ∈ semiBoundedLaws) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam * (1 - μ) < 1) : Integrable (fun x ↦ Real.log (1 - lam * (x - μ))) P := by
  have := hP.1
  have hc : 0 < 1 - lam * (1 - μ) := by linarith
  refine Integrable.mono' (((integrable_abs_sub hP μ).const_mul lam).add
    (integrable_const |Real.log (1 - lam * (1 - μ))|))
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [hP.2.1] with x hx
  have hy := one_sub_mul_le_one_sub_mul_sub (μ := μ) hl0 hx
  have hy0 : 0 < 1 - lam * (x - μ) := hc.trans_le hy
  rw [Pi.add_apply, Real.norm_eq_abs, abs_le]
  have h3 : 0 ≤ lam * |x - μ| := by positivity
  constructor
  · have h1 := Real.log_le_log hc hy
    have h2 := neg_abs_le (Real.log (1 - lam * (1 - μ)))
    linarith
  · have h1 := Real.log_le_sub_one_of_pos hy0
    have h2 : -(lam * (x - μ)) ≤ lam * |x - μ| := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) hl0
    have h4 := abs_nonneg (Real.log (1 - lam * (1 - μ)))
    linarith

/-- The integrand `(x - μ)/(1 - λ (x - μ))` of `D(λ)` is integrable for `P ∈ 𝒮`, `λ ≥ 0` and
`λ (1 - μ) < 1`: it is at most `|x - μ|/(1 - λ (1 - μ))` in absolute value. -/
lemma integrable_sub_div_one_sub_mul (hP : P ∈ semiBoundedLaws) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam * (1 - μ) < 1) :
    Integrable (fun x ↦ (x - μ) / (1 - lam * (x - μ))) P := by
  have hc : 0 < 1 - lam * (1 - μ) := by linarith
  refine Integrable.mono' ((integrable_abs_sub hP μ).div_const (1 - lam * (1 - μ)))
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [hP.2.1] with x hx
  have hy := one_sub_mul_le_one_sub_mul_sub (μ := μ) hl0 hx
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hc.trans_le hy)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc hy

/-- The dual function is the Bochner integral of the logarithm when its argument is positive
almost surely and the logarithm is integrable. -/
lemma dualObjective_eq_integral {lam : ℝ} (hpos : ∀ᵐ x ∂P, 0 < 1 - lam * (x - μ))
    (hi : Integrable (fun x ↦ Real.log (1 - lam * (x - μ))) P) :
    dualObjective P μ lam = ((∫ x, Real.log (1 - lam * (x - μ)) ∂P : ℝ) : EReal) := by
  have hneg : ∫⁻ x, (if 1 - lam * (x - μ) ≤ 0 then ∞ else
      ENNReal.ofReal (-Real.log (1 - lam * (x - μ)))) ∂P =
      ∫⁻ x, ENNReal.ofReal (-Real.log (1 - lam * (x - μ))) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hpos] with x hx
    simp [not_le.mpr hx]
  have hn := hi.neg.lintegral_lt_top
  simp only [Pi.neg_apply] at hn
  rw [dualObjective, hneg, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    EReal.coe_sub, EReal.coe_ennreal_toReal hi.lintegral_lt_top.ne,
    EReal.coe_ennreal_toReal hn.ne]

/-- The dual function is at most `∫ f` for every integrable `f` above the logarithm where its
argument is positive, provided the argument is nonnegative almost surely (where it vanishes, the
positive part of the logarithm is `0` and its negative part `∞`). -/
lemma dualObjective_le_integral {lam : ℝ} (h0 : ∀ᵐ x ∂P, 0 ≤ 1 - lam * (x - μ)) {f : ℝ → ℝ}
    (hf : Integrable f P)
    (hle : ∀ᵐ x ∂P, 0 < 1 - lam * (x - μ) → Real.log (1 - lam * (x - μ)) ≤ f x) :
    dualObjective P μ lam ≤ ((∫ x, f x ∂P : ℝ) : EReal) := by
  have hn := hf.neg.lintegral_lt_top
  simp only [Pi.neg_apply] at hn
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal hf.lintegral_lt_top.ne, EReal.coe_ennreal_toReal hn.ne]
  refine EReal.sub_le_sub ?_ ?_
  · refine EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono_ae ?_)
    filter_upwards [h0, hle] with x hx0 hx
    rcases hx0.lt_or_eq with h | h
    · exact ENNReal.ofReal_le_ofReal (hx h)
    · rw [← h, Real.log_zero, ENNReal.ofReal_zero]
      exact zero_le
  · refine EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono_ae ?_)
    filter_upwards [hle] with x hx
    split_ifs with h
    · exact le_top
    · exact ENNReal.ofReal_le_ofReal (neg_le_neg (hx (not_le.mp h)))

/-- The supergradient inequality of the dual function: for `P ∈ 𝒮`, `λ ∈ [0, λ_max)` and
`λ' ∈ [0, λ_max]` (`λ_max = 1/(1 - μ)`, written `λ (1 - μ) < 1` and `λ' (1 - μ) ≤ 1`),
`L(λ') ≤ φ(λ) - (λ' - λ) D(λ)`, where `φ(λ) = E_P log (1 - λ (X - μ))` and
`D(λ) = E_P[(X - μ)/(1 - λ (X - μ))]`; pointwise, `log (y'/y) ≤ y'/y - 1`. -/
lemma dualObjective_le_tangent (hP : P ∈ semiBoundedLaws) {lam lam' : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam * (1 - μ) < 1) (hl0' : 0 ≤ lam') (hl1' : lam' * (1 - μ) ≤ 1) :
    dualObjective P μ lam' ≤ (((∫ x, Real.log (1 - lam * (x - μ)) ∂P) -
      (lam' - lam) * ∫ x, (x - μ) / (1 - lam * (x - μ)) ∂P : ℝ) : EReal) := by
  have hc : 0 < 1 - lam * (1 - μ) := by linarith
  have hi1 := integrable_log_one_sub_mul hP hl0 hl1
  have hi2 := integrable_sub_div_one_sub_mul hP hl0 hl1
  rw [← integral_const_mul, ← integral_sub hi1 (hi2.const_mul _)]
  refine dualObjective_le_integral ?_ (hi1.sub (hi2.const_mul _)) ?_
  · filter_upwards [hP.2.1] with x hx
    have := one_sub_mul_le_one_sub_mul_sub (μ := μ) hl0' hx
    linarith
  · filter_upwards [hP.2.1] with x hx hy'
    have hy0 : 0 < 1 - lam * (x - μ) := hc.trans_le (one_sub_mul_le_one_sub_mul_sub hl0 hx)
    have h := Real.log_le_sub_one_of_pos (div_pos hy' hy0)
    rw [Real.log_div hy'.ne' hy0.ne'] at h
    have heq : (1 - lam' * (x - μ)) / (1 - lam * (x - μ)) - 1 =
        -((lam' - lam) * ((x - μ) / (1 - lam * (x - μ)))) := by
      rw [div_sub_one hy0.ne', mul_div_assoc', ← neg_div]
      congr 1
      ring
    linarith

/-- `E_P[1/(1 - λ (X - μ))] = 1 + λ D(λ)` for `P ∈ 𝒮`, `λ ≥ 0` and `λ (1 - μ) < 1`, the inverse
taken in `ℝ≥0∞`. -/
lemma lintegral_inv_one_sub_mul (hP : P ∈ semiBoundedLaws) {lam : ℝ} (hl0 : 0 ≤ lam)
    (hl1 : lam * (1 - μ) < 1) :
    ∫⁻ x, (ENNReal.ofReal (1 - lam * (x - μ)))⁻¹ ∂P =
      ENNReal.ofReal (1 + lam * ∫ x, (x - μ) / (1 - lam * (x - μ)) ∂P) := by
  have := hP.1
  have hc : 0 < 1 - lam * (1 - μ) := by linarith
  have hi := integrable_sub_div_one_sub_mul hP hl0 hl1
  have hid : ∀ x, x ≤ 1 → 1 + lam * ((x - μ) / (1 - lam * (x - μ))) =
      (1 - lam * (x - μ))⁻¹ := by
    intro x hx
    have hy0 : 0 < 1 - lam * (x - μ) := hc.trans_le (one_sub_mul_le_one_sub_mul_sub hl0 hx)
    field_simp
    ring
  have hpt : ∀ᵐ x ∂P, (ENNReal.ofReal (1 - lam * (x - μ)))⁻¹ =
      ENNReal.ofReal (1 + lam * ((x - μ) / (1 - lam * (x - μ)))) := by
    filter_upwards [hP.2.1] with x hx
    have hy0 : 0 < 1 - lam * (x - μ) := hc.trans_le (one_sub_mul_le_one_sub_mul_sub hl0 hx)
    rw [hid x hx, ENNReal.ofReal_inv_of_pos hy0]
  have hnn : ∀ᵐ x ∂P, 0 ≤ 1 + lam * ((x - μ) / (1 - lam * (x - μ))) := by
    filter_upwards [hP.2.1] with x hx
    have hy0 : 0 < 1 - lam * (x - μ) := hc.trans_le (one_sub_mul_le_one_sub_mul_sub hl0 hx)
    rw [hid x hx]
    positivity
  have hI : Integrable (fun x ↦ 1 + lam * ((x - μ) / (1 - lam * (x - μ)))) P :=
    (integrable_const 1).add (hi.const_mul lam)
  rw [lintegral_congr_ae hpt, ← ofReal_integral_eq_lintegral_ofReal hI hnn,
    integral_add (integrable_const 1) (hi.const_mul lam), integral_const_mul]
  simp

/-- `D(λ) = E_P[(X - μ)/(1 - λ (X - μ))]` is continuous on `[0, b]` for `P ∈ 𝒮`, `μ < 1` and
`b (1 - μ) < 1`, by dominated convergence (the bound `|x - μ|/(1 - b (1 - μ))`). -/
lemma continuousOn_integral_sub_div (hP : P ∈ semiBoundedLaws) (hμ : μ < 1) {b : ℝ}
    (hb : b * (1 - μ) < 1) :
    ContinuousOn (fun lam ↦ ∫ x, (x - μ) / (1 - lam * (x - μ)) ∂P) (Icc 0 b) := by
  have hc : 0 < 1 - b * (1 - μ) := by linarith
  have hcl : ∀ lam ∈ Icc 0 b, ∀ x, x ≤ 1 → 1 - b * (1 - μ) ≤ 1 - lam * (x - μ) := by
    intro lam hl x hx
    nlinarith [hl.1, hl.2]
  refine continuousOn_of_dominated (bound := fun x ↦ |x - μ| / (1 - b * (1 - μ)))
    (fun lam _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) (fun lam hl ↦ ?_)
    ((integrable_abs_sub hP μ).div_const _) ?_
  · filter_upwards [hP.2.1] with x hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hc.trans_le (hcl lam hl x hx))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc (hcl lam hl x hx)
  · filter_upwards [hP.2.1] with x hx
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun lam hl ↦ ?_
    exact (hc.trans_le (hcl lam hl x hx)).ne'

/-- `D(λ) < 0` for some `λ ∈ (0, λ_max)` when `m(P) < μ < 1`: `D(0) = m(P) - μ < 0` and `D` is
continuous at `0` (`continuousOn_integral_sub_div`). -/
lemma exists_integral_sub_div_neg (hP : P ∈ semiBoundedLaws) (hPμ : ∫ x, id x ∂P < μ)
    (hμ : μ < 1) :
    ∃ lam, 0 < lam ∧ lam * (1 - μ) < 1 ∧ ∫ x, (x - μ) / (1 - lam * (x - μ)) ∂P < 0 := by
  have := hP.1
  have h1μ : 0 < 1 - μ := by linarith
  have hD0 : ∫ x, (x - μ) / (1 - 0 * (x - μ)) ∂P < 0 := by
    simp only [zero_mul, sub_zero, div_one]
    simp only [id] at hPμ
    have hid : Integrable (fun x : ℝ ↦ x) P := hP.2.2
    rw [integral_sub hid (integrable_const μ), integral_const, probReal_univ, one_smul]
    linarith
  have hb : 0 < 1 / (2 * (1 - μ)) := by positivity
  have hb1 : 1 / (2 * (1 - μ)) * (1 - μ) < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  have hcw : ContinuousWithinAt (fun lam ↦ ∫ x, (x - μ) / (1 - lam * (x - μ)) ∂P) (Ioi 0) 0 :=
    (continuousOn_integral_sub_div hP hμ hb1 0 ⟨le_rfl, hb.le⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT hb)
  obtain ⟨lam, hDl, hl⟩ := ((hcw.eventually (gt_mem_nhds hD0)).and (Ioo_mem_nhdsGT hb)).exists
  exact ⟨lam, hl.1, (mul_lt_mul_of_pos_right hl.2 h1μ).trans hb1, hDl⟩

/-- [INC-P004, Lemma `lem:optimizer`(b)] Let `P ∈ 𝒮` and `m(P) < μ < 1`, `λ_max = 1/(1-μ)` and
`L(λ) = E_P log (1 - λ (X - μ))`. Every maximiser `λ⋆` of `L` on `[0, λ_max]` satisfies `λ⋆ > 0`
and `E_P[1/(1 - λ⋆ (X - μ))] ≤ 1`, with `1/0 = +∞`; in particular `1 - λ⋆ (X - μ) > 0` almost
surely. If `λ⋆ < λ_max`, the expectation equals `1`.

`L` is `dualObjective P μ` and a maximiser is any `λ⋆ ∈ [0, λ_max]` with `L(λ) ≤ L(λ⋆)` on
`[0, λ_max]`; the expectation is the lower integral of `(ENNReal.ofReal (1 - λ⋆ (x - μ)))⁻¹`.
The proof replaces the derivative of the paper (its Step 4) by the supergradient inequality
`dualObjective_le_tangent` and the continuity of `D(λ) = E_P[(X - μ)/(1 - λ (X - μ))]`
(`continuousOn_integral_sub_div`), and uses Fatou's lemma along `λ ↑ λ⋆` in both cases. -/
theorem dual_maximiser {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws) {μ : ℝ}
    (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1) {lamStar : ℝ}
    (hmem : lamStar ∈ Set.Icc 0 (1 / (1 - μ)))
    (hmax : ∀ lam ∈ Set.Icc 0 (1 / (1 - μ)),
      Incognita.StochasticBandits.dualObjective P μ lam ≤
        Incognita.StochasticBandits.dualObjective P μ lamStar) :
    0 < lamStar ∧
      ∫⁻ x, (ENNReal.ofReal (1 - lamStar * (x - μ)))⁻¹ ∂P ≤ 1 ∧
      (∀ᵐ x ∂P, 0 < 1 - lamStar * (x - μ)) ∧
      (lamStar < 1 / (1 - μ) → ∫⁻ x, (ENNReal.ofReal (1 - lamStar * (x - μ)))⁻¹ ∂P = 1) := by
  have := hP.1
  have h1μ : 0 < 1 - μ := by linarith
  have hstar1 : lamStar * (1 - μ) ≤ 1 := (le_div_iff₀ h1μ).mp hmem.2
  -- the tangent at `λ < λ_max` and `L(λ) ≤ L(λ⋆)`: `(λ⋆ - λ) D(λ) ≤ 0`
  have hkey : ∀ lam, 0 ≤ lam → lam * (1 - μ) < 1 →
      (lamStar - lam) * ∫ x, (x - μ) / (1 - lam * (x - μ)) ∂P ≤ 0 := by
    intro lam hl0 hl1
    have h1 := dualObjective_le_tangent hP hl0 hl1 hmem.1 hstar1
    have h2 := hmax lam ⟨hl0, (le_div_iff₀ h1μ).mpr hl1.le⟩
    rw [dualObjective_eq_integral ?_ (integrable_log_one_sub_mul hP hl0 hl1)] at h2
    · have := EReal.coe_le_coe_iff.mp (h2.trans h1)
      linarith
    · filter_upwards [hP.2.1] with x hx
      have := one_sub_mul_le_one_sub_mul_sub (μ := μ) hl0 hx
      linarith
  -- `D ≤ 0` on `[0, λ⋆)` and `D ≥ 0` on `(λ⋆, λ_max)`
  have hDle : ∀ lam, 0 ≤ lam → lam < lamStar →
      ∫ x, (x - μ) / (1 - lam * (x - μ)) ∂P ≤ 0 := by
    intro lam hl0 hlt
    have hl1 : lam * (1 - μ) < 1 := (mul_lt_mul_of_pos_right hlt h1μ).trans_le hstar1
    by_contra h
    have := mul_pos (sub_pos.mpr hlt) (not_le.mp h)
    linarith [hkey lam hl0 hl1]
  have hDge : ∀ lam, lamStar < lam → lam * (1 - μ) < 1 →
      0 ≤ ∫ x, (x - μ) / (1 - lam * (x - μ)) ∂P := by
    intro lam hlt hl1
    by_contra h
    have := mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (not_le.mp h)
    linarith [hkey lam (hmem.1.trans hlt.le) hl1]
  -- `λ⋆ > 0`: `D(0) = m(P) - μ < 0` and `D` is continuous at `0`
  have hpos : 0 < lamStar := by
    obtain ⟨lam, hl0, hl1, hDl⟩ := exists_integral_sub_div_neg hP hPμ hμ
    by_contra h0
    have h0 : lamStar = 0 := le_antisymm (not_lt.mp h0) hmem.1
    linarith [hDge lam (h0 ▸ hl0) hl1]
  -- Fatou along `λ_n = λ⋆ - λ⋆/(n + 2) ↑ λ⋆`
  have hle1 : ∫⁻ x, (ENNReal.ofReal (1 - lamStar * (x - μ)))⁻¹ ∂P ≤ 1 := by
    set s : ℕ → ℝ := fun n ↦ lamStar - lamStar / ((n : ℝ) + 2) with hs
    have hs0 : ∀ n, 0 ≤ s n := by
      intro n
      have : lamStar / ((n : ℝ) + 2) ≤ lamStar :=
        div_le_self hpos.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      simp only [hs]
      linarith
    have hslt : ∀ n, s n < lamStar := fun n ↦ sub_lt_self _ (by positivity)
    have hs1 : ∀ n, s n * (1 - μ) < 1 := fun n ↦
      (mul_lt_mul_of_pos_right (hslt n) h1μ).trans_le hstar1
    have hstend : Tendsto s atTop (𝓝 lamStar) := by
      have h : Tendsto (fun n : ℕ ↦ lamStar / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := lamStar)).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
      simpa using (tendsto_const_nhds (x := lamStar)).sub h
    have hpt : ∀ x, Tendsto (fun n ↦ (ENNReal.ofReal (1 - s n * (x - μ)))⁻¹) atTop
        (𝓝 ((ENNReal.ofReal (1 - lamStar * (x - μ)))⁻¹)) := fun x ↦
      ((ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_const_nhds.sub (hstend.mul_const _))).inv
    calc ∫⁻ x, (ENNReal.ofReal (1 - lamStar * (x - μ)))⁻¹ ∂P
        = ∫⁻ x, liminf (fun n ↦ (ENNReal.ofReal (1 - s n * (x - μ)))⁻¹) atTop ∂P :=
          lintegral_congr fun x ↦ ((hpt x).liminf_eq).symm
      _ ≤ liminf (fun n ↦ ∫⁻ x, (ENNReal.ofReal (1 - s n * (x - μ)))⁻¹ ∂P) atTop :=
          lintegral_liminf_le fun n ↦ by fun_prop
      _ ≤ 1 := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ ?_)
          rw [lintegral_inv_one_sub_mul hP (hs0 n) (hs1 n), ENNReal.ofReal_le_one]
          have := mul_nonpos_of_nonneg_of_nonpos (hs0 n) (hDle (s n) (hs0 n) (hslt n))
          linarith
  -- the factor is positive almost surely, since the expectation is finite
  have hae : ∀ᵐ x ∂P, 0 < 1 - lamStar * (x - μ) := by
    filter_upwards [ae_lt_top (by fun_prop) (hle1.trans_lt ENNReal.one_lt_top).ne] with x hx
    rwa [ENNReal.inv_lt_top, ENNReal.ofReal_pos] at hx
  refine ⟨hpos, hle1, hae, fun hlt ↦ ?_⟩
  -- inside the interval, `D(λ⋆) = 0` by continuity
  have hlt1 : lamStar * (1 - μ) < 1 := (lt_div_iff₀ h1μ).mp hlt
  set b := (lamStar + 1 / (1 - μ)) / 2 with hb
  have hsb : lamStar < b := by rw [hb]; linarith
  have hb1 : b * (1 - μ) < 1 := by
    have : 1 / (1 - μ) * (1 - μ) = 1 := one_div_mul_cancel h1μ.ne'
    rw [hb]
    nlinarith
  have hca : ContinuousAt (fun lam ↦ ∫ x, (x - μ) / (1 - lam * (x - μ)) ∂P) lamStar :=
    (continuousOn_integral_sub_div hP hμ hb1).continuousAt (Icc_mem_nhds hpos hsb)
  have hge : 0 ≤ ∫ x, (x - μ) / (1 - lamStar * (x - μ)) ∂P :=
    ge_of_tendsto (hca.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioo_mem_nhdsGT hsb) fun lam hl ↦
        hDge lam hl.1 ((mul_lt_mul_of_pos_right hl.2 h1μ).trans hb1))
  have hle : ∫ x, (x - μ) / (1 - lamStar * (x - μ)) ∂P ≤ 0 :=
    le_of_tendsto (hca.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_of_mem (Ioo_mem_nhdsLT hpos) fun lam hl ↦ hDle lam hl.1.le hl.2)
  rw [lintegral_inv_one_sub_mul hP hmem.1 hlt1, le_antisymm hle hge]
  simp

end Incognita.P004
