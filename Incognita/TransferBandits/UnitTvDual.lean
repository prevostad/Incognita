/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.IMED
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral

/-! # The three-dimensional dual of the transfer programme for total variation

The objects of [INC-P013, sec:tv-dual], used by [INC-P013, Theorem `thm:tv-dual`]: the pointwise
integrand `Φ_{x,c}`, the polytope `𝒟_{x,c}(μ)` of dual variables `(λ, η, v)` and the dual objective
`G(λ, η, v)`. The programme they are dual to is `unitProgramme unitTvClass`.

## Conventions

* `Φ_{x,c}` and `G` take values in `EReal`. With `ENNReal.log`, `log 0 = -∞`, and in `EReal`
  `0 * (-∞) = 0`: these are the paper's conventions `0 log(·) = 0` and `a log 0 = -∞` for `a > 0`.
  No sum `∞ + (-∞)` occurs in `Φ_{x,c}`, since the arguments of the logarithms are finite.
* The supremum of `Φ_{x,c}` is over the feasible `g`; it is `-∞` when there is none (the statement
  assumes the conditions under which there is one).
* The integral of `G` is Statlib's `∫ᵉ`, the integral of the positive part minus that of the
  negative part. On the polytope the positive part has a finite integral.
* The dual variables are ordered as in the paper: `z = (λ, η, v)`.

## Main definitions

* `tvDualFeasible A v η`, `tvDualIntegrand x c p p' A v η` (`Φ_{x,c}(p, p'; A, v, η)`);
* `tvDualPolytope l μ x c` (`𝒟_{x,c}(μ)`), `tvDualObjective l μ x c P P' σ` (`G`).

## Relation to the one-dimensional dual

* `tvDualObjective_eq_mul_dualObjective`: `G(λ, 0, c) = x L(λ/x)`, with `L` the dual function of
  `𝒦_inf` (`dualObjective`, [INC-P004]).
-/

@[expose] public section

open MeasureTheory Incognita.StochasticBandits

open scoped ENNReal

namespace Incognita.TransferBandits

/-- The feasible set `{g ∈ [0, 1] : A + η g ≥ 0, v - η g ≥ 0}` of the supremum defining `Φ_{x,c}`
[INC-P013, eq:phi-def]. -/
def tvDualFeasible (A v η : ℝ) : Set ℝ :=
  {g | g ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ A + η * g ∧ 0 ≤ v - η * g}

/-- The integrand `Φ_{x,c}(p, p'; A, v, η) = sup_g (x p log ((A + η g)/x) + c p' log ((v - η g)/c))`
over the `g ∈ [0, 1]` with `A + η g ≥ 0` and `v - η g ≥ 0` [INC-P013, eq:phi-def], in `EReal`, with
`0 log(·) = 0` and `a log 0 = -∞` for `a > 0`. -/
noncomputable def tvDualIntegrand (x c p p' A v η : ℝ) : EReal :=
  ⨆ g ∈ tvDualFeasible A v η,
    ((x * p : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ((A + η * g) / x)) +
      ((c * p' : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ((v - η * g) / c))

/-- The polytope `𝒟_{x,c}(μ)` of the dual variables `z = (λ, η, v) ∈ [0, ∞)³` with
`A(1) + η ≥ 0` and `A(1) + v ≥ 0`, where `u = x + c - v - η l`, `A(y) = u - λ (y - μ)` and `l = L_a`
[INC-P013, sec:tv-dual]. -/
def tvDualPolytope (l μ x c : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2.1 ∧ 0 ≤ z.2.2 ∧
    0 ≤ (x + c - z.2.2 - z.2.1 * l) - z.1 * (1 - μ) + z.2.1 ∧
    0 ≤ (x + c - z.2.2 - z.2.1 * l) - z.1 * (1 - μ) + z.2.2}

/-- The dual objective `G(λ, η, v) = ∫_{[0,1]} Φ_{x,c}(p(y), p'(y); u - λ (y - μ), v, η) dσ(y)`,
with `u = x + c - v - η l`, `l = L_a`, and `p`, `p'` the densities of `P = ν_a` and `P' = ν'_a` with
respect to the dominating measure `σ` (`P + P'` in the paper) [INC-P013, Theorem `thm:tv-dual`(b)];
`z = (λ, η, v)`. At `η = 0` and `v = c` it is `x` times the dual function of `𝒦_inf` at `λ/x`
(`tvDualObjective_eq_mul_dualObjective`). -/
noncomputable def tvDualObjective (l μ x c : ℝ) (P P' σ : Measure ℝ) (z : ℝ × ℝ × ℝ) : EReal :=
  ∫ᵉ y in Set.Icc (0 : ℝ) 1, tvDualIntegrand x c (P.rnDeriv σ y).toReal (P'.rnDeriv σ y).toReal
    ((x + c - z.2.2 - z.2.1 * l) - z.1 * (y - μ)) z.2.2 z.2.1 ∂σ

/-! ### The one-dimensional dual as a special case -/

/-- The dual function `L` of `𝒦_inf` (`dualObjective`) as an extended integral, when the argument of
the logarithm is nonnegative almost surely (`Real.log` is positive below `-1`). -/
lemma dualObjective_eq_eintegral {P : Measure ℝ} {μ lam : ℝ}
    (h : ∀ᵐ y ∂P, 0 ≤ 1 - lam * (y - μ)) :
    dualObjective P μ lam = ∫ᵉ y, ENNReal.log (ENNReal.ofReal (1 - lam * (y - μ))) ∂P := by
  rw [dualObjective, eintegral]
  congr 2 <;> refine lintegral_congr_ae ?_ <;> filter_upwards [h] with y hy <;>
    simp only [ENNReal.log_ofReal] <;> split_ifs with h0
  · rw [le_antisymm h0 hy]
    simp
  · simp
  · simp
  · simp [← EReal.coe_neg]

/-- **Known case** of `Φ_{x,c}`: for `η = 0`, `v = c` and `A ≥ 0`, the source term vanishes and
`Φ_{x,c}(p, p'; A, c, 0) = x p log (A/x)`. -/
lemma tvDualIntegrand_zero_right {x c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (p p' : ℝ) :
    tvDualIntegrand x c p p' A c 0 =
      ((x * p : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (A / x)) := by
  have hne : (tvDualFeasible A c 0).Nonempty := ⟨0, by simp [tvDualFeasible, hA, hc.le]⟩
  simp [tvDualIntegrand, div_self hc.ne', biSup_const hne]

/-- **Known case** of `G`: on the part `η = 0`, `v = c` of the polytope `𝒟_{x,c}(μ)`, the dual
objective is `x` times the one-dimensional dual function `L(λ) = E_P log (1 - λ (X - μ))` of `𝒦_inf`
([INC-P004], `dualObjective`): `G(λ, 0, c) = x L(λ/x)`. The hypotheses on `λ` say that
`(λ, 0, c) ∈ 𝒟_{x,c}(μ)`; nothing is asked of `P'`. -/
lemma tvDualObjective_eq_mul_dualObjective {P P' σ : Measure ℝ} [SigmaFinite P] [SigmaFinite σ]
    (hP : ∀ᵐ y ∂P, y ∈ Set.Icc (0 : ℝ) 1) (hPσ : P ≪ σ) {l μ x c lam : ℝ} (hx : 0 < x) (hc : 0 < c)
    (hlam : 0 ≤ lam) (hle : lam * (1 - μ) ≤ x) :
    tvDualObjective l μ x c P P' σ (lam, 0, c) = (x : EReal) * dualObjective P μ (lam / x) := by
  set f : ℝ → EReal := fun y ↦ ENNReal.log (ENNReal.ofReal (1 - lam / x * (y - μ))) with hf
  have hfm : Measurable f := by fun_prop
  have hnn : ∀ᵐ y ∂P, 0 ≤ 1 - lam / x * (y - μ) := by
    filter_upwards [hP] with y hy
    rw [sub_nonneg, div_mul_eq_mul_div, div_le_one hx]
    nlinarith [mul_le_mul_of_nonneg_left hy.2 hlam]
  have hint : ∀ᵐ y ∂σ.restrict (Set.Icc 0 1),
      tvDualIntegrand x c (P.rnDeriv σ y).toReal (P'.rnDeriv σ y).toReal
        ((x + c - c - 0 * l) - lam * (y - μ)) c 0 = x * ((P.rnDeriv σ y : EReal) * f y) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (P.rnDeriv_ne_top σ)]
      with y hy hfin
    have hA : 0 ≤ (x + c - c - 0 * l) - lam * (y - μ) := by
      nlinarith [mul_le_mul_of_nonneg_left hy.2 hlam]
    have hdiv : ((x + c - c - 0 * l) - lam * (y - μ)) / x = 1 - lam / x * (y - μ) := by
      field_simp
      ring
    rw [tvDualIntegrand_zero_right hc hA, hdiv, EReal.coe_mul, mul_assoc,
      EReal.coe_ennreal_toReal hfin]
  have hdens (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
      ∫⁻ y in Set.Icc 0 1, P.rnDeriv σ y * g y ∂σ = ∫⁻ y, g y ∂P := by
    rw [setLIntegral_rnDeriv_mul hPσ hg.aemeasurable measurableSet_Icc,
      Measure.restrict_eq_self_of_ae_mem hP]
  rw [tvDualObjective, eintegral_congr_ae hint, eintegral_real_const_mul_of_nonneg hx.le,
    dualObjective_eq_eintegral hnn, ← hf]
  simp only [eintegral, ← mul_neg, EReal.toENNReal_mul (EReal.coe_ennreal_nonneg _),
    EReal.toENNReal_coe]
  rw [hdens (fun y ↦ (f y).toENNReal) hfm.ereal_toENNReal,
    hdens (fun y ↦ (-f y).toENNReal) hfm.neg.ereal_toENNReal]

end Incognita.TransferBandits
