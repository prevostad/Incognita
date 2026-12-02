/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # P000, `lem:sums`(iii): a series and an integral

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:sums`(iii)] If `f ≥ 0` is non-increasing on `[0, ∞)`, then
`∑_{n≥0} f(n) ≤ f(0) + ∫_0^∞ f`; and for `c, p > 0`, `∫_0^∞ e^(-c s^(1/p)) ds = Γ(p + 1) c^(-p)`.

Differences of form with the paper:
* `f : ℝ → ℝ` with `f x ≥ 0` for `x ≥ 0` and `AntitoneOn f (Set.Ici 0)`. The first inequality
  is written in `ℝ≥0∞`, with `ENNReal.ofReal` of the terms, the series as `tsum` and `∫_0^∞ f` as
  the lower Lebesgue integral over `Set.Ioi 0`: both sides may be infinite in the paper, and a
  real `tsum` or Bochner integral would take the junk value `0` there.
* The second claim is a real Bochner integral over `Set.Ioi 0` (the integrand is integrable);
  `s^(1/p)` and `c^(-p)` are `Real.rpow`, `Γ` is `Real.Gamma`. -/
theorem Incognita.Statements.P000.sums_integral :
    (∀ f : ℝ → ℝ, (∀ x, 0 ≤ x → 0 ≤ f x) → AntitoneOn f (Set.Ici 0) →
        ∑' n : ℕ, ENNReal.ofReal (f n) ≤
          ENNReal.ofReal (f 0) + ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (f x)) ∧
      ∀ c p : ℝ, 0 < c → 0 < p →
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-c * s ^ (1 / p)) = Real.Gamma (p + 1) * c ^ (-p) := by
  sorry
