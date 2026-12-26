/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-! # P015, `lem:family`: regularity of the family on a compact set of means

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:family`] There is a constant `C ≥ 1`, which depends only on the family and
on `J`, such that for all `r, m, m' ∈ J`:
(i) `C⁻¹ (m - m')² ≤ kl(m, m') ≤ C (m - m')²`;
(ii) `|kl(r, m) - kl(r, m')| ≤ C |m - m'|`;
(iii) under `Y ∼ ν_r`, the variable `log (dν_m / dν_{m'})(Y)` has mean `kl(r, m') - kl(r, m)` and
variance at most `C (m - m')²`;
(iv) if `m < m'`, there is `δ > 0` such that `kl(m + h, m') ≤ kl(m, m') - δ h + C h²` for every
`h ∈ [0, m' - m]`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* The logarithm of the density is Mathlib's `llr`. The law `ν_r` has the same null sets as `ν_{m'}`,
  so the version of the density does not matter.
* (iii) also says that the variable is square integrable (`MemLp _ 2`), which the paper's sentence
  means: the real integral and the real variance of Lean are `0` without it. -/
theorem Incognita.Statements.P015.family_regularity
    (ρ : Measure ℝ) {j₀ j₁ : ℝ} (hj : j₀ < j₁) (hJ : Set.Icc j₀ j₁ ⊆ ρ.expFamilyMeans id) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r ∈ Set.Icc j₀ j₁, ∀ m ∈ Set.Icc j₀ j₁, ∀ m' ∈ Set.Icc j₀ j₁,
      (C⁻¹ * (m - m') ^ 2 ≤ ρ.expFamilyDiv id m m' ∧
        ρ.expFamilyDiv id m m' ≤ C * (m - m') ^ 2) ∧
      |ρ.expFamilyDiv id r m - ρ.expFamilyDiv id r m'| ≤ C * |m - m'| ∧
      (MemLp (llr (ρ.expFamily id (ρ.natParam id m)) (ρ.expFamily id (ρ.natParam id m'))) 2
          (ρ.expFamily id (ρ.natParam id r)) ∧
        ∫ y, llr (ρ.expFamily id (ρ.natParam id m)) (ρ.expFamily id (ρ.natParam id m')) y
          ∂(ρ.expFamily id (ρ.natParam id r)) =
            ρ.expFamilyDiv id r m' - ρ.expFamilyDiv id r m ∧
        variance (llr (ρ.expFamily id (ρ.natParam id m)) (ρ.expFamily id (ρ.natParam id m')))
          (ρ.expFamily id (ρ.natParam id r)) ≤ C * (m - m') ^ 2) ∧
      (m < m' → ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Set.Icc 0 (m' - m),
        ρ.expFamilyDiv id (m + h) m' ≤ ρ.expFamilyDiv id m m' - δ * h + C * h ^ 2) := by
  sorry
