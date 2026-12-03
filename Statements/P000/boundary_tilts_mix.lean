/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import LMLExplore.Bandits.LaiRobbins

/-! # P000, `lem:tilts`(b): the two instances built from a boundary tilt

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:tilts`(b)] Let `ν ∈ 𝒫`, let `a` be a sub-optimal arm, let `G` be a
boundary tilt of `ν_a` (Definition `def:tilt`: a distribution on `[0, 1]` with `E_G[X] = m⋆` and
`G = h ν_a + c_G δ_1`, `c_G ≥ 0`, `e^(-C) ≤ h ≤ e^C` `ν_a`-a.s.) and `s ∈ (0, 1)`, and let
`ρ⁻ = (1 - s) G + s δ_0`, `ρ⁺ = (1 - s) G + s δ_1`. Then
* `E_(ρ⁻)[X] < m⋆ < E_(ρ⁺)[X] < 1`;
* for `ρ ∈ {ρ⁻, ρ⁺}`, `ν_a ≪ ρ` and `G ≪ ρ`, and `log (dν_a/dρ)` (`ν_a`-a.s.) and `log (dG/dρ)`
  (`G`-a.s.) take their values in intervals of length at most some `D_G < ∞`;
* for `ρ ∈ {ρ⁻, ρ⁺}`, `KL(ν_a, ρ) ≤ KL(ν_a, G) + log (1 / (1 - s))` and
  `KL(G, ρ) ≤ log (1 / (1 - s))`.

Differences of form with the paper (common to the frozen statements of P000):
* Arms, instance, `m⋆` and the boundary tilt as in `Incognita.Statements.P000.boundary_tilts_kl`
  (the tilt is the hypotheses `hG`, `hGmean`, `hGtilt`, with a measurable density `h : ℝ → ℝ≥0∞`
  and `c_G : ℝ≥0∞`).
* `ρ⁻`, `ρ⁺` are written out: `ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • δ_0` and the same
  with `δ_1`; the means are Bochner integrals `∫ x, x ∂ρ`.
* `μ ≪ ρ` is `MeasureTheory.Measure.AbsolutelyContinuous μ ρ`. The densities are Mathlib's
  `Measure.rnDeriv`, in `ℝ≥0∞`, and their logarithms are taken of their `toReal` (where
  `ν_a ≪ ρ`, the density is positive and finite `ν_a`-a.s.); "values in an interval of length at
  most `D_G`" is `∃ l, ∀ᵐ y, log (…) ∈ [l, l + D_G]`, with one `D_G` for both `ρ`
  and both densities (the paper's `D_G`, which `lem:typ` uses for both `ρ`).
* `KL` is Mathlib's `InformationTheory.klDiv`, in `ℝ≥0∞`, and `log (1 / (1 - s))` is embedded with
  `ENNReal.ofReal` (it is positive). -/
theorem Incognita.Statements.P000.boundary_tilts_mix {α : Type*} [Fintype α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (ν : ProbabilityTheory.Kernel α ℝ)
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    (G : MeasureTheory.Measure ℝ) (hG : G ∈ Incognita.BatchedBandits.unitLaws)
    (hGmean : ∫ x, x ∂G = ⨆ b, ∫ y, id y ∂(ν b))
    (hGtilt : ∃ (h : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable h ∧
      G = (ν a).withDensity h + cG • MeasureTheory.Measure.dirac 1 ∧
      ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧ h y ≤ ENNReal.ofReal (Real.exp C))
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x, x ∂(ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 0) <
        ⨆ b, ∫ y, id y ∂(ν b) ∧
      ⨆ b, ∫ y, id y ∂(ν b) <
        ∫ x, x ∂(ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 1) ∧
      ∫ x, x ∂(ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 1) <
        1) ∧
    (∃ D : ℝ, ∀ ρ : MeasureTheory.Measure ℝ,
      (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 0 ∨
        ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 1) →
      MeasureTheory.Measure.AbsolutelyContinuous (ν a) ρ ∧
      MeasureTheory.Measure.AbsolutelyContinuous G ρ ∧
      (∃ l : ℝ, ∀ᵐ y ∂(ν a), Real.log ((ν a).rnDeriv ρ y).toReal ∈ Set.Icc l (l + D)) ∧
      (∃ l : ℝ, ∀ᵐ y ∂G, Real.log (G.rnDeriv ρ y).toReal ∈ Set.Icc l (l + D))) ∧
    (∀ ρ : MeasureTheory.Measure ℝ,
      (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 0 ∨
        ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 1) →
      InformationTheory.klDiv (ν a) ρ ≤
          InformationTheory.klDiv (ν a) G + ENNReal.ofReal (Real.log (1 / (1 - s))) ∧
        InformationTheory.klDiv G ρ ≤ ENNReal.ofReal (Real.log (1 / (1 - s)))) := by
  sorry
