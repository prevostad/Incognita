/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import LMLExplore.Bandits.LaiRobbins

/-! # P000, `lem:tilts`(a): the divergences of the boundary tilts

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:tilts`(a)] Let `ν ∈ 𝒫` and let `a` be a sub-optimal arm. A boundary
tilt of `ν_a` (Definition `def:tilt`) is a distribution `G` on `[0, 1]` with `E_G[X] = m⋆` and
`G = h ν_a + c_G δ_1`, where `c_G ≥ 0` and `e^(-C) ≤ h ≤ e^C` `ν_a`-a.s. for some `C < ∞`. Then
`inf {KL(ν_a, G) : G boundary tilt of ν_a} = d_a`, and `KL(ν_a, G) ≥ d_a > 0` for every boundary
tilt `G`, where `d_a = 𝒦_inf(ν_a, m⋆)`.

Differences of form with the paper (common to the frozen statements of P000):
* Arms: a finite type `α` with `K = Fintype.card α ≥ 2` (`hK`), as everywhere in the paper; its
  measurable space is arbitrary (only the laws `ν b` are used, not the history of a learner);
  `ν : Kernel α ℝ` in `unitBandits α`, the class `𝒫`; a sub-optimal arm is
  `0 < Bandits.gap ν a`; `m⋆ = ⨆ b, ∫ y, id y ∂(ν b)`.
* `d_a = 𝒦_inf(ν_a, m⋆)` is `LMLExplore.Bandits.dInf unitLaws (ν a) m⋆` (the primal formula, as in
  every frozen statement of P000), and `KL(ν_a, G)` is Mathlib's `InformationTheory.klDiv (ν a) G`,
  both in `ℝ≥0∞`; the infimum is `⨅` in `ℝ≥0∞`.
* Boundary tilt (Definition `def:tilt`, written inline): `G ∈ unitLaws` (a probability measure
  concentrated on `[0, 1]`, "a distribution on `[0, 1]`"), `∫ x, x ∂G = m⋆`, and there are a
  measurable density `h : ℝ → ℝ≥0∞`, `c_G : ℝ≥0∞` and `C : ℝ` with
  `G = (ν a).withDensity h + c_G • δ_1` and `e^(-C) ≤ h ≤ e^C` `ν_a`-a.s. The density is taken
  measurable (`h ν_a` is a measure with density `h`); `c_G ≥ 0` is the type `ℝ≥0∞`, and
  `c_G = ∞` is excluded by `G` being a probability measure. -/
theorem Incognita.Statements.P000.boundary_tilts_kl {α : Type*} [Fintype α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (ν : ProbabilityTheory.Kernel α ℝ)
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a) :
    (⨅ G ∈ {G : MeasureTheory.Measure ℝ | G ∈ Incognita.BatchedBandits.unitLaws ∧
        ∫ x, x ∂G = ⨆ b, ∫ y, id y ∂(ν b) ∧
        ∃ (h : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable h ∧
          G = (ν a).withDensity h + cG • MeasureTheory.Measure.dirac 1 ∧
          ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧ h y ≤ ENNReal.ofReal (Real.exp C)},
        InformationTheory.klDiv (ν a) G) =
      LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b)) ∧
    (∀ G : MeasureTheory.Measure ℝ, G ∈ Incognita.BatchedBandits.unitLaws →
        ∫ x, x ∂G = ⨆ b, ∫ y, id y ∂(ν b) →
        (∃ (h : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable h ∧
          G = (ν a).withDensity h + cG • MeasureTheory.Measure.dirac 1 ∧
          ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧ h y ≤ ENNReal.ofReal (Real.exp C)) →
        LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b)) ≤
          InformationTheory.klDiv (ν a) G) ∧
    0 < LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
      (⨆ b, ∫ y, id y ∂(ν b)) := by
  sorry
