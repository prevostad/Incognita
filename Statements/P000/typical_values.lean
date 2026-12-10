/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances
public import Incognita.TransferBandits.PriorGame
public import LMLExplore.Bandits.LaiRobbins

/-! # P000, `lem:typ`: the typical values of the log-likelihood ratios under the tilted measure

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:typ`] In the setting of `lem:com` (a batched learner consistent on `𝒫`
realized on the reward stacks, `ν ∈ 𝒫`, a sub-optimal arm `a`, a boundary tilt `G` of `ν_a`,
`s ∈ (0, 1)`, `ρ^± = (1 - s) G + s δ_(0/1)`, `ℓ ≥ 2`, the tilted measure `𝐐 = 𝐐^G_ℓ` and the
log-likelihood ratios `𝓛_1^ρ`, `𝓛_2^ρ` of [INC-P000, Definition `def:Q`]), let `D_G` be as in
Lemma `lem:tilts`(b), `ε_H > 0` and `b > 0`. Let `T_b` be the event on which, for both
`ρ ∈ {ρ⁻, ρ⁺}`, `𝓛_1^ρ ≤ n₀ (KL(ν_a, ρ) + ε_H) + b` and `𝓛_2^ρ ≤ M (KL(G, ρ) + ε_H) + b`
(`n₀ = N_a(t_(ℓ-1))`, `M = N_a(t_ℓ) - n₀`). Then
`𝐐(T_bᶜ) ≤ p_T(b) := 4 e^(-4 ε_H b / D_G²) / (1 - e^(-2 ε_H² / D_G²))`, which does not depend on
`ℓ` and tends to `0` as `b → ∞`.

Differences of form with the paper:
* The setting (the learner `alg`, its realization `σ` on the stacks with `hσ`, the instance, the
  boundary tilt, `s`, `ℓ`, `𝐐` with its defining equation `hQ`, `𝓛_1^ρ`, `𝓛_2^ρ` as the functions
  `S₁ ρ`, `S₂ ρ` of the point with their defining equations `hS₁`, `hS₂`) is that of
  `Incognita.Statements.P000.change_of_measure_stack`, whose docstring gives the differences of
  form.
* "`D_G` as in Lemma `lem:tilts`(b)": `D` is a constant such that, for both `ρ ∈ {ρ⁻, ρ⁺}`,
  `log (dν_a/dρ)` (`ν_a`-a.s.) and `log (dG/dρ)` (`G`-a.s.) take their values in intervals of
  length at most `D` (`hD`, written as in `Incognita.Statements.P000.boundary_tilts_mix`, whose
  existential `D` it is). `D > 0` (`hD₀`) is the paper's convention: `p_T(b)` divides by `D_G²`
  (and any `D_G` can be enlarged).
* `KL` is Mathlib's `InformationTheory.klDiv`, in `ℝ≥0∞`, used through `toReal` (it is finite
  here, the log-densities being bounded); `M` is the difference of the counts, in `ℝ`.
* `T_bᶜ` is written as the set of points on which some `ρ ∈ {ρ⁻, ρ⁺}` violates one of the two
  inequalities, and `𝐐(T_bᶜ) ≤ p_T(b)` as `𝐐(T_bᶜ) ≤ ENNReal.ofReal (p_T(b))`, for every `b > 0`
  (`p_T(b) > 0`). "Does not depend on `ℓ`" is the form of `p_T`, in which `ℓ` does not occur;
  "tends to `0` as `b → ∞`" is the second conjunct. -/
theorem Incognita.Statements.P000.typical_values {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g
      (Incognita.BatchedBandits.unitBandits α))
    (σ : Incognita.TransferBandits.PriorStrategy α)
    (hσ : ∀ (r : ℕ) (h : Fin r → α × ℝ), ∃ f : unitInterval → α,
      (∀ u : ℕ → unitInterval, σ.act r (u, h) = f (u r)) ∧
      (MeasureTheory.volume : MeasureTheory.Measure unitInterval).map f =
        alg.policy r (Incognita.TransferBandits.pairsHist h, ()))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    (G : MeasureTheory.Measure ℝ) (hG : G ∈ Incognita.BatchedBandits.unitLaws)
    (hGmean : ∫ x, x ∂G = ⨆ b, ∫ y, id y ∂(ν b))
    (hGtilt : ∃ (h : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable h ∧
      G = (ν a).withDensity h + cG • MeasureTheory.Measure.dirac 1 ∧
      ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ h y ∧ h y ≤ ENNReal.ofReal (Real.exp C))
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (Q : MeasureTheory.Measure (Incognita.TransferBandits.SourceSpace α))
    (hQ : Q = ((Incognita.TransferBandits.sourceMeasure ν).prod
        (MeasureTheory.Measure.infinitePi fun _ : ℕ ↦ G)).map
      fun p ↦ (p.1.1, Function.update p.1.2 a fun k ↦
        if k < σ.counts (g.t (ℓ - 1)) p.1 a then p.1.2 a k
        else p.2 (k - σ.counts (g.t (ℓ - 1)) p.1 a)))
    (S₁ S₂ : MeasureTheory.Measure ℝ → Incognita.TransferBandits.SourceSpace α → ℝ)
    (hS₁ : ∀ ρ ω, S₁ ρ ω = ∑ j ∈ Finset.range (σ.counts (g.t (ℓ - 1)) ω a),
      Real.log ((ν a).rnDeriv ρ (ω.2 a j)).toReal)
    (hS₂ : ∀ ρ ω, S₂ ρ ω =
      ∑ j ∈ Finset.Ico (σ.counts (g.t (ℓ - 1)) ω a) (σ.counts (g.t ℓ) ω a),
        Real.log (G.rnDeriv ρ (ω.2 a j)).toReal)
    (D : ℝ) (hD₀ : 0 < D)
    (hD : ∀ ρ : MeasureTheory.Measure ℝ,
      (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 0 ∨
        ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 1) →
      (∃ l : ℝ, ∀ᵐ y ∂(ν a), Real.log ((ν a).rnDeriv ρ y).toReal ∈ Set.Icc l (l + D)) ∧
      (∃ l : ℝ, ∀ᵐ y ∂G, Real.log (G.rnDeriv ρ y).toReal ∈ Set.Icc l (l + D)))
    {εH : ℝ} (hεH : 0 < εH) :
    -- `𝐐(T_bᶜ) ≤ p_T(b)` for every `b > 0`
    (∀ b > (0 : ℝ),
      Q {ω | ∃ ρ : MeasureTheory.Measure ℝ,
          (ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 0 ∨
            ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • MeasureTheory.Measure.dirac 1) ∧
          ((σ.counts (g.t (ℓ - 1)) ω a : ℝ) *
                ((InformationTheory.klDiv (ν a) ρ).toReal + εH) + b < S₁ ρ ω ∨
            ((σ.counts (g.t ℓ) ω a : ℝ) - σ.counts (g.t (ℓ - 1)) ω a) *
                ((InformationTheory.klDiv G ρ).toReal + εH) + b < S₂ ρ ω)} ≤
        ENNReal.ofReal
          (4 * Real.exp (-4 * εH * b / D ^ 2) / (1 - Real.exp (-2 * εH ^ 2 / D ^ 2)))) ∧
    -- `p_T(b) → 0` as `b → ∞`
    Filter.Tendsto
      (fun b : ℝ ↦ 4 * Real.exp (-4 * εH * b / D ^ 2) / (1 - Real.exp (-2 * εH ^ 2 / D ^ 2)))
      Filter.atTop (nhds 0) := by
  sorry
