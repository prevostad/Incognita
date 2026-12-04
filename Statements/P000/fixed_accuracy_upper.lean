/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.Instances

/-! # P000, `prop:fixedC`: the bound for a fixed accuracy, `x = 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Proposition `prop:fixedC`] In the setting of the appendix "Upper bound when
`x = 1`" (`x_ℓ → 1`; margins `ω_ℓ ∈ (0, 1]` non-increasing with `ω_ℓ → 0`; `ϑ` and `γ` the
defaults; `w₀ ≥ 0`, `β ≥ 2`), let `ν ∈ 𝒫`, `a` a sub-optimal arm, and `ε₀`, `C₁` the constants of
[INC-P000, Definition `def:constC`]: a tilt `θ > 0` of Lemma `lem:theta`(i) for `ν_a` with its
`c_θ`, `ε_θ` of Lemma `lem:theta`(ii), `ε₀ = min((m⋆ - m₂)/5, ε_θ, d_a/(4c⋆))` and
`C₁ = 2/d_a + 4c⋆/d_a²`, where `d_a = 𝒦_inf(ν_a, m⋆)` and `c⋆ = (2 - m⋆)/(1 - m⋆)`. Then for every
`ε ∈ (0, ε₀]` there is `R(ε) < ∞`, independent of `L`, such that for every `L ≥ 1`
`E[N_a(t_L)] ≤ log t_L / d_a + C₁ ε log t_L + R(ε)`.

Differences of form with the paper:
* Arms, grid, instances, expectations, `m⋆` (`ms`), `Δ = m⋆ - m₂` (`m₂` is `ms - Δ`), `d_a` (the
  `toReal` of the primal `dInf unitLaws (ν a) m⋆`) and the tilt as in
  `Incognita.Statements.P000.constants_xone`: the statement is made for every `θ` satisfying
  Lemma `lem:theta`(i) for `ν_a`, with `c_θ`, `ε_θ`, `c⋆`, `ε₀`, `C₁` given by their defining
  equations.
* HY is `Incognita.BatchedBandits.hyAlg w₀ β ωs g.hyTheta g.hyGamma g` with the setting of the
  appendix as in `Incognita.Statements.P000.low_batches_mass` (margins `ωs` in `(0, 1]` for
  `ℓ ≥ 1`, non-increasing, `ωs → 0`; the default `ϑ`, `γ`; `x_ℓ → 1`).
* The paper gives `R(ε)` explicitly as `t_(ℓ₅(ε)-1) + K + C_π(ε) + C_ε/ρ_ε² + C₄(ε)`, built from
  ranks and sums defined in its appendix; the statement keeps its content, a constant `R`
  depending on `ε` (and on the instance, the parameters and the grid) but not on `L`, as an
  existential `∃ R : ℝ` after `ε` and before `L`. -/
theorem Incognita.Statements.P000.fixed_accuracy_upper {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) [Nonempty α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds 1))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {ωs : ℕ → ℝ}
    (hωs : ∀ ℓ, 1 ≤ ℓ → ωs ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hωs_anti : ∀ ℓ ℓ', 1 ≤ ℓ → ℓ ≤ ℓ' → ωs ℓ' ≤ ωs ℓ)
    (hωs_lim : Filter.Tendsto ωs Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    {ms Δ da : ℝ} (hms : ms = ⨆ b, ∫ y, id y ∂(ν b))
    (hΔ : (∃ c, 0 < Bandits.gap ν c ∧ Bandits.gap ν c = Δ) ∧
      ∀ c, 0 < Bandits.gap ν c → Δ ≤ Bandits.gap ν c)
    (hda : da = (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ms).toReal)
    {θ cθ εθ : ℝ}
    (hθ : 0 < θ ∧ ∫ y, Real.exp (θ * (y - ms)) ∂(ν a) < 1 ∧
      ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a) < 1 - ms)
    (hcθ : cθ = 1 / 2 * min (Real.log (1 / ∫ y, Real.exp (θ * (y - ms)) ∂(ν a)))
      (Real.log ((1 - ms) / ∫ y, (1 - y) * Real.exp (θ * (y - ms)) ∂(ν a))))
    (hεθ : εθ = min (cθ / (6 * θ)) ((1 - ms) * (1 - Real.exp (-(cθ / 2)))))
    {cs ε₀ C₁ : ℝ} (hcs : cs = (2 - ms) / (1 - ms))
    (hε₀ : ε₀ = min (min (Δ / 5) εθ) (da / (4 * cs))) (hC₁ : C₁ = 2 / da + 4 * cs / da ^ 2) :
    ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∃ R : ℝ, ∀ L : ℕ, 1 ≤ L →
      ∫ ω, (Learning.pullCount Learning.IT.action a (g.t L) ω : ℝ)
          ∂(Learning.trajMeasure (Incognita.BatchedBandits.hyAlg w₀ β ωs g.hyTheta g.hyGamma g :
              Learning.Algorithm Unit α ℝ) (Learning.Environment.bandit ν)) ≤
        Real.log (g.t L) / da + C₁ * ε * Real.log (g.t L) + R := by
  sorry
