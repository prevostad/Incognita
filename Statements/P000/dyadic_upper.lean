/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.Instances

/-! # P000, `prop:dyA`: the upper bound with the dyadic margins, `x > 1`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Proposition `prop:dyA`] In the setting of the appendix "Upper bound when `x > 1`"
(`x_ℓ → x ∈ (1, ∞)`; `ϑ_ℓ → 0` and `γ_ℓ → 0` deterministic; `w₀ ≥ 0`, `β ≥ 2`), let `ν ∈ 𝒫` and
`a` a sub-optimal arm. Then `HY(w₀, β, ω^dy, ϑ, γ)` satisfies
`limsup_(t → ∞) E[N_a(t)] / log t ≤ x² / 𝒦_inf(ν_a, m⋆)`; in particular `E[N_a(t)] = O(log t)`.

Differences of form with the paper:
* Arms, grid, instances, expectations and `𝒦_inf(ν_a, m⋆)` (the `toReal` of the primal
  `LMLExplore.Bandits.dInf unitLaws (ν a) m⋆`) as in `Incognita.Statements.P000.hy_tendsto_count`.
* The algorithm is `Incognita.BatchedBandits.hyAlg w₀ β g.hyOmega θ γ g`: HY with the dyadic
  margins `ω^dy` (`Grid.hyOmega`) and activation exponents `θ` and consistency margins `γ` given as
  sequences (on a fixed grid, "deterministic functions of `t_1, …, t_ℓ`" is any sequence), with the
  ranges of Definition `def:hy` for the batches `ℓ ≥ 1` (`ϑ_ℓ ∈ (0, 1]`, `γ_ℓ ∈ (0, 1/2]`) and the
  limits `ϑ_ℓ → 0`, `γ_ℓ → 0` of the setting. The margins of the setting are the dyadic ones,
  which are non-increasing in `(0, 1]` (`Grid.hyOmega_mem`, `Grid.hyOmega_anti`).
* The limit is `x` with `1 < x` and `g.ratio → x`.
* `E[N_a(t)]` at a round `t` of the paper (from `1`) is the integral of
  `pullCount IT.action a t` (pulls in the 0-based rounds `0, …, t - 1`, i.e. the paper's rounds
  `1, …, t`) under the trajectory measure; `log t` is `Real.log t`, `t : ℕ`.
* `limsup_t u_t ≤ L` (with `u_t ≥ 0`, possibly unbounded) is `∀ c > L, ∀ᶠ t in atTop, u_t < c`
  (modelling decision 7); `E[N_a(t)] = O(log t)` is `Asymptotics.IsBigO Filter.atTop`. -/
theorem Incognita.Statements.P000.dyadic_upper {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) [Nonempty α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {θ γ : ℕ → ℝ}
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ₀ : Filter.Tendsto θ Filter.atTop (nhds 0)) (hγ₀ : Filter.Tendsto γ Filter.atTop (nhds 0))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a) :
    (∀ c > x ^ 2 / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
          (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ t : ℕ in Filter.atTop,
        (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
            ∂(Learning.trajMeasure
              (Incognita.BatchedBandits.hyAlg w₀ β g.hyOmega θ γ g : Learning.Algorithm Unit α ℝ)
              (Learning.Environment.bandit ν))) / Real.log t < c) ∧
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℕ ↦ ∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
        ∂(Learning.trajMeasure
          (Incognita.BatchedBandits.hyAlg w₀ β g.hyOmega θ γ g : Learning.Algorithm Unit α ℝ)
          (Learning.Environment.bandit ν)))
      (fun t : ℕ ↦ Real.log t) := by
  sorry
