/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.StructuredClass

/-! # P012, `prop:lower`(i): the information at `t_ℓ` covers the horizon `t_{ℓ+1}`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Proposition `prop:lower`(i)] Let `Θ ⊆ 𝒫` satisfy Assumption `ass:class` (finite or
not), take a grid and a learner batched on it and consistent at its batch ends on `Θ`, and let
`θ ∈ Θ`. For every `λ ∈ Θ` with `a⋆(λ) ≠ a⋆(θ)`,
`liminf_ℓ (1 / log t_{ℓ+1}) ∑_b E_θ[N_b(t_ℓ)] KL(θ_b, λ_b) ≥ 1`.

Differences of form with the paper. Those of the class, common to the frozen statements of P012,
are listed in the docstring of `Incognita.Statements.P012.boundary_le_structured` (arms,
Assumption `ass:class` as `IsStructuredClass Θ`, `a⋆(θ) = bestArm θ`, constants in `ℝ≥0∞`). Those
of the learners, common to the frozen statements of P012 that involve a learner, are the
conventions of P000 and P006:
* The arms carry the discrete σ-algebra (`MeasurableSingletonClass α`); `DecidableEq α` is needed to
  count pulls. `[IsMarkovKernel θ]` is implied by `θ ∈ Θ ⊆ 𝒫` and only makes
  `Environment.bandit θ` well formed.
* Grid: `g : Grid (Fintype.card α)` [INC-P006]: `0 = t 0 < t 1 < ⋯` with `t 1 ≥ max(2, K)`;
  `log t_ℓ` is `Real.log (g.t ℓ)`; a ratio limit `x` is `Tendsto g.ratio atTop (𝓝 x)` with
  `1 ≤ x` (Definition `def:grid` takes `x ∈ [1, ∞)`).
* Learner: an LML algorithm `alg : Algorithm Unit α ℝ`, batched on `g` (`IsBatched alg g`,
  Definition `def:infomodel`) and consistent at the batch ends of `g` on `Θ`
  (`IsConsistentAtBatchEnds alg g Θ`, Definition `def:consistent`; under `ass:class` the arms with
  `Δ_b > 0` are those `≠ a⋆(θ)`). Rounds are numbered from `0`; quantities at the batch ends are
  unchanged: `N_b(t_ℓ)` is `pullCount IT.action b (g.t ℓ)`, `E_θ` the integral under
  `trajMeasure alg (Environment.bandit θ)`, and the regret `R_θ(t_ℓ)` is
  `∑_b Δ_b(θ) E_θ[N_b(t_ℓ)]` [INC-P006, Definition `def:counts`].
* `liminf` and `limsup` are those of `ℝ≥0∞` (`Filter.liminf`, `Filter.limsup`), which exist
  without junk values (AGENTS.md §6.5); the real nonnegative quantities enter through
  `ENNReal.ofReal`, `KL(θ_b, λ_b) ∈ [0, ∞]` is Mathlib's `klDiv`, and `E_θ[N_b] · ∞ = 0` when
  `E_θ[N_b] = 0` (the paper's convention `0 · ∞ = 0`). The terms at `ℓ = 0` (`t 0 = 0`) do not
  matter. Here `log t_{ℓ+1} > 0` for every `ℓ`. -/
theorem Incognita.Statements.P012.one_batch_ahead {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    {l : ProbabilityTheory.Kernel α ℝ} (hl : l ∈ Θ) (hla : Bandits.bestArm l ≠ Bandits.bestArm θ) :
    1 ≤ Filter.liminf (fun ℓ : ℕ ↦
      (∑ b, ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) *
          InformationTheory.klDiv (θ b) (l b)) /
        ENNReal.ofReal (Real.log (g.t (ℓ + 1)))) Filter.atTop := by
  sorry
