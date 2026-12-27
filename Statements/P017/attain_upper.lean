/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame
public import Incognita.StochasticBandits.WorstCaseRegret

/-! # P017, `thm:attain`, `eq:attain`: the anytime upper bound without richness -/

@[expose] public section

/-- [INC-P017, Theorem `thm:attain`, first claim `eq:attain`] Let `K ≥ 2`, and let `𝒞` be a set of
laws with means in `[a, b]`, variances at most `σ̄²` and `∫ e^{λ(x - μ)} ν(dx) ≤ e^{λ² σ_p² / 2}`
for all `λ`. For every `ε > 0` there are an anytime policy `π` and a constant `C` such that `R_T(π,
ν) ≤ (σ̄ W_K + ε) √T + C` for all `T ≥ 1` and `ν ∈ 𝒞^K`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`), `[DecidableEq α]` (for the
  limit game), `[MeasurableSpace α] [MeasurableSingletonClass α]` (an instance is a `Kernel α ℝ`).
* The three conditions on the laws are `C ⊆ subGaussClass a b σbar σp`. No relation between `a` and
  `b`, or between `σ̄` and `σ_p`, is assumed, as in the paper; `0 < σ̄` is the convention of
  Definition `def:regular`. The class is `C` and the constant is `B`.
* An anytime policy is one LML learner `alg : Algorithm Unit α ℝ`, chosen before `T` and `ν`. The
  bound for every `ν ∈ 𝒞^K` is written on the supremum
  `worstCaseRegret alg (productClass fun _ ↦ C) T`, in `[0, ∞]` (the two are the same:
  `worstCaseRegret_le_iff`), for the rounds `0, …, T - 1` (the paper's `1, …, T`).
* `W_K` is `LimitGame.anytimeValue α` (Definition `def:anytime`), in `[0, ∞]`. -/
theorem Incognita.Statements.P017.attain_upper
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {a b σbar σp : ℝ} (hσ : 0 < σbar)
    (hC : C ⊆ Incognita.StochasticBandits.subGaussClass a b σbar σp) {ε : ℝ} (hε : 0 < ε) :
    ∃ (alg : Learning.Algorithm Unit α ℝ) (B : ℝ), ∀ T : ℕ, 1 ≤ T →
      Incognita.StochasticBandits.worstCaseRegret alg
          (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T ≤
        (ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.anytimeValue α +
          ENNReal.ofReal ε) * ENNReal.ofReal (Real.sqrt T) + ENNReal.ofReal B := by
  sorry
