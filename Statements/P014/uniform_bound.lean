/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.TwoAheadBound
public import Incognita.BatchedBandits.TwoAheadLearners

/-! # P014, `cor:uniform`: one bound for all grids

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Corollary `cor:uniform`] Let `X ≥ 1` and let `g` be a grid with `x_ℓ ≤ X` and
`B_ℓ ≥ 2 K ⌈(log t_{ℓ+1})²⌉` for every `ℓ ≥ 2`. Let `ν ∈ 𝒫` and `a` a sub-optimal arm. Then the
learner `TA₃` satisfies, for every `ℓ ≥ 1`, `E_ν[N_a(t_ℓ)] ≤ log t_{ℓ+2} / 𝒦_a
+ 2 X^(1/3) (log t_{ℓ+2})^(2/3) / 𝒦_a + max(t_1^(X³), e^(7X³/Δ_min²)) + 𝓡(ν, a, X)`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
* `TA₃` run on `g` is `ta3 e g`; `e` and `[Nonempty α]` are as in
  `Incognita.Statements.P014.main_upper`.
* `B_ℓ = t_ℓ - t_{ℓ-1}` is a difference of natural numbers, with `t_{ℓ-1} ≤ t_ℓ`. `Δ_min` is
  `minGap ν`, and the remainder `𝓡(ν, a, X)` is `TwoAhead.instanceRemainder ν a X`. -/
theorem Incognita.Statements.P014.uniform_bound {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) {X : ℝ} (hX : 1 ≤ X)
    (g : Grid (Fintype.card α)) (hratio : ∀ ℓ, 2 ≤ ℓ → g.ratio ℓ ≤ X)
    (hlen : ∀ ℓ, 2 ≤ ℓ →
      2 * Fintype.card α * ⌈Real.log (g.t (ℓ + 1)) ^ 2⌉₊ ≤ g.t ℓ - g.t (ℓ - 1))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (ta3 e g) (Environment.bandit ν)) ≤
      Real.log (g.t (ℓ + 2)) /
          (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal +
        2 * X ^ (1 / 3 : ℝ) * Real.log (g.t (ℓ + 2)) ^ (2 / 3 : ℝ) /
          (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal +
        max ((g.t 1 : ℝ) ^ (X ^ 3)) (Real.exp (7 * X ^ 3 / minGap ν ^ 2)) +
        TwoAhead.instanceRemainder ν a X := by
  sorry
