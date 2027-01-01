/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftLevels

/-! # P019, `thm:exact`(i): the exact constant without any future end

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Theorem `thm:exact`(i)] Let `F` be a class with a logarithmic box `box`, `K ≥ 2` and
`Ψ` a strong guard for `F`. The learner `Lift_0^Ψ` belongs to `𝓜_0`. For every `x ∈ [1, ∞)`, every
grid with limit `x`, every instance `ν` of elements of `F` and every sub-optimal arm `a`,
`limsup_t E_ν[N_a(t)] / log t ≤ x² C_a`, where `t` runs over all the rounds.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* The learner for imposed grids is the family `g ↦ liftZeroGuard e box β₀ Ψ g`; it does not depend
  on `x`. `β₀ ≥ 1` is the parameter of Definition `def:params`.
* "The grid has limit `x`" is `x_ℓ → x`, with `x_ℓ = g.ratio ℓ`. -/
theorem Incognita.Statements.P019.exact_strong_guard {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    {Ψ : TwoSampleStatistic} (hΨ : IsStrongGuard F Ψ) :
    InfoModel (0 : ℕ∞) (liftZeroGuard e box β₀ Ψ) ∧
      ∀ x : ℝ, 1 ≤ x → ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) →
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) →
          ∀ a : α, 0 < gap ν a →
            limsup (fun t : ℕ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a t ω : ℝ)
              ∂(trajMeasure (liftZeroGuard e box β₀ Ψ g) (Environment.bandit ν))) /
                Real.log t)) atTop ≤ ENNReal.ofReal (x ^ 2) * boxConstant box ν a := by
  sorry
