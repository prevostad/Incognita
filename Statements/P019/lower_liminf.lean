/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `thm:lower`(i): the lower bound on the liminf

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Theorem `thm:lower`(i)] Let `F` be a class, `g` a grid, and `π` a learner batched on
`g` and consistent at the batch ends of `g` on `F`. Let `ν` be an instance of elements of `F` and
`a` a sub-optimal arm such that `(ν_a, m⋆)` is regular in `F`. If
`E_{ν,π}[N_a(t_{ℓ+1})] = O(log t_{ℓ+2})` as `ℓ → ∞`, then
`liminf_ℓ E_{ν,π}[N_a(t_ℓ)] / log t_{ℓ+2} ≥ 1 / 𝒦_a`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`. The hypothesis `K ≥ 2` is the one of Definition
`def:instance`. There is no hypothesis on the ratios of the grid. -/
theorem Incognita.Statements.P019.lower_liminf
    {F : Set (Measure ℝ)} (hF : IsLawClass F) {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (g : Grid (Fintype.card α)) (π : Algorithm Unit α ℝ) (hb : IsBatched π g)
    (hc : IsConsistentAtBatchEnds π g (productClass (fun _ ↦ F))) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) {a : α} (ha : 0 < gap ν a)
    (hreg : IsRegularPair F (ν a) (⨆ b, (ν b)[id]))
    (hlog : (fun ℓ ↦ ∫ ω, (pullCount IT.action a (g.t (ℓ + 1)) ω : ℝ)
      ∂(trajMeasure π (Environment.bandit ν))) =O[atTop] fun ℓ ↦ Real.log (g.t (ℓ + 2))) :
    (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹ ≤
      liminf (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure π (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))) atTop := by
  sorry
