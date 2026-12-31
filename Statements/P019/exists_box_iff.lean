/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `cor:equiv`: logarithmic regret survives batches

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Corollary `cor:equiv`] For every class `F`, the following are equivalent:
(a) there is a logarithmic box on `F`;
(b) for every `K ≥ 2`, there is a learner in `𝓜_0` with `E_ν[N_a(t)] = O(log t)` as `t → ∞`, for
every grid with a limit `x ∈ [1, ∞)`, every instance `ν` of elements of `F` and every sub-optimal
arm `a`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* In (b) the `K` arms are `Fin K`, and a learner for imposed grids is a family `π` indexed by the
  grids. The learner is chosen before the grid, the instance and the arm, as in the paper; the
  constant of the `O` can depend on them. -/
theorem Incognita.Statements.P019.exists_box_iff {F : Set (Measure ℝ)} (hF : IsLawClass F) :
    (∃ box : Algorithm Unit (Fin 2) ℝ, IsLogarithmicBox F box) ↔
      ∀ K : ℕ, 2 ≤ K → ∃ π : Grid K → Algorithm Unit (Fin K) ℝ, InfoModel (0 : ℕ∞) π ∧
        ∀ (g : Grid K) (x : ℝ), 1 ≤ x → Tendsto g.ratio atTop (nhds x) →
          ∀ (ν : Kernel (Fin K) ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) →
            ∀ a : Fin K, 0 < gap ν a →
              (fun t : ℕ ↦ ∫ ω, (pullCount IT.action a t ω : ℝ)
                ∂(trajMeasure (π g) (Environment.bandit ν))) =O[atTop]
                  fun t : ℕ ↦ Real.log t := by
  sorry
