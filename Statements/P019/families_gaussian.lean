/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box
public import Incognita.StochasticBandits.FirstOrderIndices

/-! # P019, `cor:families`(c): an optimal box for the Gaussian laws

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Corollary `cor:families`(c), with its sentence "In each case"] Let `F` be the class
of the Gaussian laws of positive variance.
1. For all `P, Q ∈ F` with `m(P) < m(Q)`, the pair `(P, m(Q))` is regular in `F`.
2. For every instance `ν` of elements of `F` and every sub-optimal arm `a`,
   `𝒦_a = (1/2) log(1 + Δ_a² / σ_a²)`, where `σ_a²` is the variance of the arm `a`.
3. The policy of [CHK18] is an optimal box on `F`. In particular there is an optimal box.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* The Gaussian laws of positive variance are `gaussianLaws`. In 2, `Δ_a` is `gap ν a`, `σ_a²` is
  `Var[id; ν a]`, and the value, a nonnegative real number, is embedded in `ℝ≥0∞`. The arms are any
  finite type: `K ≥ 2` follows from the existence of a sub-optimal arm.
* The policy of [CHK18, (13)] is the index policy for `chkIndex`: it pulls each arm three times
  first, then, `n` being the number of rounds played, an arm of largest index
  `X̄_a + S_a √(n^{2 / (N_a - 2)} - 1)`. The order of the first pulls and the ties are arbitrary:
  the claim is for every learner that follows the index, and it says that there is one. -/
theorem Incognita.Statements.P019.families_gaussian :
    (∀ P ∈ gaussianLaws, ∀ Q ∈ gaussianLaws, P[id] < Q[id] →
      IsRegularPair gaussianLaws P Q[id]) ∧
    (∀ {α : Type*} [Fintype α] [MeasurableSpace α] (ν : Kernel α ℝ),
      ν ∈ productClass (fun _ ↦ gaussianLaws) → ∀ a : α, 0 < gap ν a →
        LMLExplore.Bandits.dInf gaussianLaws (ν a) (⨆ b, (ν b)[id]) =
          ENNReal.ofReal (1 / 2 * Real.log (1 + gap ν a ^ 2 / Var[id; ν a]))) ∧
    (∃ box : Algorithm Unit (Fin 2) ℝ, IsIndexPolicy box chkIndex) ∧
    ∀ box : Algorithm Unit (Fin 2) ℝ, IsIndexPolicy box chkIndex →
      IsOptimalBox gaussianLaws box := by
  sorry
