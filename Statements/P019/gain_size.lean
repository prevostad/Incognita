/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftFailures

/-! # P019, `lem:gain`(i): the guard does not disturb the right rejections

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Lemma `lem:gain`(i)] Suppose that there is a guard, as in case (b) or (c) of Theorem
`thm:schedule`. For `k` large, if `ℬ⁴_{i_k}` does not hold, then `τ_k(c, o) = S_{i_k}(c, o)` for
every sub-optimal arm `c` and every optimal arm `o`.

The conventions are in the docstring of `Incognita.Statements.P019.chain_law`. The setting is that
of `Incognita.Statements.P019.schedule_transfer`, in its cases (b) and (c).
* `b c o` is the constant `c_{c,o}` of Definition `def:bad`, which enters `ℬ⁴_j`
  (`Lift.guardFailure`): a constant given by (G1) for `(ν_c, ν_o)`, larger than `𝒦_F(ν_c, m⋆)` if
  the guard is strong. The claim holds for every such choice.
* `τ_k(c, o)` is `Lift.testSize` at the level `i_k` and the confidence `φ_k`, in `ℕ∞`. "For `k`
  large" does not depend on the pair `p` of seeds and stacks. -/
theorem Incognita.Statements.P019.gain_size {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box)
    {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) (g : Grid (Fintype.card α)) (D : LiftSchedule) (hD : D.IsSchedule g)
    (hadm : D.IsAdmissible (Fintype.card α) β₀) (Ψ : TwoSampleStatistic)
    (hΨ : (IsGuard F Ψ ∧ Tendsto D.conf atTop (nhds 0)) ∨ IsStrongGuard F Ψ)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) (b : α → α → ℝ)
    (hb : ∀ c o, 0 < gap ν c → gap ν o = 0 → Ψ.Detects (ν c) (ν o) (b c o) ∧
      (IsStrongGuard F Ψ →
        LMLExplore.Bandits.dInf F (ν c) (⨆ i, (ν i)[id]) < ENNReal.ofReal (b c o))) :
    ∀ᶠ k : ℕ in atTop, ∀ p : Lift.Seed α × (α → ℕ → ℝ),
      p ∉ Lift.guardFailure box β₀ Ψ ν b (D.testLevel k) →
        ∀ c o, 0 < gap ν c → gap ν o = 0 →
          Lift.testSize box β₀ Ψ p.1 p.2 (D.testLevel k) (D.conf k) c o =
            Lift.testCost box β₀ p.1 p.2 (D.testLevel k) c o := by
  sorry
