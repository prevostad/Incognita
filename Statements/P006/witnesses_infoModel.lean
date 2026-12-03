/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.ExampleLearners

/-! # P006, `prop:witnesses`(d): witnesses and exclusions for the information models

One frozen statement of the paper P006 (`papers/P006-batched-setting`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P006, Proposition `prop:witnesses`(d)] Let `K ≥ 2`, and enumerate the arms as
`c_1, …, c_K`. `FL ∈ 𝓜_0`, and, for every arm `c`, the constant family `(Const_c)_{g ∈ 𝒢}` is in
`𝓜_0`. For every `k ∈ ℕ`, `Par^{(k)} ∈ 𝓜_{k+1}` and `Par^{(k)} ∉ 𝓜_k`.

Differences of form with the paper:
* The arms are a finite type `α` with the discrete σ-algebra (`Fintype α`,
  `MeasurableSingletonClass α`); `DecidableEq α` is needed by the counts of `FL^g`, and
  `Nonempty α` (implied by `hK`) by its definition. The enumeration is an equivalence
  `e : Fin K ≃ α`, `c_i = e (i - 1)`; the statement holds for every enumeration.
* A learner for imposed grids is a family `Grid (Fintype.card α) → Algorithm Unit α ℝ`; `𝓜_k` is
  `InfoModel k` with `k : ℕ∞`. `FL = (FL^g)_g` is `fun g ↦ frozenLeaderAlg e g`,
  `Par^{(k)} = (Par^{(k),g})_g` is `fun g ↦ parityAlg k c_1 c_2 g`, and `Const_c` is LML's
  `Algorithm.const (Measure.dirac c)` [INC-P006, Definition `def:exlearners`].
* The integer `s ≥ max(2, K)` of the proposition is not used by this item and does not appear. -/
theorem Incognita.Statements.P006.witnesses_infoModel {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Nonempty α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) :
    Incognita.BatchedBandits.InfoModel 0
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          Incognita.BatchedBandits.frozenLeaderAlg e g) ∧
      (∀ c : α, Incognita.BatchedBandits.InfoModel 0
        (fun _ : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          (Learning.Algorithm.const (MeasureTheory.Measure.dirac c) :
            Learning.Algorithm Unit α ℝ))) ∧
      ∀ k : ℕ,
        Incognita.BatchedBandits.InfoModel ((k + 1 : ℕ) : ℕ∞)
            (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
              (Incognita.BatchedBandits.parityAlg k
                (e ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hK⟩)
                (e ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hK⟩) g : Learning.Algorithm Unit α ℝ)) ∧
          ¬ Incognita.BatchedBandits.InfoModel (k : ℕ∞)
            (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
              (Incognita.BatchedBandits.parityAlg k
                (e ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hK⟩)
                (e ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hK⟩) g :
                Learning.Algorithm Unit α ℝ)) := by
  sorry
