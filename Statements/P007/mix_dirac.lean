/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # P007, `lem:mix`: mixing a law with a point mass

One frozen statement of the paper P007 (`papers/P007-stochastic-setting`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P007, Lemma `lem:mix`] For every law `P`, every `x ∈ ℝ` and every `η ∈ [0, 1)`, the law
`Q := (1 - η) P + η δ_x` satisfies `KL(P, Q) ≤ log (1 / (1 - η))`. If `P ∈ 𝒫_1`, then `Q ∈ 𝒫_1`
and `m(Q) = (1 - η) m(P) + η x`.

Differences of form with the paper:
* A law is a probability measure `P : Measure ℝ` (`[IsProbabilityMeasure P]`), and `𝒫_1` is the
  condition `Integrable id` on a probability measure (Definition `def:laws`).
* The mixture `(1 - η) P + η δ_x` is written with `ENNReal.ofReal` scalar weights on `Measure ℝ`,
  and `IsProbabilityMeasure Q` is stated explicitly as part of the conclusion ("the law `Q`").
* `KL` is Mathlib's `klDiv`, in `ℝ≥0∞`; the real bound `log (1 / (1 - η)) ≥ 0` is embedded via
  `ENNReal.ofReal`. -/
theorem Incognita.Statements.P007.mix_dirac {P : MeasureTheory.Measure ℝ}
    [MeasureTheory.IsProbabilityMeasure P] (x : ℝ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    let Q : MeasureTheory.Measure ℝ :=
      ENNReal.ofReal (1 - η) • P + ENNReal.ofReal η • MeasureTheory.Measure.dirac x
    MeasureTheory.IsProbabilityMeasure Q ∧
      InformationTheory.klDiv P Q ≤ ENNReal.ofReal (Real.log (1 / (1 - η))) ∧
      (MeasureTheory.Integrable id P →
        MeasureTheory.Integrable id Q ∧ ∫ y, id y ∂Q = (1 - η) * (∫ y, id y ∂P) + η * x) := by
  sorry
