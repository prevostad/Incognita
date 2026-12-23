/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, lem:almost-empty: an empty index under small overlap

[INC-P013, Lemma (lem:almost-empty)]. Let `P̂, P̂'` be laws on `[0, 1]`, `A' ⊆ [0, 1]` a Borel set,
`ϑ ∈ [0, 1)`, `n, n' ≥ 1`, `δ > 0` and `L ∈ (0, 1)` with `P̂'(A') = 1`, `P̂(A') ≤ ϑ` and
`ϑ + √(δ/(2n)) + δ/n' < 1 - L`. Then no pair `(q, q')` of laws on `[0, 1]` satisfies both
`n KL(P̂, q) + n' KL(P̂', q') ≤ δ` and `TV(q, q') ≤ L`.

Form: `P̂ = Ph`, `P̂' = Ph'`; `P̂(A')` is the real value of the measure (`Measure.real`). `n`, `n'`
are integers (sample sizes, as in lem:empty). The budget is in `[0, ∞]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:almost-empty`] The same as lem:empty when the first law gives a small mass
`ϑ` to a set that carries the second one. -/
theorem almost_empty_index {Ph Ph' : ProbabilityMeasure ℝ} (hPh : Ph ∈ unitIntervalLaws)
    (hPh' : Ph' ∈ unitIntervalLaws) {A' : Set ℝ} (hA' : MeasurableSet A')
    (hA'01 : A' ⊆ Set.Icc (0 : ℝ) 1) {ϑ : ℝ} (hϑ : ϑ ∈ Set.Ico (0 : ℝ) 1) {n n' : ℕ} (hn : 1 ≤ n)
    (hn' : 1 ≤ n') {δ L : ℝ} (hδ : 0 < δ) (hL : L ∈ Set.Ioo (0 : ℝ) 1)
    (hPhA' : (Ph' : Measure ℝ).real A' = 1) (hPhA : (Ph : Measure ℝ).real A' ≤ ϑ)
    (hsmall : ϑ + √(δ / (2 * n)) + δ / n' < 1 - L) :
    ¬∃ q ∈ unitIntervalLaws, ∃ q' ∈ unitIntervalLaws,
      (n : ℝ≥0∞) * klDiv (Ph : Measure ℝ) q + (n' : ℝ≥0∞) * klDiv (Ph' : Measure ℝ) q' ≤
        ENNReal.ofReal δ ∧ unitIpm unitTvClass q q' ≤ L := by
  sorry

end Incognita.Statements.P013
