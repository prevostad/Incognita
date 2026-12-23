/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, lem:empty: an empty index

[INC-P013, Lemma (lem:empty)]. Let `P̂, P̂'` be laws with finite disjoint supports, `n, n' ≥ 1`,
`δ > 0` and `L ∈ (0, 1)` with `δ/n + δ/n' < 1 - L`. Then no pair `(q, q')` of laws on `[0, 1]`
satisfies both `n KL(P̂, q) + n' KL(P̂', q') ≤ δ` and `TV(q, q') ≤ L`.

Form: `P̂ = Ph` and `P̂' = Ph'` are laws on `[0, 1]` carried by disjoint finite sets `A`, `A'`,
which says that their supports are finite and disjoint. `n`, `n'` are integers (sample sizes, as in
def:naive). The budget is in `[0, ∞]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:empty`] Two laws with disjoint finite supports have no pair of laws close
to them in divergence and within `L < 1` of each other in total variation. -/
theorem empty_index {Ph Ph' : ProbabilityMeasure ℝ} (hPh : Ph ∈ unitIntervalLaws)
    (hPh' : Ph' ∈ unitIntervalLaws) {A A' : Finset ℝ} (hA : (Ph : Measure ℝ) (↑A : Set ℝ)ᶜ = 0)
    (hA' : (Ph' : Measure ℝ) (↑A' : Set ℝ)ᶜ = 0) (hAA' : Disjoint A A') {n n' : ℕ} (hn : 1 ≤ n)
    (hn' : 1 ≤ n') {δ L : ℝ} (hδ : 0 < δ) (hL : L ∈ Set.Ioo (0 : ℝ) 1)
    (hsmall : δ / n + δ / n' < 1 - L) :
    ¬∃ q ∈ unitIntervalLaws, ∃ q' ∈ unitIntervalLaws,
      (n : ℝ≥0∞) * klDiv (Ph : Measure ℝ) q + (n' : ℝ≥0∞) * klDiv (Ph' : Measure ℝ) q' ≤
        ENNReal.ofReal δ ∧ unitIpm unitTvClass q q' ≤ L := by
  sorry

end Incognita.Statements.P013
