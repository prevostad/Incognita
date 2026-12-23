/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift

/-! # P013, lem:perturb: strict alternatives

[INC-P013, Lemma (lem:perturb)]. Let `(ν, ν') ∈ Θ`, `a` an arm with `μ_a < μ⋆ < 1`, and `(Q, Q')`
laws on `[0, 1]` with `m(Q) ≥ μ⋆`, `d(Q, Q') ≤ L_a` and `KL(ν_a, Q) < ∞`. For `s ∈ (0, 1/2)`, let
`t = s (1 - μ⋆)/2`, `Q_s = (1 - t - s) Q + t ν_a + s δ_1` and
`Q'_s = (1 - t - s) Q' + t ν'_a + s δ_1`. Then `m(Q_s) > μ⋆`, `d(Q_s, Q'_s) < L_a`,
`KL(ν_a, Q_s) ≤ KL(ν_a, Q) + log (1/(1 - t - s))` and
`KL(ν'_a, Q'_s) ≤ min {log (1/t), KL(ν'_a, Q') + log (1/(1 - t - s))}`.

Form: the arm enters only through `P = ν_a`, `P' = ν'_a` (laws on `[0, 1]`, LMLExplore's
`unitIntervalLaws`), `l = L_a` and `μ = μ⋆ > μ_a`, so the statement is about them; `(ν, ν') ∈ Θ`
enters through `d(ν_a, ν'_a) < L_a`, which implies `L_a > 0`. The mixtures `Q_s`, `Q'_s` are
measures, with weights in `ℝ≥0∞` (the reals `1 - t - s`, `t`, `s` are positive). The divergences are
in `[0, ∞]`; the logarithms are nonnegative (`1 - t - s, t ∈ (0, 1)`), so `ENNReal.ofReal` loses
nothing.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Lemma `lem:perturb`] Mixing an alternative pair with `(ν_a, ν'_a)` and `δ_1` makes
its constraints strict and its divergences finite, at a small cost. -/
theorem strict_alternatives {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ}
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    (hPP' : unitIpm 𝓕 P P' < l) {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1)
    {Q Q' : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws) (hQ' : Q' ∈ unitIntervalLaws)
    (hQμ : μ ≤ (Q : Measure ℝ)[id]) (hQQ' : unitIpm 𝓕 Q Q' ≤ l)
    (hKL : klDiv (P : Measure ℝ) Q < ∞) {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ht : t = s * (1 - μ) / 2) {Qs Qs' : Measure ℝ}
    (hQs : Qs = ENNReal.ofReal (1 - t - s) • (Q : Measure ℝ) + ENNReal.ofReal t • (P : Measure ℝ) +
      ENNReal.ofReal s • Measure.dirac 1)
    (hQs' : Qs' = ENNReal.ofReal (1 - t - s) • (Q' : Measure ℝ) +
      ENNReal.ofReal t • (P' : Measure ℝ) + ENNReal.ofReal s • Measure.dirac 1) :
    μ < Qs[id] ∧ unitIpm 𝓕 Qs Qs' < l ∧
    klDiv (P : Measure ℝ) Qs ≤
      klDiv (P : Measure ℝ) Q + ENNReal.ofReal (Real.log (1 / (1 - t - s))) ∧
    klDiv (P' : Measure ℝ) Qs' ≤ min (ENNReal.ofReal (Real.log (1 / t)))
      (klDiv (P' : Measure ℝ) Q' + ENNReal.ofReal (Real.log (1 / (1 - t - s)))) := by
  sorry

end Incognita.Statements.P013
