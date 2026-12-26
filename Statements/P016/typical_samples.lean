/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.CappedTransferEvents
public import LeanMachineLearning.Online.Bandit.ArrayProbSpace

/-! # P016, lem:cap-event: typical samples

[INC-P016, Lemma (lem:cap-event)]. In the setting of thm:tight, for `t ≥ 3` let `𝒯_t` be the event
that `|X̄_{k,s} - μ_k| < √(2 log t / s)` for every arm `k` and every `1 ≤ s ≤ t`, and `𝒢_t` the
event that `𝒯_t` holds and `W₁(P̂'_{k,n}, ν'_k) < r_t = √(8 / g(t))` for every arm `k` and every
`n ≥ g(t) log t`. For every `t ≥ 3`, `P(𝒯_t^c) ≤ 2 K t^{-3}`. If moreover `g(t) ≥ 8`, then
`P(𝒢_t^c) ≤ 3 K t^{-3}`.

Form: `𝒯_t` and `𝒢_t` are `TypicalTarget` and `TypicalSamples`. They read the stacks only, not the
learner nor the source sizes, so the probabilities are for the law `Bandits.streamMeasure ν` of the
target stacks and, for `𝒢_t`, its product with the law `sourceMeasure ν'` of the source space. The
distance, the bounds `L` and the arm `a` of the setting play no role: every pair of instances with
laws on `[0, 1]` is in `Θ` for the bounds `L ≡ 1`. The rate `g` is that of a schedule.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P016

/-- [INC-P016, Lemma `lem:cap-event`] At a round `t ≥ 3`, the target samples are typical with
probability at least `1 - 2 K t^{-3}`; if `g(t) ≥ 8`, the target samples and the large source
samples are typical with probability at least `1 - 3 K t^{-3}`. -/
theorem typical_samples {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (S : CappedSchedule) {ν ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α)
    (hν' : ν' ∈ unitBandits α) {t : ℕ} (ht : 3 ≤ t) :
    Bandits.streamMeasure ν {X | ¬ TypicalTarget ν t X} ≤
        ENNReal.ofReal (2 * Fintype.card α / (t : ℝ) ^ 3) ∧
      (8 ≤ S.rate t →
        ((sourceMeasure ν').prod (Bandits.streamMeasure ν))
            {p | ¬ TypicalSamples S.rate ν ν' t p.2 p.1.2} ≤
          ENNReal.ofReal (3 * Fintype.card α / (t : ℝ) ^ 3)) := by
  sorry

end Incognita.Statements.P016
