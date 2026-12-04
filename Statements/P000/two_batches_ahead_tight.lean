/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P000, `lem:twobatches`(i): two batches ahead, in probability

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:twobatches`(i)] Let the grid have `liminf_ℓ B_ℓ / t_ℓ > 0`, let the
learner be batched and consistent on `𝒫`, let `ν ∈ 𝒫` and let `a` be a sub-optimal arm. If the
number of pulls of `a` in batch `ℓ` is tight at the scale `log t_(ℓ+1)`,
`lim_(C→∞) limsup_ℓ P_ν(N_a(t_ℓ) - N_a(t_(ℓ-1)) > C log t_(ℓ+1)) = 0`, then for every
`ε ∈ (0, 1)`, `P_ν(N_a(t_(ℓ-1)) ≤ (1 - ε) log t_(ℓ+1) / d_a) → 0` as `ℓ → ∞`, with
`d_a = 𝒦_inf(ν_a, m⋆)`.

Differences of form with the paper (common to the frozen statements of P000, as in
`Incognita.Statements.P000.two_batches_ahead`):
* Arms, grid, instances, `d_a`, the batched consistent learner and `liminf_ℓ B_ℓ / t_ℓ > 0`
  (`hB`) as in `two_batches_ahead`; `P_ν` is `(trajMeasure alg (Environment.bandit ν)).real`, a
  probability measure.
* Tightness: `p_ℓ(C) = P_ν(N_a(t_ℓ) - N_a(t_(ℓ-1)) > C log t_(ℓ+1))` is nonincreasing in `C`, so
  `lim_(C→∞) limsup_ℓ p_ℓ(C) = 0` is equivalent to `∀ η > 0, ∃ C, ∀ᶠ ℓ in atTop, p_ℓ(C) ≤ η`
  (`htight`), the form used here; the difference of counts is taken in `ℝ`.
* The paper's indices are kept; `ℓ - 1` is the natural subtraction, which only changes the terms
  at `ℓ = 0`, irrelevant to the limits. -/
theorem Incognita.Statements.P000.two_batches_ahead_tight {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (hB : ∃ b > (0 : ℝ), ∀ᶠ ℓ in Filter.atTop, b < ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / g.t ℓ)
    (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g
      (Incognita.BatchedBandits.unitBandits α))
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    (htight : ∀ η > (0 : ℝ), ∃ C : ℝ, ∀ᶠ ℓ in Filter.atTop,
      (Learning.trajMeasure alg (Learning.Environment.bandit ν)).real
        {ω | C * Real.log (g.t (ℓ + 1)) <
          (Learning.pullCount Learning.IT.action a (g.t ℓ) ω : ℝ) -
            Learning.pullCount Learning.IT.action a (g.t (ℓ - 1)) ω} ≤ η) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1, Filter.Tendsto
      (fun ℓ ↦ (Learning.trajMeasure alg (Learning.Environment.bandit ν)).real
        {ω | (Learning.pullCount Learning.IT.action a (g.t (ℓ - 1)) ω : ℝ) ≤
          (1 - ε) * Real.log (g.t (ℓ + 1)) /
            (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
              (⨆ b, ∫ y, id y ∂(ν b))).toReal})
      Filter.atTop (nhds 0) := by
  sorry
