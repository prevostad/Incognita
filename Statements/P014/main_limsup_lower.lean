/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P014, after `thm:main`: the lower bound without logarithmic counts

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`), for the entry SC1 of its
`statement-corrections.md`; its docstring gives the statement in words and every difference of form
with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:main`, the paragraph "Scope" after it] Let `g` be a grid with
`limsup_ℓ x_ℓ < ∞`, `π` a learner batched on `g` and consistent at its batch ends, `ν ∈ 𝒫` and `a` a
sub-optimal arm. Then `limsup_ℓ E_ν[N_a(t_ℓ)] / log t_{ℓ+2} ≥ 1 / 𝒦_a`: "without the condition of
logarithmic counts, it [the lower bound (i)] holds with a `limsup`".

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`; there, `limsup u_ℓ ≥ L` is
`∀ c < L, ∃ᶠ ℓ in atTop, c < u_ℓ`. The hypotheses are those of
`Incognita.Statements.P014.main_lower` without the one on the counts. -/
theorem Incognita.Statements.P014.main_limsup_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a) :
    ∀ c < 1 / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∃ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)) := by
  sorry
