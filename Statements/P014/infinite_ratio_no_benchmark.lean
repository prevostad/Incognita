/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P014, after `cor:infinite`: no sequence is a lower bound attained by a learner

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`), for the entry SC4 of its
`statement-corrections.md`; its docstring gives the statement in words and every difference of form
with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Corollary `cor:infinite`, the end of the text after it] Let `g` be a grid with
`x_ℓ → ∞`, `B_ℓ / log t_{ℓ+2} → ∞` and `log log t_{ℓ+2} / log t_ℓ → 0`, `ν ∈ 𝒫` and `a` a
sub-optimal arm. "No sequence is both a lower bound for all learners and attained by one of them":
there is no sequence `(s_ℓ)` such that `liminf_ℓ E_{ν,π}[N_a(t_ℓ)] / s_ℓ ≥ 1` for every learner `π`
batched on `g` and consistent at its batch ends, and `limsup_ℓ E_{ν,π}[N_a(t_ℓ)] / s_ℓ ≤ 1` for one
of them.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The hypotheses on the grid are written as in
`Incognita.Statements.P014.infinite_ratio_lower`.
* The sequence is for one `ν` and one `a`: it may depend on them, and it has to be attained for
  them only.
* The terms `s_ℓ` are arbitrary real numbers. The first condition makes them positive for large `ℓ`,
  since the counts are nonnegative and `x / 0 = 0` in Lean: no other sequence than those of the
  paper is concerned.
* The sentence before this one in the paper, "by (iii) the least value can be reached at every other
  end, and by (i) not at all of them", is in `Incognita.Statements.P014.infinite_ratio_parity` and
  in the second claim of `Incognita.Statements.P014.infinite_ratio_lower`. -/
theorem Incognita.Statements.P014.infinite_ratio_no_benchmark {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : Tendsto g.ratio atTop atTop)
    (hlen : Tendsto (fun ℓ ↦ ((g.t ℓ : ℝ) - g.t (ℓ - 1)) / Real.log (g.t (ℓ + 2))) atTop atTop)
    (hloglog : Tendsto (fun ℓ ↦ Real.log (Real.log (g.t (ℓ + 2))) / Real.log (g.t ℓ)) atTop
      (nhds 0))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < gap ν a) :
    ¬ ∃ s : ℕ → ℝ,
      (∀ alg : Algorithm Unit α ℝ, IsBatched alg g →
        IsConsistentAtBatchEnds alg g (unitBandits α) →
        ∀ c < (1 : ℝ), ∀ᶠ ℓ in atTop, c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / s ℓ) ∧
      ∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
        IsConsistentAtBatchEnds alg g (unitBandits α) ∧
        ∀ c > (1 : ℝ), ∀ᶠ ℓ in atTop, (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν))) / s ℓ < c := by
  sorry
