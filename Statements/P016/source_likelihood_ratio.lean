/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Consistency

/-! # P016, lem:source-lr: the likelihood ratio of the source data

[INC-P016, Lemma (lem:source-lr)]. Let `N'(T)` be a size rule and let `ν', ν̃'` be source laws on
`[0, 1]` with `ν'_j ≪ ν̃'_j` for every stack `j`. Then the law of the source data `Z_T` under `ν'`
is absolutely continuous with respect to its law under `ν̃'`, with log-likelihood ratio
`λ = ∑_j ∑_{i ≤ N'_j(T)} log (dν'_j/dν̃'_j)(X'_{j,i})`.

Form: the stacks are indexed by any finite type `ι`; `ν̃'` is `νt'`; the horizon plays no role, so
`N` is one size rule. The law of the source data is `sourceLaw ν' N`. The log-likelihood ratio of
two laws `R ≪ R'` is `log (dR/dR')`, defined up to an `R'`-null set: the identity holds at
`Z_T = sourceData N ω` for almost every `ω` under `ν̃'` (hence also under `ν'`, on the source data).
The logarithms are in `EReal`, with `log 0 = -∞`, and no term is `+∞` outside a null set. The values
of a stack are indexed from `0`. The prior randomisation `U'` is a sequence of independent uniform
variables, in the paper a variable in any measurable space: nothing is lost, since the sizes use
`U'` only through countably many events (blueprint, decision 4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

namespace Incognita.Statements.P016

/-- [INC-P016, Lemma `lem:source-lr`] For a size rule, the log-likelihood ratio of the source data
is the sum of those of the samples received. -/
theorem source_likelihood_ratio {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {ν' νt' : Kernel ι ℝ} (hν' : ν' ∈ unitBandits ι)
    (hνt' : νt' ∈ unitBandits ι) (hac : ∀ j, ν' j ≪ νt' j) {N : SourceSpace ι → ι → ℕ}
    (hN : IsSizeRule N) :
    sourceLaw ν' N ≪ sourceLaw νt' N ∧
    ∀ᵐ ω ∂(sourceMeasure νt'),
      ENNReal.log ((sourceLaw ν' N).rnDeriv (sourceLaw νt' N) (sourceData N ω)) =
        ∑ j, ∑ i ∈ Finset.range (N ω j), ENNReal.log ((ν' j).rnDeriv (νt' j) (ω.2 j i)) := by
  sorry

end Incognita.Statements.P016
