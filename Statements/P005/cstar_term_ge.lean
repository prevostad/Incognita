/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `cor:exact`(iii): every suboptimal arm costs more than `κ Δ_a`

One frozen statement of the paper P005 (`papers/P005-bounded-kurtosis`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P005, Corollary `cor:exact`(iii)] Let `κ > 1` and `ν ∈ 𝓗_κ^α`. For every suboptimal arm
`a`, `Δ_a / 𝒦(ν_a, m⋆) ≥ Δ_a / 𝒦_∞(κ) > κ Δ_a`.

Differences of form with the paper:
* The arms, the instance (`ν ∈ productClass fun _ ↦ kurtosisLaws κ`, Markov), `m⋆` and the gaps
  are as in `cstar_lower_bound` ([INC-P005, Corollary `cor:exact`(i)]); the corollary's
  hypothesis "at least one suboptimal arm" is implied by the suboptimal arm `a` (`0 < gap ν a`).
* `𝒦(ν_a, m⋆)` is `dInf (kurtosisLaws κ) (ν a) m⋆` in `ℝ≥0∞` and `𝒦_∞(κ)` is the positive real
  `kurtKinfInfty κ`; the first inequality is in `ℝ≥0∞` (`ofReal (Δ_a / 𝒦_∞(κ)) ≤ ofReal Δ_a / 𝒦`,
  the term of `C⋆(ν)` as in `cstar_lower_bound`), the second in `ℝ`. -/
theorem Incognita.Statements.P005.cstar_term_ge {α : Type*} [Finite α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    {a : α} (ha : 0 < Bandits.gap ν a) :
    ENNReal.ofReal (Bandits.gap ν a / Incognita.StochasticBandits.kurtKinfInfty κ) ≤
        ENNReal.ofReal (Bandits.gap ν a) /
          LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) (ν a)
            (⨆ b, ∫ x, id x ∂(ν b)) ∧
      κ * Bandits.gap ν a < Bandits.gap ν a / Incognita.StochasticBandits.kurtKinfInfty κ := by
  sorry
