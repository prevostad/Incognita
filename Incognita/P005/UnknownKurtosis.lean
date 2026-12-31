/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.RelationsKurtosis

/-! # P005, consequence of `cor:exact`: why `κ` must be known

Proof of the frozen statement `Incognita.Statements.P005.unknown_kurtosis_regret` ([INC-P005,
Corollary `cor:exact`, consequence of (i) and (iii)], the paragraph "Why `κ` must be known" of
Section `sec:upper`), from the two lemmas of `Incognita.StochasticBandits.RelationsKurtosis`:

* `Relations.eventually_mul_sum_gap_mul_log_le_regret`, the lower bound `κ' ∑_a Δ_a log T` for
  one `κ' ≥ κ`;
* `Relations.tendsto_regret_div_log_atTop_of_forall_isConsistent`, the limit `E R_T / log T → ∞`,
  since `κ'` is arbitrarily large.
-/

@[expose] public section

namespace Incognita.P005

open Incognita.StochasticBandits

/-- [INC-P005, Corollary `cor:exact`, consequence of (i) and (iii): the paragraph "Why `κ` must be
known" of Section `sec:upper`] Let `κ > 1`, let `ν ∈ 𝓗_κ^α` have at least one suboptimal arm, and
let an algorithm be consistent over `𝓗_{κ'}^α` for every `κ' > 1`. Then, for every `κ' ≥ κ`,
eventually `κ' (∑_a Δ_a) log T ≤ E R_T`, and `E R_T / log T → ∞`. As in the paper: `𝓗_κ ⊆ 𝓗_{κ'}`,
then (i) and (iii) for `κ'`, then `κ' → ∞`. -/
theorem unknown_kurtosis_regret {α : Type*} [Fintype α] [Nontrivial α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {κ : ℝ} (hκ : 1 < κ)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass
      (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ))
    (hsub : ∃ a, 0 < Bandits.gap ν a)
    {alg : Learning.Algorithm Unit α ℝ}
    (halg : ∀ κ' : ℝ, 1 < κ' →
      LMLExplore.Bandits.IsConsistent alg (Incognita.StochasticBandits.productClass
        (fun _ : α ↦ Incognita.StochasticBandits.kurtosisLaws κ'))) :
    (∀ κ' : ℝ, κ ≤ κ' → ∀ᶠ T : ℕ in Filter.atTop,
        κ' * (∑ a, Bandits.gap ν a) * Real.log T ≤
          ∫ ω, Bandits.regret ν Learning.IT.action T ω
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) ∧
      Filter.Tendsto (fun T : ℕ ↦ (∫ ω, Bandits.regret ν Learning.IT.action T ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) / Real.log T)
        Filter.atTop Filter.atTop :=
  ⟨fun κ' hκκ' ↦ Relations.eventually_mul_sum_gap_mul_log_le_regret (hκ.trans_le hκκ') hκκ' hν
      hsub (halg κ' (hκ.trans_le hκκ')),
    Relations.tendsto_regret_div_log_atTop_of_forall_isConsistent hν hsub halg⟩

end Incognita.P005
