/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.BlockCappedUCB
public import Incognita.TransferBandits.LawDrift
public import Incognita.TransferBandits.SourceClasses

/-! # P010, `thm:main`(b): `BC-UCB` with deterministic source sizes

One frozen statement of the paper P010 (`papers/P010-deterministic-vs-adaptive-sources`); the
docstring of the theorem gives the statement in words and every difference of form with the
paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

/-- [INC-P010, Theorem `thm:main`(b)] For every `K ≥ 2` and every `L ∈ (0,1)^K`: for every
`(ν, ν') ∈ 𝒫_L`, every `n ∈ ℕ^K`, every suboptimal arm `a` and every `T ≥ 3`, the learner `BC-UCB`
with the deterministic sizes `N' ≡ n` satisfies `E[N_a(T)] ≤ 8 log T / Δ_a² + 2`; in particular
`BC-UCB` belongs to `𝒞^det_L`.

Differences of form with the paper:
* arms are a finite type `α` (nonempty, with decidable equality and measurable singletons) with
  `2 ≤ Fintype.card α`, enumerated as `c_1 = e 0, …, c_K = e (K - 1)` by `e` (the paper's `[K]`
  and its order, which `BC-UCB` uses in its first `K` rounds and for its tie rule);
  `L : α → ℝ` with `L k ∈ (0, 1)`; `BC-UCB` is `TransferAlgorithm.bcucb e L`;
* `(ν, ν') ∈ 𝒫_L` is `meanBand L`; "`a` suboptimal" is `∃ b, μ_a < μ_b` with `μ_k = (ν k)[id]`;
  `Δ_a = μ⋆ - μ_a` with `μ⋆ = bestMean ν = ⨆ k, μ_k`;
* the expectation is the Bochner integral of the count `N_a(T)` of the online history under the
  law of the game at horizon `T` with the constant size rule `constSize n`;
* "`BC-UCB` belongs to `𝒞^det_L`" is `IsConsistentAgainst L deterministicStrategies`. -/
theorem Incognita.Statements.P010.bcucb_fixed_sizes {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) {L : α → ℝ} (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ (ν ν' : Kernel α ℝ), (ν, ν') ∈ meanBand L → ∀ (n : α → ℕ) (a : α),
      (∃ b, (ν a)[id] < (ν b)[id]) → ∀ T : ℕ, 3 ≤ T →
        ∫ p, (onlineCount a p.2 : ℝ)
            ∂(gameMeasure ν' (constSize n) ν (TransferAlgorithm.bcucb e L) T) ≤
          8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2 + 2) ∧
      IsConsistentAgainst L deterministicStrategies (TransferAlgorithm.bcucb e L) := by
  sorry
