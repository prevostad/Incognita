/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P006, `lem:consist-regret`: consistency at the batch ends, with counts or with the regret

One frozen statement of the paper P006 (`papers/P006-batched-setting`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P006, Lemma `lem:consist-regret`] Let `E ⊆ 𝒫`, `g` a grid and `π` a learner. Then `π`
is consistent at the batch ends of `g` on `E` if and only if `ℛ_{ν,π}(t_ℓ) / t_ℓ^p → 0` as
`ℓ → ∞` for every `ν ∈ E` and every `p > 0`.

Differences of form with the paper:
* The arms are a finite type `α` with the discrete σ-algebra (`Fintype α`,
  `MeasurableSingletonClass α`); `DecidableEq α` is needed to count. A learner is an LML algorithm
  `Algorithm Unit α ℝ`, a grid a `Grid (Fintype.card α)`, `𝒫` is `unitBandits α`.
* Consistency at the batch ends is `IsConsistentAtBatchEnds alg g E`, as in the frozen statements
  of `thm:main`; both sides quantify over the Markov kernels `ν ∈ E` (`∀ [IsMarkovKernel ν]`, the
  binder of `IsConsistentAtBatchEnds` and of LMLExplore's `IsConsistent`; every member of `𝒫` is
  one, `isMarkovKernel_of_mem_unitBandits`).
* The regret `ℛ_{ν,π}(t)` is the expectation of LML's pathwise regret
  `regret ν IT.action t = t m⋆ - ∑_{s < t} m_{A_s}` under `trajMeasure alg (Environment.bandit ν)`,
  equal to the paper's `∑_c Δ_c E[N_c(t)]` by `lem:counts`(ii) (frozen as
  `Incognita.Statements.P006.regret_eq_and_bounds`); rounds from `0`, no shift at `t ℓ`. The limit
  runs over all `ℓ ∈ ℕ` (the value at `ℓ = 0`, where `t 0 = 0`, does not affect it).
* The paper's convention `K ≥ 2` is not needed and not added. -/
theorem Incognita.Statements.P006.isConsistentAtBatchEnds_iff_regret {α : Type*} [Fintype α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} (hE : E ⊆ Incognita.BatchedBandits.unitBandits α)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (alg : Learning.Algorithm Unit α ℝ) :
    Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g E ↔
      ∀ ν ∈ E, ∀ [ProbabilityTheory.IsMarkovKernel ν], ∀ p : ℝ, 0 < p →
        Filter.Tendsto (fun ℓ : ℕ ↦ (∫ ω, Bandits.regret ν Learning.IT.action (g.t ℓ) ω
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν))) / (g.t ℓ : ℝ) ^ p)
          Filter.atTop (nhds 0) := by
  sorry
