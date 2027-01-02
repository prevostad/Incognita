/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustRuns

/-! # P021, lem:best: the best arm is rarely underestimated

[INC-P021, Lemma (lem:best)]. Let `(ν, ν') ∈ Θ`, let `j` be a best arm with `b = β_j(δ_j) < 1`, and
let `ε ∈ (0, 1/2]` with `ε < μ⋆`. There is a random variable `W ≥ 0`, a function of the stacks of
arm `j` only, with `E[e^{(1 + ρ_ε/2) W}] ≤ C_ε^{M+1}`, such that, for every `T` and every
`K ≤ t < T`, Robust-Transfer satisfies `{U_j(t) < μ⋆ - ε} ⊂ {W > (1 - b) log t}`. Consequently,
`∑_{t=K}^{T-1} 𝟙(U_j(t) < μ⋆ - ε) ≤ e^{W/(1-b)}`, and the expectation of this sum is at most
`2 C_ε^{M+1} / (ρ_ε (1 - b)) T^b`.

Form. `ρ_ε` and `C_ε` are `r` and `C`, as in `Incognita.Statements.P021.divergence_moment`. The
lemma is about the stacks, so the game is on the stack model of [INC-P016]: a point `ω` is the
triple of a point of the source space (the variable `U'` and the source stacks), of the online
randomisation, of any law `Q`, and of the target stacks. The run is `priorStackHist`, and
Robust-Transfer is given by choice functions `f` (`IsRobustTransferRule`), with any rule for the
ties. `W` is a real function of the target stack of `j` and of its `M` source stacks; it is chosen
before the learner, the randomisation, the sizes `N` and `T`, on which it does not depend, as the
paper says before the lemma. The sizes `N'(T)` of the horizon `T` are any measurable map `N`, and
the index `U_j(t)` depends on `T` through them only, so the statement is for every `N`, `t ≥ K` and
`T`. The inclusion of events is almost sure, since `W` is real. The sum of the indicators is the
number of these rounds, and its expectation is a lower integral.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P021

/-- [INC-P021, Lemma `lem:best`] **The best arm**: the index of a best arm `j` is below `μ⋆ - ε` at
the round `t` only if `W > (1 - b) log t`, where `W` depends on the stacks of `j` only and has an
exponential moment of order `1 + ρ_ε/2`; so this happens at most `e^{W/(1-b)}` times, and `O(T^b)`
times in expectation. -/
theorem best_arm_index {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {j : α} (hj : (ν j)[id] = bestMean ν) {b : ℝ}
    (hb : b = β j (meanDrift ν ν' j)) (hb1 : b < 1) {ε r C : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hεμ : ε < bestMean ν)
    (hr : r = ε ^ 2 / Real.log (1 / ε)) (hC : C = 1 + (ε ^ 2)⁻¹ * (1 + 2 / r)) :
    ∃ W : (ℕ → ℝ) × (Fin M → ℕ → ℝ) → ℝ, Measurable W ∧ (∀ y, 0 ≤ W y) ∧
      ∫⁻ y, ENNReal.ofReal (Real.exp ((1 + r / 2) * W y))
          ∂((Measure.infinitePi fun _ : ℕ ↦ ν j).prod
            (Measure.infinitePi fun i : Fin M ↦ Measure.infinitePi fun _ : ℕ ↦ ν' (j, i))) ≤
        ENNReal.ofReal (C ^ (M + 1)) ∧
      ∀ {𝒱 : Type*} [MeasurableSpace 𝒱] (Q : Measure 𝒱) [IsProbabilityMeasure Q]
        (f : (n : ℕ) → Source (α × Fin M) × 𝒱 × (Fin n → α × ℝ) → α), (∀ n, Measurable (f n)) →
        IsRobustTransferRule β f →
        ∀ N : SourceSpace (α × Fin M) → α × Fin M → ℕ, Measurable N →
          let P := priorStackMeasure (sourceMeasure ν') Q ν
          let U : SourceSpace (α × Fin M) × 𝒱 × (α → ℕ → ℝ) → ℕ → ℝ := fun ω t ↦
            robustIndex β t
              (sourceData N ω.1, priorStackHist f t (sourceData N ω.1, ω.2.1, ω.2.2)) j
          let w : SourceSpace (α × Fin M) × 𝒱 × (α → ℕ → ℝ) → ℝ := fun ω ↦
            W (ω.2.2 j, fun i ↦ ω.1.2 (j, i))
          (∀ᵐ ω ∂P, ∀ t : ℕ, Fintype.card α ≤ t → U ω t < bestMean ν - ε →
            (1 - b) * Real.log t < w ω) ∧
          (∀ᵐ ω ∂P, ∀ T : ℕ,
            (((Finset.Ico (Fintype.card α) T).filter fun t ↦ U ω t < bestMean ν - ε).card : ℝ) ≤
              Real.exp (w ω / (1 - b))) ∧
          ∀ T : ℕ, ∫⁻ ω,
            (((Finset.Ico (Fintype.card α) T).filter fun t ↦ U ω t < bestMean ν - ε).card : ℝ≥0∞)
              ∂P ≤ ENNReal.ofReal (2 * C ^ (M + 1) / (r * (1 - b)) * (T : ℝ) ^ b) := by
  sorry

end Incognita.Statements.P021
