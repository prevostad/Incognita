/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustExponent

/-! # P021, thm:logsize (iii): the least exponent with logarithmic sources

[INC-P021, Theorem (thm:logsize), item (iii)]. In the setting of item (i), if a learner satisfies
eq:has with `c̄ = c`, then `liminf_T log (1 ∨ R_T) / log T ≥ max (0, Γ_1)` under `(ν, ν')`. Here
eq:has says that `ℙ(N_1(T) ≤ (D_1(c̄) + ε) log T) → 1` for every `ε > 0`, under the instance
obtained from `(ν, ν')` by replacing `(ν_1, ν'_1)` by `(P, P')`, for every law `P` with
`m(P) < μ_(2)` and `KL(P, ν_1) < ∞` and every `P'` with `KL(P'_i, ν'_{1,i}) < ∞` for all `i`.

Form: that of `Incognita.Statements.P021.log_sources_exponent`. The property eq:has is
`HasLogSourceBound`. The learner may depend on the horizon. The sequence of the lower limit is in
`[0, 1]`, so the real `liminf` is the paper's.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

namespace Incognita.Statements.P021

/-- [INC-P021, Theorem `thm:logsize`(iii)] **The least exponent, logarithmic sources**: a learner
that is as good as Robust-Transfer when the arm `k` is suboptimal, whatever the source laws of `k`,
has a regret exponent at least `max(0, Γ_1)` when `k` is the best arm. -/
theorem log_sources_lower {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {k : α}
    (hk : ∀ j, j ≠ k → (ν j)[id] < (ν k)[id]) {m : ℝ}
    (hm : IsGreatest ((fun j ↦ (ν j)[id]) '' {k}ᶜ) m) (hlow : 0 < ν k (Set.Ico 0 m)) {j : α}
    (hjk : j ≠ k) (hj : (ν j)[id] = m) (hβj : β j (meanDrift ν ν' j) < 1) {c : Fin M → ℝ}
    (hc : ∀ i, 0 < c i) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : IsSourceStrategy ρ) (hsize : ∀ T ω i, ρ T ω (k, i) = ⌊c i * Real.log T⌋₊)
    {π : ℕ → PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ : HasLogSourceBound β ν' ρ ν π k m c) :
    max 0 (logExponentAt (β k) m c (lowStartRatio (ν k) m).toReal (fun i ↦ ν' (k, i)) 1) ≤
      liminf (fun T : ℕ ↦ Real.log (max 1 (sourceRegret ν' ρ ν π T)) / Real.log T) atTop := by
  sorry

end Incognita.Statements.P021
