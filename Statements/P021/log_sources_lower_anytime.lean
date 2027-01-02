/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustExponent

/-! # P021, thm:logsize (iv): the least exponent when the horizon is not known

[INC-P021, Theorem (thm:logsize), item (iv)]. In the setting of item (i), consider a learner whose
choices do not depend on `T`, except through the source data. If it satisfies eq:has for every
`c̄ ∈ (0, ∞)^M` and all size rules with deterministic sizes `N'_{1,i}(T) ∼ c̄_i log T` for arm `1`,
then `liminf_T log (1 ∨ R_T) / log T ≥ Γ^log` under `(ν, ν')`.

Form: that of `Incognita.Statements.P021.log_sources_lower`. The learner is one `π` for all the
horizons. In the hypothesis, `ρ'` is any sequence of size rules whose sizes for the arm `k` are
numbers `n T i`, and `N' ∼ c̄ log T` is `n T i / log T → c̄_i`, as `c̄_i > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.TransferBandits

open scoped Topology

namespace Incognita.Statements.P021

/-- [INC-P021, Theorem `thm:logsize`(iv)] **The least exponent when the horizon is not known**: a
learner that does not know `T`, and is as good as Robust-Transfer when the arm `k` is suboptimal for
all sources of logarithmic size, has a regret exponent at least `Γ^log` when `k` is the best arm. -/
theorem log_sources_lower_anytime {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M)
    {β : α → (Fin M → ℝ) → ℝ} (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ}
    {ν' : Kernel (α × Fin M) ℝ} (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {k : α}
    (hk : ∀ j, j ≠ k → (ν j)[id] < (ν k)[id]) {m : ℝ}
    (hm : IsGreatest ((fun j ↦ (ν j)[id]) '' {k}ᶜ) m) (hlow : 0 < ν k (Set.Ico 0 m)) {j : α}
    (hjk : j ≠ k) (hj : (ν j)[id] = m) (hβj : β j (meanDrift ν ν' j) < 1) {c : Fin M → ℝ}
    (hc : ∀ i, 0 < c i) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : IsSourceStrategy ρ) (hsize : ∀ T ω i, ρ T ω (k, i) = ⌊c i * Real.log T⌋₊)
    {π : PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ : ∀ cb : Fin M → ℝ, (∀ i, 0 < cb i) →
      ∀ ρ' : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ, IsSourceStrategy ρ' →
      ∀ n : ℕ → Fin M → ℕ, (∀ T ω i, ρ' T ω (k, i) = n T i) →
        (∀ i, Tendsto (fun T : ℕ ↦ (n T i : ℝ) / Real.log T) atTop (𝓝 (cb i))) →
        HasLogSourceBound β ν' ρ' ν (fun _ ↦ π) k m cb) :
    logExponent (β k) m c (lowStartRatio (ν k) m).toReal (fun i ↦ ν' (k, i)) ≤
      liminf (fun T : ℕ ↦ Real.log (max 1 (sourceRegret ν' ρ ν (fun _ ↦ π) T)) / Real.log T)
        atTop := by
  sorry

end Incognita.Statements.P021
