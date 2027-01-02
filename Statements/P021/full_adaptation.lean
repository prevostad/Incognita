/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustProfile
public import LMLExplore.Bandits.Instances

/-! # P021, cor:perfect: full adaptation is hopeless

[INC-P021, Corollary (cor:perfect)]. Let `K = 2`, `M = 1` and `h ∈ (0, 1)`. Consider the two
instances with the same source laws `ν' = (Ber(1/2), Ber((1-h)/2))`, `ν = ν'` and
`ν̃ = (Ber(1/2), Ber((1+h)/2))`. In the first one no arm has drifted. In the second one arm 1 has
not drifted and arm 2 has drifted by `h`. If a learner satisfies `N_2(T)/log T → 0` in probability
under `(ν, ν')`, then its regret under `(ν̃, ν')` satisfies `lim_T log R_T / log T = 1`.

Form: that of `Incognita.Statements.P021.saving_paid`. The arms are a type with two elements, the
paper's arms `1` and `2` being `a₁` and `a₂`. The Bernoulli laws are LMLExplore's `bernoulliBandit`,
with the means `p` (first instance) and `q` (second one), and `ν'` is `ν` read on the pairs
(arm, source). The two sentences on the drifts are the first three claims. The learner may depend on
the horizon and the source strategy is any sequence of measurable size maps. As the law of the game
changes with `T`, the convergence in probability is that of the probabilities of
`{ε ≤ N_2(T)/log T}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Bandits Incognita.TransferBandits

open scoped Topology unitInterval

namespace Incognita.Statements.P021

/-- [INC-P021, Corollary `cor:perfect`] **Full adaptation is hopeless**: a learner that pulls the
second arm `o(log T)` times when the data are faithful has a regret `T^{1-o(1)}` when this arm has
drifted by `h`. -/
theorem full_adaptation {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : Fintype.card α = 2) {a₁ a₂ : α} (ha : a₁ ≠ a₂) {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1)
    {p q : α → I} (hp₁ : (p a₁ : ℝ) = 1 / 2) (hp₂ : (p a₂ : ℝ) = (1 - h) / 2)
    (hq₁ : (q a₁ : ℝ) = 1 / 2) (hq₂ : (q a₂ : ℝ) = (1 + h) / 2) {ν' : Kernel (α × Fin 1) ℝ}
    (hν' : ν' = (bernoulliBandit p).comap Prod.fst measurable_fst) :
    (∀ k, meanDrift (bernoulliBandit p) ν' k = 0) ∧ meanDrift (bernoulliBandit q) ν' a₁ = 0 ∧
      meanDrift (bernoulliBandit q) ν' a₂ = (fun _ ↦ h) ∧
      ∀ ρ : ℕ → SourceSpace (α × Fin 1) → α × Fin 1 → ℕ, (∀ T, Measurable (ρ T)) →
        ∀ π : ℕ → PriorDataAlgorithm (Source (α × Fin 1)) α,
          (∀ ε : ℝ, 0 < ε → Tendsto (fun T : ℕ ↦ sourceGame ν' ρ (bernoulliBandit p) π T
            {x | ε ≤ onlineCount a₂ x.2 / Real.log T}) atTop (𝓝 0)) →
          Tendsto (fun T : ℕ ↦
            Real.log (sourceRegret ν' ρ (bernoulliBandit q) π T) / Real.log T) atTop (𝓝 1) := by
  sorry

end Incognita.Statements.P021
