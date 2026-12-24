/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ExpFamilyClasses
public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `thm:hk-upper`(i), last claim: the family of `KL-UCB_𝒜` is in `𝒰_{-3/2}`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:hk-upper`(i), the class] Let `K ≥ 2`, `𝒜 = [a₁, a₂]` be a compact
parameter set and `κ ∈ ℝ`. The family `(π_T)_{T ≥ 3}` of `KL-UCB_𝒜` at the level
`log T - (3/2) log log T - κ` is in the class `𝒰_{-3/2}` of `𝒜`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1, 2, 5, 8, 15):
* "`𝒜` is a compact parameter set" is `a₁ < a₂` and `[a₁, a₂] ⊆ Θ`; the family is that of a
  σ-finite non-zero `𝔪` not supported on a single point.
* The family of `KL-UCB_𝒜`, with any tie rule, is any `π : ℕ → Algorithm Unit α ℝ` with
  `IsIndexPolicy (π T) (klIndex 𝔪 a₁ a₂ ℓ_T)` for every `T ≥ 3`, `ℓ_T = constantLevel (3/2) κ T`
  (the paper's `(π_T)_{T ≥ 3}`; the class uses only `T ≥ 3`, decision 15).
* `𝒰_{-3/2}` is `uniformClass 𝔪 (Set.Icc a₁ a₂) (-3/2)` (decision 5). The arms are a type `α`
  (`[Finite α] [Nontrivial α]`, decidable and measurable singletons). -/
theorem Incognita.Statements.P009.hk_klucb_uniformClass (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {α : Type*} [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : ℝ) (π : ℕ → Learning.Algorithm Unit α ℝ)
    (hπ : ∀ T : ℕ, 3 ≤ T → Incognita.StochasticBandits.IsIndexPolicy (π T)
      (Incognita.StochasticBandits.klIndex 𝔪 a₁ a₂
        (fun _ _ ↦ Incognita.StochasticBandits.constantLevel (3 / 2) κ T))) :
    π ∈ Incognita.StochasticBandits.uniformClass 𝔪 (Set.Icc a₁ a₂) (-3 / 2) := by
  sorry
