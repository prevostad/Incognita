/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Topology.GDelta.Basic

/-! # P009, `thm:sc`(ii): for an anytime learner of `𝒮_C`, a coefficient `c < -3/2` is rare

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:sc`(ii)] Let `𝒜' ⊆ Θ` be an open interval, `K ≥ 2`, `C > 0`, an anytime
learner in the class `𝒮_C(𝒜')` of Garivier, Ménard and Stoltz, `c < -3/2` and `a` an arm. The set
of the instances `θ ∈ (𝒜')^K` with `θ_a < θ⋆` at which the learner satisfies the anytime pointwise
bound (`eq:pointwise`, at every round `t ≥ T'`) with the coefficient `c` for the arm `a` is
Lebesgue-null and meagre in `(𝒜')^K`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–6):
* `𝔪` is σ-finite, non-zero and not supported on a single point (`∀ c, ¬ id =ᵐ[𝔪] fun _ ↦ c`); the
  law of parameter `θ` is `𝔪.expFamily id θ`, `Θ = interior (integrableExpSet id 𝔪)`. "`𝒜'` is an
  open interval" is `IsOpen 𝒜'` and `𝒜'.OrdConnected` (the open intervals of `ℝ`, bounded or not).
* The `K ≥ 2` arms are a type `α` (`[Fintype α] [Nontrivial α]`, decidable and measurable
  singletons); the anytime learner is one `Algorithm Unit α ℝ`.
* The anytime learner in `𝒮_C(𝒜')` is P007's `IsUniformlySuperFastConvergent alg
  (expFamilyClass 𝔪 𝒜') C`; the anytime pointwise bound is
  `SatisfiesPointwiseBoundAnytime 𝔪 c alg θ a`; "`θ_a < θ⋆`" is `θ a < ⨆ k, θ k`.
* "Lebesgue-null" is `volume G = 0` for the Lebesgue measure `volume` of `α → ℝ`; "meagre in
  `(𝒜')^K`" is `IsMeagre G` in `α → ℝ`: `G` lies in the open set `(𝒜')^K`, and a subset of an open
  set is meagre in it if and only if it is meagre in the whole space. -/
theorem Incognita.Statements.P009.sc_lower_null_anytime (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A' : Set ℝ} (hA'o : IsOpen A') (hA'c : A'.OrdConnected)
    (hA' : A' ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪)) :
    ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ C : ℝ, 0 < C → ∀ alg : Learning.Algorithm Unit α ℝ,
      Incognita.StochasticBandits.IsUniformlySuperFastConvergent alg
        (Incognita.StochasticBandits.expFamilyClass 𝔪 A') C →
      ∀ c : ℝ, c < -3 / 2 → ∀ a : α,
        MeasureTheory.volume {θ : α → ℝ | (∀ k, θ k ∈ A') ∧ θ a < (⨆ k, θ k) ∧
          Incognita.StochasticBandits.SatisfiesPointwiseBoundAnytime 𝔪 c alg θ a} = 0 ∧
        IsMeagre {θ : α → ℝ | (∀ k, θ k ∈ A') ∧ θ a < (⨆ k, θ k) ∧
          Incognita.StochasticBandits.SatisfiesPointwiseBoundAnytime 𝔪 c alg θ a} := by
  sorry
