/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Topology.GDelta.Basic

/-! # P009, `thm:sc`(i): in the class `𝒮_C`, a pointwise coefficient `c < -5/2` holds on a null set

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:sc`(i)] Let `𝒜' ⊆ Θ` be an open interval, `K ≥ 2`, `C > 0`, `(π_T)` a
horizon-dependent learner in the class `𝒮_C(𝒜')` of Garivier, Ménard and Stoltz, `c < -5/2` and `a`
an arm. The set of the instances `θ ∈ (𝒜')^K` with `θ_a < θ⋆` at which `(π_T)` satisfies the
pointwise bound (`eq:pointwise`) with the coefficient `c` for the arm `a` is Lebesgue-null and
meagre in `(𝒜')^K`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–6):
* `𝔪` is σ-finite, non-zero and not supported on a single point (`∀ c, ¬ id =ᵐ[𝔪] fun _ ↦ c`); the
  law of parameter `θ` is `𝔪.expFamily id θ`, `Θ = interior (integrableExpSet id 𝔪)`. "`𝒜'` is an
  open interval" is `IsOpen 𝒜'` and `𝒜'.OrdConnected` (the open intervals of `ℝ`, bounded or not:
  the paper's proof uses no bound on `𝒜'`).
* The `K ≥ 2` arms are a type `α` (`[Fintype α] [Nontrivial α]`, decidable and measurable
  singletons); `π : ℕ → Algorithm Unit α ℝ`, `π T` used at the horizon `T`.
* `(π_T) ∈ 𝒮_C(𝒜')` is P007's `IsUniformlySuperFastConvergentFamily π (expFamilyClass 𝔪 𝒜') C`;
  the pointwise bound is `SatisfiesPointwiseBound 𝔪 c π θ a`; "`θ_a < θ⋆`" is `θ a < ⨆ k, θ k`.
* "Lebesgue-null" is `volume G = 0` for the Lebesgue measure `volume` of `α → ℝ`; "meagre in
  `(𝒜')^K`" is `IsMeagre G` in `α → ℝ`: `G` lies in the open set `(𝒜')^K`, and a subset of an open
  set is meagre in it if and only if it is meagre in the whole space. -/
theorem Incognita.Statements.P009.sc_lower_null (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {A' : Set ℝ} (hA'o : IsOpen A') (hA'c : A'.OrdConnected)
    (hA' : A' ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪)) :
    ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ C : ℝ, 0 < C → ∀ π : ℕ → Learning.Algorithm Unit α ℝ,
      Incognita.StochasticBandits.IsUniformlySuperFastConvergentFamily π
        (Incognita.StochasticBandits.expFamilyClass 𝔪 A') C →
      ∀ c : ℝ, c < -5 / 2 → ∀ a : α,
        MeasureTheory.volume {θ : α → ℝ | (∀ k, θ k ∈ A') ∧ θ a < (⨆ k, θ k) ∧
          Incognita.StochasticBandits.SatisfiesPointwiseBound 𝔪 c π θ a} = 0 ∧
        IsMeagre {θ : α → ℝ | (∀ k, θ k ∈ A') ∧ θ a < (⨆ k, θ k) ∧
          Incognita.StochasticBandits.SatisfiesPointwiseBound 𝔪 c π θ a} := by
  sorry
