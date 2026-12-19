/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # P009, `lem:glr-index`(iii): the half-line form of the failure event

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:glr-index`(iii)] Let `𝒜 = [a₁, a₂]` be compact, `ℓ > 0`, `n ≥ 1`,
`w ∈ (a₁, a₂]` and `s_n(t) = (ψ(w) - ψ(t) - ℓ/n) / (w - t)` for `t ∈ [a₁, w)`. The maximum of
`s_n` on `[a₁, w)` is attained, and at a maximiser `λ*`, with `z = s_n(λ*)`:
`{n R(S_n / n; w) > ℓ} = {S_n < n z}`, `ψ(λ*) = ψ(w) - (w - λ*) z - ℓ/n` and `z < ψ'(w)`; if
`I(a₁, w) ≤ ℓ/n` then `λ* = a₁` (restricted zone), otherwise `λ* > a₁`, `z = ψ'(λ*)` and
`I(λ*, w) = ℓ/n` (Gaussian zone).

Differences of form with the paper (conventions of `blueprint.md`, decision 1):
* `𝔪` is σ-finite, non-zero and not supported on a single point; `ψ = cgf id 𝔪`, `ψ'` is
  `deriv (cgf id 𝔪)`; "`𝒜` is compact" is `a₁ < a₂` and `[a₁, a₂] ⊆ Θ`; `I(t, w)` is Mathlib's
  `klDiv` of the two laws, in `ℝ` by `ENNReal.toReal`; `R(x; w)` is the indexed supremum of
  `(t - w) x - ψ(t) + ψ(w)` over `t ∈ [a₁, w]`.
* The paper's "the maximum is attained at a point `λ*_n`" is the existence of a maximiser, and the
  conclusions are stated for every maximiser: its proof shows that the maximiser is unique (`ψ` is
  strictly convex, `𝔪` not being a single point), so this is the paper's statement.
* The event is stated for every real value `S` of the sum `S_n`, hence on every sample. -/
theorem Incognita.Statements.P009.glr_index_halfLine (𝔪 : MeasureTheory.Measure ℝ)
    [MeasureTheory.SigmaFinite 𝔪] [NeZero 𝔪] (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c)
    {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (ProbabilityTheory.integrableExpSet id 𝔪))
    {ℓ : ℝ} (hℓ : 0 < ℓ) {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : w ∈ Set.Ioc a₁ a₂) :
    let ψ := ProbabilityTheory.cgf id 𝔪
    let s : ℝ → ℝ := fun t ↦ (ψ w - ψ t - ℓ / n) / (w - t)
    let I : ℝ → ℝ := fun t ↦
      (InformationTheory.klDiv (𝔪.expFamily id t) (𝔪.expFamily id w)).toReal
    (∃ lam ∈ Set.Ico a₁ w, ∀ t ∈ Set.Ico a₁ w, s t ≤ s lam) ∧
      ∀ lam ∈ Set.Ico a₁ w, (∀ t ∈ Set.Ico a₁ w, s t ≤ s lam) →
        (∀ S : ℝ, ℓ < n * (⨆ t : Set.Icc a₁ w, ((t - w) * (S / n) - ψ t + ψ w)) ↔
          S < n * s lam) ∧
        ψ lam = ψ w - (w - lam) * s lam - ℓ / n ∧ s lam < deriv ψ w ∧
        (I a₁ ≤ ℓ / n → lam = a₁) ∧
        (ℓ / n < I a₁ → a₁ < lam ∧ s lam = deriv ψ lam ∧ I lam = ℓ / n) := by
  sorry
