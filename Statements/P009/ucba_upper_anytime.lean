/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Probability.CDF

/-! # P009, `prop:ucba`(ii): `UCB-A` with the level (`eq:level`), `β < 1/2`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Proposition `prop:ucba`(ii)] Consider the level `ℓ` of (`eq:level`) with
`β ∈ [0, 1/2)`, `κ ∈ ℝ` and `ℓ_min > 0`. Then the level is non-decreasing,
`Γ̄ = sup_{T ≥ 3} Γ(T) < ∞` (`Γ` of (`eq:3-Gamma`) for this level), and `UCB-A` with this level
satisfies, for every `θ ∈ ℝ^K`, every sub-optimal arm `a` and every round `t ≥ 3`,
`𝒦_inf (E N_a(t) - 1) ≤ log t - β log log t + max {ℓ_min, -κ} + 1/2 + Γ̄`. Hence `UCB-A` is in
`𝒰_{-β}^any`.

Differences of form with the paper (those of `Incognita.Statements.P009.ucba_upper`):
* The level is `anytimeLevel β κ ℓ_min` (its value at `t < 3` is the value at `3`, as in
  (`eq:level`)); "non-decreasing" is `Monotone`.
* `Γ(T)` is written out as in `ucba_upper`; "`Γ̄ < ∞`" is `BddAbove (Γ '' Ici 3)`, and `Γ̄` is
  `sSup (Γ '' Ici 3)`.
* The statement on the learner is for every type of arms `α` (`K ≥ 2`) and every learner `alg`
  with `IsIndexPolicy alg (gaussianIndex fun t _ ↦ anytimeLevel β κ ℓ_min t)`; `𝒰_{-β}^any` is
  `uniformClassAnytime (gaussianReal 0 1) univ (-β)` (the Gaussian family, `𝒜 = ℝ`). -/
theorem Incognita.Statements.P009.ucba_upper_anytime {β κ ℓmin : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1 / 2)
    (hℓmin : 0 < ℓmin) :
    let ℓ : ℕ → ℝ := Incognita.StochasticBandits.anytimeLevel β κ ℓmin
    let b : ℕ → ℝ := fun t ↦ √(2 * ℓ t)
    let h : ℝ → ℝ := fun x ↦ 1 + √(2 / Real.pi) / x + 1 / (2 * x ^ 2)
    let Ψ₂neg : ℝ → ℝ := fun x ↦ ∫ z, max (z - x) 0 ^ 2 ∂ProbabilityTheory.gaussianReal 0 1
    let pstar : ℝ → ℕ → ℝ := fun x m ↦
      ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(x / √(1 + (η : ℝ))))
    let Γ : ℕ → ℝ := fun T ↦
      ∑ s ∈ Finset.Ico 1 T,
          (if b s < b T then
            min (h (b T) * Ψ₂neg (b s) / (2 * (1 - b s / b T) ^ 2))
              (8 * Ψ₂neg (b s) + (2 * b T ^ 2 + 1.34) * pstar (b s) s / s)
          else 8 * Ψ₂neg (b s) + (2 * b T ^ 2 + 1.34) * pstar (b s) s / s) +
        2 * T * Ψ₂neg (b T) + 2 * (b T ^ 2 + 1) * pstar (b T) (T - 1)
    Monotone ℓ ∧ BddAbove (Γ '' Set.Ici 3) ∧
      ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
        [MeasurableSingletonClass α], ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.gaussianIndex fun t _ ↦ ℓ t) →
        (∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k → ∀ t : ℕ, 3 ≤ t →
          (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
              a).toReal *
              (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                  (Incognita.StochasticBandits.expFamilyBandit
                    (ProbabilityTheory.gaussianReal 0 1) θ))) - 1) ≤
            Real.log t - β * Real.log (Real.log t) + max ℓmin (-κ) + 1 / 2 +
              sSup (Γ '' Set.Ici 3)) ∧
        alg ∈ Incognita.StochasticBandits.uniformClassAnytime (ProbabilityTheory.gaussianReal 0 1)
          Set.univ (-β) := by
  sorry
