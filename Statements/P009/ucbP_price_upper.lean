/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # P009, `thm:price`(iii): `UCB-P` is in `𝒞_{T₀}(-3/2 - p, p, B_F)`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Theorem `thm:price`(iii)] For the Gaussian family, `p ≥ 0`, `κ ≥ 2` and
`c₀ ∈ (0, 1/500]`, there is a threshold `T₀ ≥ 3`, depending only on `(p, κ, c₀)`, such that for
every `K ≥ 2` the horizon-dependent learner `UCB-P` is in the class `𝒞_{T₀}(-3/2 - p, p, B_F)`, with
the constant of (`eq:price-BF`)
`B_F = e^κ (p / (2 e c₀))^{p/2} 2^{p/2} Γ(p + 2) 2^{p+2} / √(2π)`, where `(p / (2 e c₀))^{p/2} = 1`
if `p = 0`.

Differences of form with the paper (conventions of `blueprint.md`, decisions 1–4, 7 and 8):
* `T₀` comes before the type of arms `α` (`[Fintype α] [Nontrivial α]`, decidable and measurable
  singletons): it does not depend on `K`. The class is defined for `T₀ ≥ 3`, hence `3 ≤ T₀`.
* `UCB-P` with any tie rule is any family `π : ℕ → Algorithm Unit α ℝ` with
  `IsIndexPolicy (π T) (gaussianIndex fun _ n ↦ ucbpLevel p κ c₀ T n)` at every horizon `T ≥ 3`
  (Algorithm `alg:ucbp`: the level `min {log T, log T - (3/2 + p) log log T - κ + c₀ log T / n}` at
  the count `n`); the values of `π` below `T₀` are not used by the class.
* `𝒞_{T₀}(c, p, B)` is `polyConstClass T₀ c p B` (Definition `def:price`, fixed to the Gaussian
  family). In `B_F`, `x^{p/2}` and `2^{p+2}` are real powers (`Real.rpow`), `Γ` is `Real.Gamma`;
  the paper's convention `(p / (2 e c₀))^{p/2} = 1` at `p = 0` is Mathlib's `0 ^ 0 = 1`. -/
theorem Incognita.Statements.P009.ucbP_price_upper :
    ∀ p : ℝ, 0 ≤ p → ∀ κ : ℝ, 2 ≤ κ → ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 / 500 →
      ∃ T₀ : ℕ, 3 ≤ T₀ ∧
      ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
        [MeasurableSingletonClass α], ∀ π : ℕ → Learning.Algorithm Unit α ℝ,
        (∀ T : ℕ, 3 ≤ T → Incognita.StochasticBandits.IsIndexPolicy (π T)
          (Incognita.StochasticBandits.gaussianIndex
            fun _ n ↦ Incognita.StochasticBandits.ucbpLevel p κ c₀ T n)) →
        π ∈ Incognita.StochasticBandits.polyConstClass T₀ (-3 / 2 - p) p
          (Real.exp κ * (p / (2 * Real.exp 1 * c₀)) ^ (p / 2) * 2 ^ (p / 2) * Real.Gamma (p + 2) *
            2 ^ (p + 2) / √(2 * Real.pi)) := by
  sorry
