/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP
public import Mathlib.Analysis.Convex.Hull

/-! # P012, after `cor:linear`: a linear instance at which the allocation is not continuous

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`), for the entry
SC1 of its `statement-corrections.md`; its docstring gives the statement in words and every
difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:linear`, the example in the text after it, the allocation] Take
`d = K = 2`, the canonical features, the open triangle
`D = int conv {(0.5, 0.5), (0.3, 0.48), (0.8, 0.1)}` and `θ = (Ber(0.5), Ber(0.4))`. This is a class
`Θ_lin` of Definition `def:linear` with distinct features, and `θ ∈ Θ_lin`. Then `Λ(θ) = ∅`, so
`C(θ) = 0`, and `θ` is not regular. Yet instances of `Θ_lin` with optimal arm `2` approach
`(0.5, 0.5)` from below. So the constraints of the allocation of `BSP` at the leader `1` never
become void: `Λ_ρ(ϑ, 1) ≠ ∅` for every `ρ > 0` and every `ϑ` with `|ϑ_1 - 0.5| ≤ ρ/2`. And the
allocation is not continuous at the means of `θ`: for every exponent `σ > 0`,
`η_σ(μ(θ), 1, 0) = 0`, while `η_{σ,2}(ϑ_n, 1, ρ_n) → 1 / kl(0.4, 0.5) > 0` for all `ϑ_n → μ(θ)` and
`ρ_n → 0` with `ρ_n > 0` and `|ϑ_{n,1} - 0.5| ≤ ρ_n/2`.

Differences of form with the paper:
* The paper says `η̂_{ℓ,2} → 1 / kl(0.4, 0.5)` for the allocation `η̂_ℓ = η_σ(m̂(t_ℓ), ĉ_ℓ, ρ_ℓ)` of
  a run of `BSP(ε)`, without the mode of convergence. The present statement is the deterministic
  convergence of the map `η_σ`, under the condition `|ϑ_a - m_a| ≤ ρ/2` of Lemma
  `lem:bsp-continuity`(iii), whose conclusion fails here ("regularity is needed for the continuity
  of the allocation"). The almost sure convergence along a run, and the upper bound of `BSP(ε)`,
  are in `Incognita.Statements.P012.linear_irregular_bsp`.
* As in the two-arm statements of P012, the arms are `Bool`: arm `1` of the paper is `true`, arm `2`
  is `false`. The instance `(Ber(1/2), Ber(q))` is `twoArmInstance q`, here with `q = 2/5` in the
  unit interval. The features `φ`, the triangle `D` and the class `Θ` are variables with their
  defining equations.
* The first five conclusions are the conditions of Definition `def:linear` and the distinct
  features, which the paper leaves to the reader. "Approach from below" is written with `δ`: for
  every `δ > 0` some instance of `Θ` with optimal arm `2` has both means in `(1/2 - δ, 1/2)`.
* `Λ_ρ`, `η_σ` and `C` are `BSP.localAlternatives`, `BSP.allocation` and `structuredConstant` (the
  last one in `ℝ≥0∞`); `kl` is LMLExplore's `klBer`, whose value here is finite. -/
theorem Incognita.Statements.P012.linear_irregular_allocation {q : unitInterval}
    (hq : (q : ℝ) = 2 / 5) {φ : Bool → EuclideanSpace ℝ (Fin 2)}
    (hφ : φ = fun b ↦ EuclideanSpace.single (if b then (0 : Fin 2) else 1) (1 : ℝ))
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : D = interior (convexHull ℝ {!₂[(1 / 2 : ℝ), 1 / 2], !₂[(3 / 10 : ℝ), 12 / 25],
      !₂[(4 / 5 : ℝ), 1 / 10]}))
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = Incognita.BatchedBandits.linearClass φ D) :
    (Function.Injective φ ∧ D.Nonempty ∧ IsOpen D ∧ Convex ℝ D ∧
      ∀ b, ∀ β ∈ D, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1) ∧
    (Incognita.BatchedBandits.twoArmInstance q ∈ Θ ∧
      Bandits.bestArm (Incognita.BatchedBandits.twoArmInstance q) = true ∧
      Incognita.BatchedBandits.confusing Θ (Incognita.BatchedBandits.twoArmInstance q) = ∅ ∧
      Incognita.BatchedBandits.structuredConstant Θ
        (Incognita.BatchedBandits.twoArmInstance q) = 0 ∧
      ¬ Incognita.BatchedBandits.IsRegularIn Θ (Incognita.BatchedBandits.twoArmInstance q)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ l ∈ Θ, Bandits.bestArm l = false ∧
      ∀ b, Incognita.BatchedBandits.meanVec l b ∈ Set.Ioo (1 / 2 - δ) (1 / 2)) ∧
    (∀ (v : Bool → ℝ) (ρ : ℝ), 0 < ρ → |v true - 1 / 2| ≤ 1 / 2 * ρ →
      (Incognita.BatchedBandits.BSP.localAlternatives Θ v true ρ).Nonempty) ∧
    0 < 1 / (LMLExplore.klBer (2 / 5) (1 / 2)).toReal ∧
    ∀ σ : ℝ, 0 < σ →
      Incognita.BatchedBandits.BSP.allocation Θ σ
        (Incognita.BatchedBandits.meanVec (Incognita.BatchedBandits.twoArmInstance q)) true 0 = 0 ∧
      ∀ (v : ℕ → Bool → ℝ) (ρ : ℕ → ℝ),
        Filter.Tendsto v Filter.atTop
          (nhds (Incognita.BatchedBandits.meanVec (Incognita.BatchedBandits.twoArmInstance q))) →
        Filter.Tendsto ρ Filter.atTop (nhds 0) → (∀ n, 0 < ρ n) →
        (∀ n, |v n true - 1 / 2| ≤ 1 / 2 * ρ n) →
        Filter.Tendsto
          (fun n ↦ Incognita.BatchedBandits.BSP.allocation Θ σ (v n) true (ρ n) false)
          Filter.atTop (nhds (1 / (LMLExplore.klBer (2 / 5) (1 / 2)).toReal)) := by
  sorry
