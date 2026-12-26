/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Incognita.BatchedBandits.Instances

/-! # P015, `cor:hy`: the remainder of HY is not polynomial in the inverse gap

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Corollary `cor:hy`] Let the rewards be Bernoulli and `J = [1/4, 3/4]`. Let
`x ∈ (1, ∞)`, a grid with `x_ℓ → x`, and `q` and `φ` as in Corollary `cor:incompatible`. On this
grid HY, with its default parameters, satisfies
`sup_{μ, c, ℓ} Δ_c^{2q} E_μ[N_c(t_ℓ)] / φ(t_ℓ) = ∞`, where the supremum is over `μ ∈ J^α`, the
sub-optimal arms `c` of `μ` and `ℓ ≥ 1`.

The conventions common to the frozen statements of P015 are in the docstring of
`Incognita.Statements.P015.path_cost_lower`.
* The instance with means `p : α → [0, 1]` is LMLExplore's `bernoulliBandit p`, with `p c ∈ J`.
* HY with its default parameters is `hy 1 2 g` (`w₀ = 1`, `β = 2`, the default margins and exponents
  of the grid), as in `Incognita.Statements.P000.hy_tendsto_count`. `[Nonempty α]`, implied by `hK`,
  is needed to define its leader.
* `φ` is as in `Incognita.Statements.P015.incompatible`; it is positive at the ends `t_ℓ ≥ 2`.
* The supremum is `∞`: every real `B` is exceeded at some `(p, c, ℓ)`. -/
theorem Incognita.Statements.P015.hy_remainder {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) [Nonempty α]
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {q : ℝ} (hq : 0 < q) {φ : ℝ → ℝ} (hφ1 : ∀ t, 2 ≤ t → 1 ≤ φ t)
    (hφ : ∀ p : ℝ, 0 < p → Tendsto (fun t ↦ φ t / t ^ p) atTop (nhds 0))
    (hφb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc 2 T, φ t ≤ B) :
    ∀ B : ℝ, ∃ (p : α → unitInterval) (c : α) (ℓ : ℕ),
      (∀ b, (p b : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) ∧ (p c : ℝ) < ⨆ b, (p b : ℝ) ∧ 1 ≤ ℓ ∧
      B < ((⨆ b, (p b : ℝ)) - p c) ^ (2 * q) *
        (∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (hy 1 2 g : Algorithm Unit α ℝ)
            (Environment.bandit (LMLExplore.Bandits.bernoulliBandit p)))) / φ (g.t ℓ) := by
  sorry
