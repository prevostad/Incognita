/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.Profile

/-! # P011, `thm:main`: (ii), the trivial level is not attained on every grid

One frozen statement of the paper P011 (`papers/P011-doubly-anytime-all-rounds`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P011, Theorem `thm:main`(ii)] Let `x ∈ (1, ∞)`, let `π = (π^g)_g` be a learner of `𝓜_0`,
let `ν ∈ 𝒫` and let `a` be a sub-optimal arm of `ν`, and assume (H1) and (H2) on every grid of
`𝒢_x`. Then, for every prefix `p`, there is an eventually exact grid `g ∈ 𝒢_x` that extends `p`
such that `liminf_(t → ∞) E_ν[N_a(t)] / log t > x / 𝒦_inf(ν_a, m⋆)`.

Differences of form with the paper: the conventions of `Incognita.Statements.P011.main_lower`
(arms, grids and `𝒢_x`, learners for imposed grids and `𝓜_0`, consistency, instances, `𝒦_inf`,
rounds, the encodings of `liminf`, `limsup` and (H2)), and:
* A prefix `p = (t_1, …, t_m)`, `m ≥ 1`, `max(2, K) ≤ t_1 < ⋯ < t_m` (Definition `def:exact`) is
  `p : GridPrefix (Fintype.card α)`: `p.len = m` and `p.t j = t_j` for `1 ≤ j ≤ m` (the other
  values of `p.t` are not part of the prefix and are never read). "`g` extends `p`" is
  `g.Extends p`: `g.t j = p.t j` for `1 ≤ j ≤ p.len`.
* "Eventually exact (for `x`)" is `g.IsEventuallyExact x`: `g.t (ℓ + 1) = ⌈(g.t ℓ) ^ x⌉₊` (real
  power, ceiling in `ℕ`) for every `ℓ` from some rank on.
* `liminf u > L` is `∃ c > L, ∀ᶠ t in atTop, c < u t`. -/
theorem Incognita.Statements.P011.main_exists_grid {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {x : ℝ} (hx : 1 < x)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π)
    (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) {a : α} (ha : 0 < Bandits.gap ν a)
    (hcons : ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds (π g) g
          (Incognita.BatchedBandits.unitBandits α))
    (hlog : ∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        ∃ C : ℝ, ∀ᶠ ℓ in Filter.atTop,
          (∫ ω, (Learning.pullCount Learning.IT.action a (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) /
            Real.log (g.t ℓ) ≤ C) :
    ∀ p : Incognita.BatchedBandits.GridPrefix (Fintype.card α),
      ∃ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ g.IsEventuallyExact x ∧ g.Extends p ∧
        ∃ c > x / (LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a)
            (⨆ b, ∫ y, id y ∂(ν b))).toReal,
          ∀ᶠ t : ℕ in Filter.atTop,
            c < (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
              ∂(Learning.trajMeasure (π g) (Learning.Environment.bandit ν))) / Real.log t := by
  sorry
