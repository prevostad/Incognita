/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid

/-! # P000, `lem:sums`(i), (ii), (vi): sums over the grid

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:sums`(i), (ii), (vi)] On every grid, with `B_ℓ = t_ℓ - t_(ℓ-1)` and
`σ_p(θ) = (2/θ) e^(θ/2) (2p/(eθ))^p`:
(i) for `θ > 0`, `∑_{ℓ≥2} B_ℓ t_ℓ^(-(1+θ)) ≤ t_1^(-θ)/θ ≤ 1/θ`;
(ii) for `p > 0` and `θ > 0`, `∑_{ℓ≥2} B_ℓ (1 + log t_ℓ)^p t_ℓ^(-(1+θ)) ≤ σ_p(θ)`;
(vi) for `θ > 0`, `∑_{ℓ≥2} B_ℓ (log t_ℓ)^4 t_ℓ^(-(1+θ)) ≤ (8/(eθ))^4 (1 + 2/θ)` and
`∑_{ℓ≥2} B_ℓ t_ℓ^(-(1+θ)) ≤ 1 + 2/θ`.

Differences of form with the paper:
* The grid is `g : Incognita.BatchedBandits.Grid K` [INC-P006] (batch ends `0 = t 0 < t 1 < ⋯`,
  `t 1 ≥ max(2, K)`), for any number of arms `K`; `B_ℓ` is `(g.t ℓ : ℝ) - g.t (ℓ - 1)`.
* Each series has nonnegative terms, so a bound on it is a bound on all its partial sums: the
  series `∑_{ℓ ≥ 2}` is written as the partial sums over `Finset.Ico 2 L`, for every `L`
  (this avoids the junk value `0` of `tsum` for a divergent series).
* Real powers are `Real.rpow`; `e` is `Real.exp 1`. -/
theorem Incognita.Statements.P000.sums_grid {K : ℕ} (g : Incognita.BatchedBandits.Grid K) :
    (∀ θ : ℝ, 0 < θ → ∀ L : ℕ,
        ∑ ℓ ∈ Finset.Ico 2 L, ((g.t ℓ : ℝ) - g.t (ℓ - 1)) * (g.t ℓ : ℝ) ^ (-(1 + θ)) ≤
          (g.t 1 : ℝ) ^ (-θ) / θ ∧ (g.t 1 : ℝ) ^ (-θ) / θ ≤ 1 / θ) ∧
      (∀ p θ : ℝ, 0 < p → 0 < θ → ∀ L : ℕ,
        ∑ ℓ ∈ Finset.Ico 2 L, ((g.t ℓ : ℝ) - g.t (ℓ - 1)) * (1 + Real.log (g.t ℓ)) ^ p *
            (g.t ℓ : ℝ) ^ (-(1 + θ)) ≤
          2 / θ * Real.exp (θ / 2) * (2 * p / (Real.exp 1 * θ)) ^ p) ∧
      ∀ θ : ℝ, 0 < θ → ∀ L : ℕ,
        ∑ ℓ ∈ Finset.Ico 2 L, ((g.t ℓ : ℝ) - g.t (ℓ - 1)) * Real.log (g.t ℓ) ^ 4 *
            (g.t ℓ : ℝ) ^ (-(1 + θ)) ≤ (8 / (Real.exp 1 * θ)) ^ 4 * (1 + 2 / θ) ∧
        ∑ ℓ ∈ Finset.Ico 2 L, ((g.t ℓ : ℝ) - g.t (ℓ - 1)) * (g.t ℓ : ℝ) ^ (-(1 + θ)) ≤
          1 + 2 / θ := by
  sorry
