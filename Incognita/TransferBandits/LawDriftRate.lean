/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDrift

/-! # The rate of the method of types in total variation

The rate `κ_q(θ) = inf {KL(r, q) : r ∈ 𝒫_S, TV(r, q) ≥ θ}` of [INC-P002, lem:types (c)] (paper
`P002-transfer-drift-between-laws`), with which the paper bounds the probability that the empirical
law of `n` draws from `q` is at total variation `θ` or more from `q`.

## Main definitions

* `tvRate q θ`: `κ_q(θ)`, an infimum in `ℝ≥0∞` (`inf ∅ = ∞`), the total variation being that of
  def:laws, `TV(r, q) = ∑_y (r(y) - q(y))_+`.
-/

@[expose] public section

open scoped ENNReal

namespace Incognita.TransferBandits

/-- The rate `κ_q(θ) = inf {KL(r, q) : r ∈ 𝒫_S, TV(r, q) ≥ θ}` of the method of types in total
variation [INC-P002, lem:types (c)], with `TV(r, q) = ∑_y (r(y) - q(y))_+` (def:laws); an infimum
in `ℝ≥0∞` (`inf ∅ = ∞`). -/
noncomputable def tvRate {S : Finset ℝ} (q : S → ℝ) (θ : ℝ) : ℝ≥0∞ :=
  ⨅ r ∈ {r ∈ probVecs S | θ ≤ ∑ y, max (r y - q y) 0}, vecKL r q

/-- **Known case**: `κ_q(θ) = ∞` for `θ > 1`, since `TV(r, q) ≤ 1` on `𝒫_S` (the infimum is over
the empty set, the paper's `inf ∅ = ∞`). -/
lemma tvRate_eq_top_of_one_lt {S : Finset ℝ} {q : S → ℝ} (hq : q ∈ probVecs S) {θ : ℝ}
    (hθ : 1 < θ) : tvRate q θ = ∞ := by
  refine iInf₂_eq_top.2 fun r hr ↦ absurd hr.2 (not_le.2 ?_)
  have h : ∑ y, max (r y - q y) 0 ≤ ∑ y, r y :=
    Finset.sum_le_sum fun y _ ↦ max_le (by linarith [hq.1 y]) (hr.1.1 y)
  linarith [hr.1.2]

end Incognita.TransferBandits
