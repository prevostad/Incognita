/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:constants`: the constants at a rank

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:constants`] Under Assumption `ass:schedule`, let `(b, w)` be the pair
used at a rank, `κ = 1 + w/4` and `γ = w x² / (8 b)`. Then `κ x - γ - x ≥ w x / 8`,
`κ (1 - 1/b) x² > γ`, `b κ x ≥ (1 + w) κ x²` and `(1 + w) x² > κ x² + b γ = (1 + 3w/8) x²`.
Moreover `R_ℓ = κ x² log t_ℓ + o(log t_ℓ)`, `log t_{ℓ+1} = x log t_ℓ + o(log t_ℓ)` and, for `ℓ`
large, `R_ℓ - γ log t_ℓ ≥ log t_{ℓ+1}`.

* The pair is given by two real numbers. The conditions `hw` and `hb` are those that Assumption
  `ass:schedule` gives at every rank (`NAP.IsSchedule.mul_le`), and every such pair is that of a
  constant schedule. The pair of the previous rank does not appear in the lemma.
* `γ` is `NAP.driftRate x b w` and `R_ℓ` is `NAP.ceiling g w ℓ`. The number of arms is `K`.
* "`u_ℓ = v_ℓ + o(log t_ℓ)`" is `|u_ℓ - v_ℓ| ≤ δ_ℓ log t_ℓ` for every `ℓ ≥ 1`, with one sequence
  `δ_ℓ → 0`; `δ` and the rank `ℓ₀` depend only on the grid and the pair. -/
theorem Incognita.Statements.P015.rank_constants {K : ℕ} (hK : 2 ≤ K) {x : ℝ}
    (hx : 1 < x) (g : Grid K) (hg : Tendsto g.ratio atTop (nhds x)) {b w : ℝ}
    (hw : w ∈ Set.Ioc 0 1) (hb : (1 + w) * x ≤ b) :
    w * x / 8 ≤ (1 + w / 4) * x - NAP.driftRate x b w - x ∧
    NAP.driftRate x b w < (1 + w / 4) * (1 - 1 / b) * x ^ 2 ∧
    (1 + w) * (1 + w / 4) * x ^ 2 ≤ b * (1 + w / 4) * x ∧
    (1 + w / 4) * x ^ 2 + b * NAP.driftRate x b w < (1 + w) * x ^ 2 ∧
    (1 + w / 4) * x ^ 2 + b * NAP.driftRate x b w = (1 + 3 * w / 8) * x ^ 2 ∧
    (∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ ∀ ℓ, 1 ≤ ℓ →
      |NAP.ceiling g w ℓ - (1 + w / 4) * x ^ 2 * Real.log (g.t ℓ)| ≤ δ ℓ * Real.log (g.t ℓ) ∧
      |Real.log (g.t (ℓ + 1)) - x * Real.log (g.t ℓ)| ≤ δ ℓ * Real.log (g.t ℓ)) ∧
    ∃ ℓ₀ : ℕ, ∀ ℓ, ℓ₀ ≤ ℓ → Real.log (g.t (ℓ + 1)) ≤
      NAP.ceiling g w ℓ - NAP.driftRate x b w * Real.log (g.t ℓ) := by
  sorry
