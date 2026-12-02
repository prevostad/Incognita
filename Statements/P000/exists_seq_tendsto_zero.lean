/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # P000, `lem:diag`: a sequence `ε_L → 0`

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:diag`] Let `ε̄ > 0`, `f : (0, ε̄] → [0, ∞)` and `(t_L)` the grid. There is
`(ε_L)_{L≥1}` in `(0, ε̄]` with `ε_L → 0` and `f(ε_L) / log t_L → 0`.

Differences of form with the paper:
* The grid is `g : Incognita.BatchedBandits.Grid K` [INC-P006], for any number of arms `K`;
  `log t_L` is `Real.log (g.t L)`.
* `f` is a function `ℝ → ℝ` whose values on `(0, ε̄]` are nonnegative (`hf`); its values outside
  `(0, ε̄]` play no role.
* The sequence is `e : ℕ → ℝ`; "`(ε_L)_{L≥1}` in `(0, ε̄]`" is `e L ∈ Set.Ioc 0 ε̄` for `L ≥ 1`
  (the value at `L = 0` does not matter for the limits), and the limits are
  `Filter.Tendsto … Filter.atTop (nhds 0)`. -/
theorem Incognita.Statements.P000.exists_seq_tendsto_zero {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) {εb : ℝ} (hεb : 0 < εb) (f : ℝ → ℝ)
    (hf : ∀ ε ∈ Set.Ioc 0 εb, 0 ≤ f ε) :
    ∃ e : ℕ → ℝ, (∀ L : ℕ, 1 ≤ L → e L ∈ Set.Ioc 0 εb) ∧
      Filter.Tendsto e Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun L ↦ f (e L) / Real.log (g.t L)) Filter.atTop (nhds 0) := by
  sorry
