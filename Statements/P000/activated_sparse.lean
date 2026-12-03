/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # P000, `lem:sparse`: activated batches are sparse on the logarithmic scale

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:sparse`] With the default activation exponents `ϑ` of HY, for every
integer `k ≥ 1`, the number of `ℓ ∈ Act` with `t_ℓ ≥ e^e` and `log t_ℓ ∈ [2^k, 2^(k+1))` is at most
`k + 1`. Hence, for every `f : [1, ∞) → [0, ∞)`,
`∑_{ℓ ∈ Act, t_ℓ ≥ e^e} f(log t_ℓ) ≤ ∑_{k ≥ 1} (k + 1) sup_{y ∈ [2^k, 2^(k+1))} f(y)`.

Here `Act = {ℓ ≥ 1 : t_(ℓ+1) > s_ℓ}` is the set of the batches `ℓ` whose next batch is activated
[INC-P000, Definition `def:hy-vocab`], with `s_ℓ = ⌊t_ℓ^(1+ϑ_ℓ)⌋` [INC-P000, Definition `def:hy`].

Differences of form with the paper:
* The grid is `g : Incognita.BatchedBandits.Grid K` [INC-P006] (batch ends `0 = t 0 < t 1 < ⋯`,
  `t 1 ≥ max(2, K)`), for any number of arms `K`; `log t_ℓ` is `g.logEnd ℓ`. The default `ϑ` is
  `g.hyTheta` (`ϑ_ℓ = 1 / log log t_ℓ` if `t_ℓ ≥ e^e`, `1` otherwise), and `s_ℓ` is
  `g.imedEnd g.hyTheta ℓ`, so `ℓ ∈ Act` is `1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1)`.
* The number of such `ℓ` is the `Set.encard` of their set (`⊤` for an infinite set, so the bound
  also says that the set is finite).
* The sum and the series are in `ℝ≥0∞` (`tsum` over the subtypes of the index sets, with
  `ENNReal.ofReal` of the values of `f`), so a divergent series or an infinite supremum is `⊤` and
  no junk value enters; the supremum is `⨆ y ∈ Set.Ico (2^k) (2^(k+1))` in `ℝ≥0∞`.
* `f` is a function `ℝ → ℝ` with `0 ≤ f y` for `y ≥ 1`; its values below `1` are never used
  (`log t_ℓ ≥ e` and `2^k ≥ 2`). -/
theorem Incognita.Statements.P000.activated_sparse {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) :
    (∀ k : ℕ, 1 ≤ k →
      {ℓ : ℕ | 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1) ∧
          Real.exp (Real.exp 1) ≤ (g.t ℓ : ℝ) ∧ (2 : ℝ) ^ k ≤ g.logEnd ℓ ∧
          g.logEnd ℓ < 2 ^ (k + 1)}.encard ≤ k + 1) ∧
      ∀ f : ℝ → ℝ, (∀ y : ℝ, 1 ≤ y → 0 ≤ f y) →
        ∑' ℓ : {ℓ : ℕ // 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1) ∧
            Real.exp (Real.exp 1) ≤ (g.t ℓ : ℝ)}, ENNReal.ofReal (f (g.logEnd ℓ)) ≤
          ∑' k : {k : ℕ // 1 ≤ k}, ((k : ENNReal) + 1) *
            ⨆ y ∈ Set.Ico ((2 : ℝ) ^ (k : ℕ)) (2 ^ ((k : ℕ) + 1)), ENNReal.ofReal (f y) := by
  sorry
