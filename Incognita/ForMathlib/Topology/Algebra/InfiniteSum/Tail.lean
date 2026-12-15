/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The remainder of a real series bounded by a dominating series

* `abs_sub_sum_range_le_of_hasSum`: if `∑ f = x` and `|f j| ≤ g j` for `j ≥ J`, then
  `|x - ∑_{j < J} f j| ≤ G` for every `G` that bounds the partial sums of `∑_{j ≥ J} g j`.
  Mathlib has the shift `hasSum_nat_add_iff'` and the comparison `hasSum_le`; this is their
  combination with `Real.tsum_le_of_sum_range_le`, without assuming that `g` is summable.
-/

@[expose] public section

open Finset

/-- The remainder after `J` terms of a real series `∑ f = x` is at most `G` when the terms
`j ≥ J` are dominated by `g j` and the partial sums of `∑_{j ≥ J} g j` are at most `G`. -/
lemma abs_sub_sum_range_le_of_hasSum {f g : ℕ → ℝ} {x G : ℝ} (hf : HasSum f x) (J : ℕ)
    (hfg : ∀ j, J ≤ j → |f j| ≤ g j) (hG : ∀ n, ∑ j ∈ range n, g (j + J) ≤ G) :
    |x - ∑ j ∈ range J, f j| ≤ G := by
  have h1 : HasSum (fun n ↦ f (n + J)) (x - ∑ j ∈ range J, f j) := (hasSum_nat_add_iff' J).2 hf
  have hfg' : ∀ n, |f (n + J)| ≤ g (n + J) := fun n ↦ hfg _ (Nat.le_add_left J n)
  have hg0 : ∀ n, 0 ≤ g (n + J) := fun n ↦ (abs_nonneg _).trans (hfg' n)
  have hgs : Summable fun n ↦ g (n + J) := summable_of_sum_range_le hg0 hG
  have hgle : ∑' n, g (n + J) ≤ G := Real.tsum_le_of_sum_range_le hg0 hG
  rw [abs_le]
  constructor
  · have := hasSum_le (fun n ↦ neg_le_of_abs_le (hfg' n)) hgs.hasSum.neg h1
    linarith
  · have := hasSum_le (fun n ↦ le_of_abs_le (hfg' n)) h1 hgs.hasSum
    linarith
