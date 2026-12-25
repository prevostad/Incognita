/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.TwoAheadBound

/-! # P014, `lem:decomp`: decomposition of the count

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:decomp`] In the setting of Assumption `ass:level`, let `a` be a
sub-optimal arm, `i₁ = i₀ + 3`, `j ≥ i₁` and `t` a round of batch `j + 1`. Then
`N_a(t) ≤ t_{i₁} + ∑_{i=i₁}^j B_{i+1} 1(b_i = a)
+ max_{i₁ ≤ i ≤ j, b_i ≠ a} n_{i,a}(min(t, t_{i+1}))`, where the maximum of the empty set is `0`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
The setting is that of `Incognita.Statements.P014.explicit_bound`.
* The claim holds almost surely, for all `j` and `t` at once, as in
  `Incognita.Statements.P014.every_target_reached`, where the statistics at `t_i` are described. The
  target `n_{i,a}(u)` is `TwoAhead.target e g lev U i`, at the paper's round `u`.
* `t` is the paper's round, numbered from `1`: batch `j + 1` is `t_j < t ≤ t_{j+1}`.
* All the terms are natural numbers. `B_{i+1} = t_{i+1} - t_i`, with `t_i ≤ t_{i+1}`, and the
  maximum is `Finset.sup` in `ℕ`, which is `0` on the empty set. -/
theorem Incognita.Statements.P014.count_decomposition {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : TwoAhead.IsInput g lev U)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a)
    {X : ℝ} (hX : 1 ≤ X) {i₀ : ℕ} (hi₀ : 1 ≤ i₀)
    (hfit : TwoAhead.LevelFits g lev U (minGap ν) X i₀) :
    ∀ᵐ ω ∂(trajMeasure (twoAhead e g lev U) (Environment.bandit ν)),
      ∀ j, i₀ + 3 ≤ j → ∀ t, g.t j < t → t ≤ g.t (j + 1) →
        pullCount IT.action a t ω ≤ g.t (i₀ + 3) +
          ∑ i ∈ Finset.Icc (i₀ + 3) j,
            (if TwoAhead.leader e g U i (IT.hist (g.t i) ω) = a then g.t (i + 1) - g.t i else 0) +
          ((Finset.Icc (i₀ + 3) j).filter
            fun i ↦ TwoAhead.leader e g U i (IT.hist (g.t i) ω) ≠ a).sup
              fun i ↦ TwoAhead.target e g lev U i (IT.hist (g.t i) ω) (min t (g.t (i + 1))) a := by
  sorry
