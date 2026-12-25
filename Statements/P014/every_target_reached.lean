/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.TwoAheadBound

/-! # P014, `lem:service`: every target is reached

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:service`] In the setting of Assumption `ass:level`, let `ℓ ≥ i₀`. At the
end `t_{ℓ+1}`: (i) the leader `b_ℓ` and every open arm have at least `U_{ℓ+1}` pulls, and `b_ℓ` is
in the set `C_{ℓ+1}` of the candidates; (ii) every arm `c` rejected at `t_ℓ` has at least
`min(U_{ℓ+1}, (1 + ω_ℓ) h_{ℓ+1} / K̂_ℓ(c))` pulls.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
The setting is that of `Incognita.Statements.P014.explicit_bound`.
* The claim holds almost surely, for all `ℓ ≥ i₀` and all the arms at once. The paper's rule fixes
  the run given the rewards; under `trajMeasure` the actions follow it almost surely.
* `N_c(t_{ℓ+1})` is `pullCount IT.action c (g.t (ℓ + 1)) ω`. The statistics at `t_ℓ` are those of
  `TwoAhead` on `IT.hist (g.t ℓ) ω`, the history of the rounds before `t_ℓ`: the leader `b_ℓ` is
  `TwoAhead.leader e g U ℓ`, `K̂_ℓ(c)` is `TwoAhead.kinfHat e g U ℓ` and `ω_ℓ` is
  `TwoAhead.margin g lev ℓ`.
* An arm is open if it is neither the leader nor rejected. So "the leader and every open arm" are
  the arms `c` that are not rejected; the leader is never rejected
  (`TwoAhead.not_isRejected_leader`).
* `C_{ℓ+1}` is `{c : N_c(t_{ℓ+1}) ≥ U_{ℓ+1}}`, or the set of all the arms if this set is empty; the
  claim is written with these two cases.
* `K̂_ℓ(c)` is in `ℝ≥0∞`. If it is `+∞`, the quotient is `0` in Lean, as in the paper. -/
theorem Incognita.Statements.P014.every_target_reached {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {lev : ℕ → ℝ} {U : ℕ → ℕ} (hin : TwoAhead.IsInput g lev U)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (hsub : ∃ a : α, 0 < gap ν a)
    {X : ℝ} (hX : 1 ≤ X) {i₀ : ℕ} (hi₀ : 1 ≤ i₀)
    (hfit : TwoAhead.LevelFits g lev U (minGap ν) X i₀) :
    ∀ᵐ ω ∂(trajMeasure (twoAhead e g lev U) (Environment.bandit ν)), ∀ ℓ, i₀ ≤ ℓ →
      (∀ c, ¬ TwoAhead.IsRejected e g lev U ℓ (IT.hist (g.t ℓ) ω) c →
        U (ℓ + 1) ≤ pullCount IT.action c (g.t (ℓ + 1)) ω) ∧
      (U (ℓ + 1) ≤
          pullCount IT.action (TwoAhead.leader e g U ℓ (IT.hist (g.t ℓ) ω)) (g.t (ℓ + 1)) ω ∨
        ∀ c, pullCount IT.action c (g.t (ℓ + 1)) ω < U (ℓ + 1)) ∧
      ∀ c, TwoAhead.IsRejected e g lev U ℓ (IT.hist (g.t ℓ) ω) c →
        min (U (ℓ + 1) : ℝ) ((1 + TwoAhead.margin g lev ℓ) * lev (g.t (ℓ + 1)) /
            (TwoAhead.kinfHat e g U ℓ (IT.hist (g.t ℓ) ω) c).toReal) ≤
          pullCount IT.action c (g.t (ℓ + 1)) ω := by
  sorry
