/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Prepare

/-! # P014, `lem:prep-service`: what every arm receives

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:prep-service`] Let `g` be any grid and `(ψ, γ)` any plan. The learner
`Prepare` is batched on `g`. For a learner that follows `Prepare` from rank `k₀` and for every
`ℓ ≥ k₀`, at the end `t_{ℓ+1}`: (i) the played arm `d_ℓ`, the reference `d°_ℓ` and every open arm
have at least `V_{ℓ+1}` pulls; (ii) every rejected arm `c` has at least
`min(V_{ℓ+1}, (1 + ψ_ℓ^(-1/3)) ψ_{ℓ+1} / q̂_ℓ(c))` pulls; (iii) if `t_ℓ` is hurried, every arm has
at least `V⁻_{ℓ+1}` pulls; (iv) every arm `c ≠ d_ℓ` has exactly `max(N_c(t_ℓ), ζ_ℓ(c))` pulls. In
particular some arm has `V_{ℓ+1}` pulls at `t_{ℓ+1}`, so `d°_{ℓ+1}` has at least `V_{ℓ+1}` pulls
there.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. Those on `Prepare`:
* The numbering `e` of the arms is the fixed order of Definition `def:prepare`; the claims hold for
  each of them. `[Nonempty α]` is implied by `hK`.
* `P` is the input of the rules (a)-(d): the ends of `g`, the plan, the hurried ends and `k₀`. The
  statistics at `t_ℓ` are read on `IT.hist (g.t ℓ) ω`, the history of the rounds before `t_ℓ`: the
  reference `d°_ℓ` is `P.reference e ℓ`, the played arm `d_ℓ` is `P.played e ℓ`, `q̂_ℓ(c)` is
  `P.kinfHat e ℓ` and the request `ζ_ℓ(c)` is `P.request e ℓ`. The nets `V_ℓ` and `V⁻_ℓ` are
  `P.net K ℓ` and `P.hurriedNet K ℓ`.
* A run `ω` follows the rules from rank `k₀` if `P.Follows e ω`; a learner follows `Prepare` from
  rank `k₀` if its runs do so almost surely.

Here:
* The claims (i)-(iv) are about one run, so they are stated for every run `ω` that follows the
  rules, hence for almost every run of a learner that follows `Prepare`, whatever the laws of the
  rewards.
* An arm is open if it is not rejected. The reference is never rejected
  (`Prepare.Input.not_isRejected_reference`), so it is among the arms of (i); the played arm can be
  rejected, and it is named apart.
* `q̂_ℓ(c)` is in `ℝ≥0∞`. If it is `+∞`, the quotient of (ii) is `0` in Lean, as in the paper.
* The paper's "some arm has `V_{ℓ+1}` pulls at `t_{ℓ+1}`" is contained in the last claim, which
  gives such an arm. -/
theorem Incognita.Statements.P014.prepare_requests_met {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α))
    {ψ γ : ℕ → ℝ} (hplan : IsPlan ψ γ) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {P : Prepare.Input} (hP : P = Prepare.gridInput g ψ γ k₀) :
    IsBatched (prepare e g ψ γ) g ∧
    ∀ ω : ℕ → Round Unit α ℝ, P.Follows e ω → ∀ ℓ, k₀ ≤ ℓ →
      (∀ c, c = P.played e ℓ (IT.hist (g.t ℓ) ω) ∨ ¬ P.IsRejected e ℓ (IT.hist (g.t ℓ) ω) c →
        P.net (Fintype.card α) (ℓ + 1) ≤ pullCount IT.action c (g.t (ℓ + 1)) ω) ∧
      (∀ c, P.IsRejected e ℓ (IT.hist (g.t ℓ) ω) c →
        min (P.net (Fintype.card α) (ℓ + 1) : ℝ) ((1 + ψ ℓ ^ (-(1 / 3 : ℝ))) * ψ (ℓ + 1) /
            (P.kinfHat e ℓ (IT.hist (g.t ℓ) ω) c).toReal) ≤
          pullCount IT.action c (g.t (ℓ + 1)) ω) ∧
      (g.IsHurried ψ ℓ → ∀ c,
        P.hurriedNet (Fintype.card α) (ℓ + 1) ≤ pullCount IT.action c (g.t (ℓ + 1)) ω) ∧
      (∀ c, c ≠ P.played e ℓ (IT.hist (g.t ℓ) ω) →
        pullCount IT.action c (g.t (ℓ + 1)) ω =
          max (pullCount IT.action c (g.t ℓ) ω) (P.request e ℓ (IT.hist (g.t ℓ) ω) c)) ∧
      P.net (Fintype.card α) (ℓ + 1) ≤
        pullCount IT.action (P.reference e (ℓ + 1) (IT.hist (g.t (ℓ + 1)) ω)) (g.t (ℓ + 1)) ω := by
  sorry
