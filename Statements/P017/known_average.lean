/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame

/-! # P017, `prop:known-average`: no price when the average of the two means is known -/

@[expose] public section

/-- [INC-P017, Proposition `prop:known-average`] Let `K = 2`. There is a policy `Q^m ∈ 𝒲_∞`, the
myopic policy, that pulls the arm 1 when `X_1 > X_2` and the arm 2 when `X_1 < X_2`. For every `t >
0`, every `d ∈ ℝ` and every `Q ∈ 𝒲_∞`, `r_t(Q^m, (d, -d)) ≤ max {r_t(Q, (d, -d)), r_t(Q, (-d, d))}`.
Consequently, when the suprema over `h ∈ ℝ²` in the definitions of `V_2` and `W_2` are restricted to
the instances `(d, -d)`, `d ∈ ℝ`, the two values are finite and equal, and `Q^m` attains both.

Differences of form with the paper:

* The arms 1 and 2 are the elements `0` and `1` of `Fin 2`, and `(d, -d)` is `![d, -d]`.
* `𝒲_∞` is `LimitGame.IsHalfLinePolicy (Fin 2)` (Definition `def:limit`) and `r_t(Q, h)` is
  `LimitGame.riskAt Q h t` (Definition `def:risk`), in `[0, ∞]`.
* "Pulls the arm 1 when `X_1 > X_2`" is said on the clocks: almost surely, if `X_1 > X_2` on an open
  interval `(s, t)`, the clock of the arm 2 does not move between `s` and `t` (so all the time goes
  to the arm 1, since the clocks add up to the time). By continuity `{X_1 > X_2}` is a union of such
  intervals. The same holds with the arms exchanged.
* The restricted values are `LimitGame.valueOn (Fin 2) H` and `LimitGame.anytimeValueOn (Fin 2) H`
  for `H = {![d, -d] | d ∈ ℝ}`. For the known horizon, the policy on `[0, 1]` that attains the value
  is the restriction of `Q^m` to `[0, 1]`, which is `rescaleHalfLine (Fin 2) 1 Q^m` (Definition
  `def:rescaled` at `t = 1`); that it is a limit policy is part of the statement. -/
theorem Incognita.Statements.P017.known_average :
    ∃ Qm : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine (Fin 2)),
      Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy (Fin 2) Qm ∧
      (∀ᵐ ω ∂Qm, ∀ s t : NNReal, s ≤ t →
        ((∀ r ∈ Set.Ioo s t, ω.1 r 1 < ω.1 r 0) → ω.2 s 1 = ω.2 t 1) ∧
        ((∀ r ∈ Set.Ioo s t, ω.1 r 0 < ω.1 r 1) → ω.2 s 0 = ω.2 t 0)) ∧
      (∀ t : NNReal, 0 < t → ∀ (d : ℝ)
        (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine (Fin 2))),
        Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy (Fin 2) Q →
        Incognita.StochasticBandits.LimitGame.riskAt Qm ![d, -d] t ≤
          max (Incognita.StochasticBandits.LimitGame.riskAt Q ![d, -d] t)
            (Incognita.StochasticBandits.LimitGame.riskAt Q ![-d, d] t)) ∧
      Incognita.StochasticBandits.LimitGame.valueOn (Fin 2)
          (Set.range fun d : ℝ ↦ ![d, -d]) < ⊤ ∧
      Incognita.StochasticBandits.LimitGame.anytimeValueOn (Fin 2)
          (Set.range fun d : ℝ ↦ ![d, -d]) =
        Incognita.StochasticBandits.LimitGame.valueOn (Fin 2)
          (Set.range fun d : ℝ ↦ ![d, -d]) ∧
      ⨆ (t : NNReal) (_ : 0 < t), ⨆ h ∈ Set.range fun d : ℝ ↦ ![d, -d],
          Incognita.StochasticBandits.LimitGame.riskAt Qm h t / ENNReal.ofReal (Real.sqrt t) =
        Incognita.StochasticBandits.LimitGame.anytimeValueOn (Fin 2)
          (Set.range fun d : ℝ ↦ ![d, -d]) ∧
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy (Fin 2)
        (Incognita.StochasticBandits.LimitGame.rescaleHalfLine (Fin 2) 1 Qm) ∧
      ⨆ h ∈ Set.range fun d : ℝ ↦ ![d, -d],
          Incognita.StochasticBandits.LimitGame.risk (Fin 2)
            (Incognita.StochasticBandits.LimitGame.rescaleHalfLine (Fin 2) 1 Qm) h =
        Incognita.StochasticBandits.LimitGame.valueOn (Fin 2)
          (Set.range fun d : ℝ ↦ ![d, -d]) := by
  sorry
