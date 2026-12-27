/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame

/-! # P017, `prop:selfsimilar`: a self-similar optimal policy of the anytime game -/

@[expose] public section

/-- [INC-P017, Proposition `prop:selfsimilar`, (i), (ii) and (iii)] Let `K ≥ 2`. The minimum that
defines `W_K` is attained by a policy `Q ∈ 𝒲_∞` such that: (i) for every `t > 0`, the law of
`(t^{-1/2} X(ts), t⁻¹ τ(ts))_{s ≥ 0}` under `Q` is `Q`; (ii) `Q` does not change if a constant is
subtracted from all the rewards before they are given to the policy; (iii) `Q` does not change if
the arms are relabelled.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`) and `[DecidableEq α]`; `ℝ^K` is
  `α → ℝ`.
* `𝒲_∞` is `LimitGame.IsHalfLinePolicy α` (Definition `def:limit`). "Attained" says that the
  supremum of `r_t(Q, h) / √t` over `t > 0` and `h` is `LimitGame.anytimeValue α`, in `[0, ∞]`.
* (i) is `selfScale α t Q = Q` for every `t > 0`.
* (ii) and (iii) are in words in the paper. As in its proof, they are written on the policies
  `Q^{[t]} = rescaleHalfLine α t Q` on `[0, 1]`, `t > 0`, which determine `Q`: `𝒯_c Q^{[t]} =
  Q^{[t]}` for every `c ∈ ℝ` (`LimitGame.translate`, Definition `def:translation`; the constant `c`
  per round on `[0, t]` is `c √t` on `[0, 1]`, and `c` is arbitrary), and `relabel α e Q^{[t]} =
  Q^{[t]}` for every permutation `e` of the arms. The translation needs the likelihood at a finite
  time, so it is not defined directly on `[0, ∞)`. -/
theorem Incognita.Statements.P017.selfsimilar_policy
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α),
      Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q ∧
      ⨆ (t : NNReal) (_ : 0 < t), ⨆ h : α → ℝ,
          Incognita.StochasticBandits.LimitGame.riskAt Q h t / ENNReal.ofReal (Real.sqrt t) =
        Incognita.StochasticBandits.LimitGame.anytimeValue α ∧
      (∀ t : NNReal, 0 < t → Incognita.StochasticBandits.LimitGame.selfScale α t Q = Q) ∧
      (∀ t : NNReal, 0 < t → ∀ c : ℝ,
        Incognita.StochasticBandits.LimitGame.translate α c
            (Incognita.StochasticBandits.LimitGame.rescaleHalfLine α t Q) =
          Incognita.StochasticBandits.LimitGame.rescaleHalfLine α t Q) ∧
      ∀ t : NNReal, 0 < t → ∀ e : Equiv.Perm α,
        Incognita.StochasticBandits.LimitGame.relabel α e
            (Incognita.StochasticBandits.LimitGame.rescaleHalfLine α t Q) =
          Incognita.StochasticBandits.LimitGame.rescaleHalfLine α t Q := by
  sorry
