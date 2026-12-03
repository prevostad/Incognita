/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame

/-! # P001, `prop:four`(c): an invariant minimax limit policy

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Proposition `prop:four`(c), the invariant minimax policy] For every `K ≥ 2` there is
a minimax limit policy `Q` that is symmetric in the arms and invariant by translation:
`sup_h r(Q, h) = V_K`, `𝒫_e Q = Q` for every permutation `e` of the arms, and `𝒯_c Q = Q` for
every `c ∈ ℝ`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, any enumeration) and
  `[DecidableEq α]`; `ℝ^K` is `α → ℝ`.
* A limit policy is `LimitGame.IsLimitPolicy α Q` (Definition `def:limit`); `r(Q, h)` is
  `LimitGame.risk α Q h` and `V_K` is `LimitGame.value α` (Definition `def:risk`), in `[0, ∞]`.
  "Minimax" is `⨆ h, r(Q, h) = V_K` (`Q` attains the infimum).
* "Symmetric in the arms" and "invariant by translation" are the invariances `𝒫_e Q = Q` and
  `𝒯_c Q = Q` of the proof of (c) (its Step 2), with the actions of Lemma `lem:g-act`:
  `LimitGame.relabel α e Q`, the image of `Q` by `R_e(x, a) = ((x_{e(k)})_k, (a_{e(k)})_k)`, and
  `LimitGame.translate α c Q`, the image by `Φ_c(x, a) = (x + c a, a)` of `ℓ_{-c𝟙} · Q`. They
  are equalities of measures on the canonical space. -/
theorem Incognita.Statements.P001.four_invariant
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
      (⨆ h, Incognita.StochasticBandits.LimitGame.risk α Q h) =
        Incognita.StochasticBandits.LimitGame.value α ∧
      (∀ e : Equiv.Perm α, Incognita.StochasticBandits.LimitGame.relabel α e Q = Q) ∧
      ∀ c : ℝ, Incognita.StochasticBandits.LimitGame.translate α c Q = Q := by
  sorry
