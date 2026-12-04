/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame

/-! # P001, `lem:g-act`(ii): the relabellings of the arms in the limit game

One frozen statement of the paper P001 (`papers/P001-minimax-constant`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P001, Lemma `lem:g-act`(ii)] For a limit policy `Q` and permutations `σ, ρ` of the arms:
`𝒫_σ Q` is a limit policy, `r(𝒫_σ Q, h) = r(Q, h ∘ σ⁻¹)` for every `h`, `𝒫_ρ 𝒫_σ Q = 𝒫_{σ∘ρ} Q`,
and `𝒫_σ 𝒯_c Q = 𝒯_c 𝒫_σ Q` for every `c ∈ ℝ`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the convention of the
  appendix) and `[DecidableEq α]`; `ℝ^K` is `α → ℝ`; a permutation of the arms is an
  `Equiv.Perm α`, `σ ∘ ρ` is `σ * ρ` (`(σ * ρ) k = σ (ρ k)`), and `h ∘ σ⁻¹` is `h ∘ σ.symm`, the
  paper's `(h ∘ σ⁻¹)_k = h_{σ⁻¹(k)}`.
* A limit policy is `LimitGame.IsLimitPolicy α Q` (Definition `def:limit`); `r(Q, h)` is
  `LimitGame.risk α Q h` (Definition `def:risk`), in `[0, ∞]`. `𝒫_σ Q` is
  `LimitGame.relabel α σ Q`, the image of `Q` by `R_σ(x, a) = ((x_{σ(k)})_k, (a_{σ(k)})_k)`, and
  `𝒯_c Q` is `LimitGame.translate α c Q`, the image by `Φ_c(x, a) = (x + c a, a)` of
  `ℓ_{-c𝟙} · Q`, as in the lemma's setting. The identities are equalities of measures on the
  canonical space. -/
theorem Incognita.Statements.P001.act_relabel
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α))
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q) (σ ρ : Equiv.Perm α) :
    Incognita.StochasticBandits.LimitGame.IsLimitPolicy α
      (Incognita.StochasticBandits.LimitGame.relabel α σ Q) ∧
    (∀ h : α → ℝ, Incognita.StochasticBandits.LimitGame.risk α
        (Incognita.StochasticBandits.LimitGame.relabel α σ Q) h =
      Incognita.StochasticBandits.LimitGame.risk α Q (h ∘ σ.symm)) ∧
    Incognita.StochasticBandits.LimitGame.relabel α ρ
        (Incognita.StochasticBandits.LimitGame.relabel α σ Q) =
      Incognita.StochasticBandits.LimitGame.relabel α (σ * ρ) Q ∧
    ∀ c : ℝ, Incognita.StochasticBandits.LimitGame.relabel α σ
        (Incognita.StochasticBandits.LimitGame.translate α c Q) =
      Incognita.StochasticBandits.LimitGame.translate α c
        (Incognita.StochasticBandits.LimitGame.relabel α σ Q) := by
  sorry
