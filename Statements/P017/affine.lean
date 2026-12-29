/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TieWindows

/-! # P017, `lem:affine`: the vectors at a state are affinely independent -/

@[expose] public section

/-- [INC-P017, Lemma `lem:affine`] For every state `s₀`, the vectors `v_1, …, v_K` of Definition
`def:vectors` are affinely independent.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the paper's convention).
* The paper states the lemma under Assumption `ass:good`, which Theorem `thm:strict` refutes, for
  the measure `ρ` of Lemma `lem:prior`. The lemma does not speak of the policy of `ass:good`, and
  its proof uses only three properties of `ρ`, which are the hypotheses here, as for Lemma
  `lem:informative`: `ρ` is a finite measure, `LimitGame.IsExchangeablePrior ρ` (exchangeable and
  carried by `S`), and `ρ({g : g_j ≠ g_l}) > 0` for all `j ≠ l` (`(eq:nondeg)`). This statement
  implies the printed one.
* A state is `s₀ ∈ LimitGame.stateSpace α` (Definition `def:state`), and `v_l` is
  `LimitGame.stateVector ρ s₀ l`, the class of `g ↦ g_l - ḡ` in the space `Lp ℝ 2` of the measure
  `Λ_g(s₀) ρ_{|a⁰|}(dg)`. -/
theorem Incognita.Statements.P017.affine
    {α : Type*} [Fintype α] [Nontrivial α]
    {ρ : MeasureTheory.Measure (α → ℝ)} [MeasureTheory.IsFiniteMeasure ρ]
    (hρ : Incognita.StochasticBandits.LimitGame.IsExchangeablePrior ρ)
    (hnd : ∀ j l : α, j ≠ l → 0 < ρ {g | g j ≠ g l})
    {s₀ : (α → ℝ) × (α → ℝ)}
    (hs₀ : s₀ ∈ Incognita.StochasticBandits.LimitGame.stateSpace α) :
    AffineIndependent ℝ (Incognita.StochasticBandits.LimitGame.stateVector ρ s₀) := by
  sorry
