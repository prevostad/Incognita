/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.FEML

/-! # P012, `lem:wrong`: wrong decisions are rare

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:wrong`] Let `Θ ⊆ 𝒫` be finite and satisfy Assumption `ass:class`, `w` a
covering allocation and `ε > 0`. Let a grid have `sup_j x_j < ∞` and let `θ ∈ Θ`. Under
`FEML(w, ε)`, there are `ℓ_0 ≥ 2` and `c_1 < ∞` such that, for every `ℓ ≥ ℓ_0`,
`P_θ(a⋆(θ̂_ℓ) ≠ a⋆(θ)) ≤ c_1 t_ℓ^{-(1 + ε) x_ℓ}`.

Differences of form with the paper: those common to the frozen statements of P012 about `FEML`,
listed in the docstring of `Incognita.Statements.P012.feml_infoModel_zero`. The
probability is the real number `Measure.real`, the power is a real power. -/
theorem Incognita.Statements.P012.feml_wrong_decision {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} [Nonempty Θ]
    (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ) {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card α) ≃ α) {w : α → NNReal}
    (hw : Incognita.BatchedBandits.IsCovering Θ w) {ε : ℝ} (hε : 0 < ε)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (hbdd : BddAbove (Set.range g.ratio))
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ) :
    ∃ ℓ₀ : ℕ, 2 ≤ ℓ₀ ∧ ∃ c₁ : ℝ, ∀ ℓ, ℓ₀ ≤ ℓ →
      (Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
          (Learning.Environment.bandit θ)).real
        {ω | Bandits.bestArm (Incognita.BatchedBandits.FEML.mle eΘ
            (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback (g.t ℓ) ω)
            (g.t ℓ) : ProbabilityTheory.Kernel α ℝ) ≠ Bandits.bestArm θ} ≤
        c₁ * (g.t ℓ : ℝ) ^ (-((1 + ε) * g.ratio ℓ)) := by
  sorry
