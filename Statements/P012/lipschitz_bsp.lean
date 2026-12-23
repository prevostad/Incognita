/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP

/-! # P012, `cor:lipschitz`(iii): `BSP(ε)` on `Θ_Lip`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:lipschitz`(iii)] For every `ε ∈ (0, 1)`, the learner `BSP(ε)` of `𝓜_0`
(which does not know `x`) is, on every grid with ratio limit `x ∈ (1, ∞)`, consistent at the
batch ends on `Θ_Lip`, with `limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≤ (1 + ε) x² C(θ)` at every
`θ ∈ Θ_Lip`; hence `κ(θ) = x² C(θ)` there.

Differences of form with the paper: those listed in the docstrings of
`Incognita.Statements.P012.bsp_infoModel_zero` (the learner) and
`Incognita.Statements.P012.lipschitz_constants` (the class). `κ(θ)` is `batchEndConstant`; its
value does not depend on `ε` nor on the order `e`, which exist. -/
theorem Incognita.Statements.P012.lipschitz_bsp {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : α → α → ℝ} (hd0 : ∀ b c, d b c = 0 ↔ b = c) (hds : ∀ b c, d b c = d c b)
    (hdt : ∀ b c c', d b c' ≤ d b c + d c c') {L : ℝ} (hL : 0 < L)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)}
    (hΘ : Θ = Incognita.BatchedBandits.lipschitzClass d L)
    (e : Fin (Fintype.card α) ≃ α) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          Incognita.BatchedBandits.bsp Θ e ε g) ∧
      ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (x : ℝ), 1 < x →
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds
            (Incognita.BatchedBandits.bsp Θ e ε g) g Θ ∧
          ∀ (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ],
            θ ∈ Θ →
            Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
                ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                  ∂(Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
                    (Learning.Environment.bandit θ))) /
                Real.log (g.t ℓ))) Filter.atTop ≤
              ENNReal.ofReal ((1 + ε) * x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ ∧
            Incognita.BatchedBandits.batchEndConstant Θ g θ =
              ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ := by
  sorry
