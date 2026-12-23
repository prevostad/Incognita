/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP

/-! # P012, `cor:linear`(ii): `BSP(ε)` on `Θ_lin`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:linear`(ii)] For every `ε ∈ (0, 1)`, the learner `BSP(ε)` of `𝓜_0`
(which does not know `x`) is, on every grid with ratio limit `x ∈ (1, ∞)`, consistent at the
batch ends on `Θ_lin`, with `limsup_ℓ R_θ(t_ℓ) / log t_ℓ ≤ (1 + ε) x² C(θ)` at every regular
`θ ∈ Θ_lin`; hence `κ(θ) = x² C(θ)` there.

Differences of form with the paper: those listed in the docstrings of
`Incognita.Statements.P012.bsp_infoModel_zero` (the learner) and
`Incognita.Statements.P012.linear_constants` (the class). `κ(θ)` is `batchEndConstant`; its value
does not depend on `ε` nor on the order `e`, which exist. -/
theorem Incognita.Statements.P012.linear_bsp {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {d : ℕ} {φ : α → EuclideanSpace ℝ (Fin d)} (hφ : Function.Injective φ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hDn : D.Nonempty) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hD : ∀ b, ∀ β ∈ D, inner ℝ (φ b) β ∈ Set.Ioo (0 : ℝ) 1)
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ = Incognita.BatchedBandits.linearClass φ D)
    (e : Fin (Fintype.card α) ≃ α) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          Incognita.BatchedBandits.bsp Θ e ε g) ∧
      ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (x : ℝ), 1 < x →
        Filter.Tendsto g.ratio Filter.atTop (nhds x) →
        Incognita.BatchedBandits.IsConsistentAtBatchEnds
            (Incognita.BatchedBandits.bsp Θ e ε g) g Θ ∧
          ∀ (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ],
            θ ∈ Θ → Incognita.BatchedBandits.IsRegularIn Θ θ →
            Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal ((∑ b, Bandits.gap θ b *
                ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                  ∂(Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
                    (Learning.Environment.bandit θ))) /
                Real.log (g.t ℓ))) Filter.atTop ≤
              ENNReal.ofReal ((1 + ε) * x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ ∧
            Incognita.BatchedBandits.batchEndConstant Θ g θ =
              ENNReal.ofReal (x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ θ := by
  sorry
