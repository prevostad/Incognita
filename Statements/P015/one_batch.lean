/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:onestep`: the count of a sub-optimal arm over one batch

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:onestep`] Under Assumption `ass:schedule`, for `ℓ` large, every
sub-optimal arm `c` and every outcome, `N_c(t_{ℓ+1}) ≤ 3 (log(2 t_{ℓ+1}))² N_c(t_ℓ) + Δ_c^{-2β}
exp(min(Z_ℓ, R_ℓ)) t_ℓ^{-γ}`. If moreover `β ≥ (1 + ω) x² / (x - ½)`, then, with `δ_ℓ → 0`, `Δ_c
N_c(t_{ℓ+1}) ≤ 3 (log(2 t_{ℓ+1}))² Δ_c N_c(t_ℓ) + exp(min(Z_ℓ, R_ℓ)) t_ℓ^{x - ½ + ω'/8 + (ω' - ω)/4
+ δ_ℓ}`.

The conventions common to the lemmas of the upper bound are in the docstring of
`Incognita.Statements.P015.targets_served`. -/
theorem Incognita.Statements.P015.one_batch {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (b w b' w' : ℝ) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ ∃ ℓ₀ : ℕ, ∀ ℓ, ℓ₀ ≤ ℓ →
      ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ),
      NAP.IsSchedule x β ω → β ℓ = b → ω ℓ = w → β (ℓ - 1) = b' → ω (ℓ - 1) = w' →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ c, μ c < ⨆ i, μ i →
      ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        (pullCount IT.action c (g.t (ℓ + 1)) ω' : ℝ) ≤
          3 * Real.log (2 * g.t (ℓ + 1)) ^ 2 * pullCount IT.action c (g.t ℓ) ω' +
            ((⨆ i, μ i) - μ c) ^ (-2 * b) *
              Real.exp (min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) (NAP.ceiling g w ℓ)) *
                (g.t ℓ : ℝ) ^ (-NAP.driftRate x b w) ∧
        ((1 + w) * x ^ 2 / (x - 1 / 2) ≤ b →
          ((⨆ i, μ i) - μ c) * pullCount IT.action c (g.t (ℓ + 1)) ω' ≤
            3 * Real.log (2 * g.t (ℓ + 1)) ^ 2 *
                (((⨆ i, μ i) - μ c) * pullCount IT.action c (g.t ℓ) ω') +
              Real.exp (min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) (NAP.ceiling g w ℓ)) *
                (g.t ℓ : ℝ) ^ (x - 1 / 2 + w' / 8 + (w' - w) / 4 + δ ℓ)) := by
  sorry
