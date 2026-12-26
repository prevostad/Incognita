/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:leader`: a sub-optimal leader

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:leader`] Under Assumption `ass:schedule`, for `ℓ` large, every
sub-optimal arm `c` and every outcome with `b_ℓ = c`,
`t_{ℓ+1} ≤ Δ_c^{-2β} exp(min(Z_ℓ, R_ℓ)) t_ℓ^{-γ}` and
`log Δ_c ≤ min(Z_ℓ, R_ℓ) - (½ - ω'/8) log t_ℓ + o(log t_ℓ)`.

The conventions common to the lemmas of the upper bound are in the docstring of
`Incognita.Statements.P015.targets_served`. -/
theorem Incognita.Statements.P015.suboptimal_leader {α : Type*} [Fintype α] [DecidableEq α]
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
        NAP.leader e g ℓ (IT.hist (g.t ℓ) ω') = c →
          (g.t (ℓ + 1) : ℝ) ≤ ((⨆ i, μ i) - μ c) ^ (-2 * b) *
            Real.exp (min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) (NAP.ceiling g w ℓ)) *
              (g.t ℓ : ℝ) ^ (-NAP.driftRate x b w) ∧
          Real.log ((⨆ i, μ i) - μ c) ≤
            min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) (NAP.ceiling g w ℓ) -
              (1 / 2 - w' / 8) * Real.log (g.t ℓ) + δ ℓ * Real.log (g.t ℓ) := by
  sorry
