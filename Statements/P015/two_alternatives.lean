/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:alt`: two alternatives for a sub-optimal arm

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:alt`] Under Assumption `ass:schedule`, let `ℓ` be large and `c` a
sub-optimal arm. For every outcome with `Z_ℓ < R_ℓ`, at least one of the following holds.
(a) (noise or small gap) `Z_ℓ + β log Δ_c^{-2} ≥ x log t_ℓ - o(log t_ℓ)` and
`Z_ℓ + ½ log Δ_c^{-2} ≥ (½ - ω'/4) log t_ℓ - o(log t_ℓ)`.
(b) (evidence) `I_ℓ(c) + β Z_ℓ ≥ (1 + ω) x² log t_ℓ - o(log t_ℓ)` and
`2 I_ℓ(c) + Z_ℓ ≥ x log t_ℓ - o(log t_ℓ)`.

The conventions common to the lemmas of the upper bound are in the docstring of
`Incognita.Statements.P015.targets_served`. -/
theorem Incognita.Statements.P015.two_alternatives {α : Type*} [Fintype α] [DecidableEq α]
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
        NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ < NAP.ceiling g w ℓ →
          (x * Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤
              NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ +
                b * Real.log (1 / ((⨆ i, μ i) - μ c) ^ 2) ∧
            (1 / 2 - w' / 4) * Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤
              NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ +
                1 / 2 * Real.log (1 / ((⨆ i, μ i) - μ c) ^ 2)) ∨
          ((1 + w) * x ^ 2 * Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤
              NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c +
                b * NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ ∧
            x * Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤
              2 * NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c +
                NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) := by
  sorry
