/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:poor`: poorly sampled arms

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:poor`] Under Assumption `ass:schedule`, let `ℓ` be large, `c` a
sub-optimal arm and `i` an arm that is poorly sampled at `t_ℓ`, that is,
`N_i(t_ℓ) < (log t_ℓ)^{3/2} Δ_c^{-2}`.
(i) If `i = b_{ℓ-1}`, then `log Δ_c^{-2} ≥ log t_ℓ - o(log t_ℓ)`.
(ii) In all cases, `I_{ℓ-1}(i) + β log Δ_c^{-2} ≥ κ x log t_ℓ - o(log t_ℓ)` and
`I_{ℓ-1}(i) + ½ log Δ_c^{-2} ≥ (½ - ω'/8) log t_ℓ - o(log t_ℓ)`.

The conventions common to the lemmas of the upper bound are in the docstring of
`Incognita.Statements.P015.targets_served`.
* Definition `def:poor` is written out, and `κ = 1 + w/4`. -/
theorem Incognita.Statements.P015.poorly_sampled {α : Type*} [Fintype α] [DecidableEq α]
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
        ∀ i, (pullCount IT.action i (g.t ℓ) ω' : ℝ) <
            Real.log (g.t ℓ) ^ (3 / 2 : ℝ) / ((⨆ i, μ i) - μ c) ^ 2 →
          (i = NAP.leader e g (ℓ - 1) (IT.hist (g.t (ℓ - 1)) ω') →
            Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤ Real.log (1 / ((⨆ i, μ i) - μ c) ^ 2)) ∧
          (1 + w / 4) * x * Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤
            NAP.evidence g (ℓ - 1) (IT.hist (g.t (ℓ - 1)) ω') i +
              b * Real.log (1 / ((⨆ i, μ i) - μ c) ^ 2) ∧
          (1 / 2 - w' / 8) * Real.log (g.t ℓ) - δ ℓ * Real.log (g.t ℓ) ≤
            NAP.evidence g (ℓ - 1) (IT.hist (g.t (ℓ - 1)) ω') i +
              1 / 2 * Real.log (1 / ((⨆ i, μ i) - μ c) ^ 2) := by
  sorry
