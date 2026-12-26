/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:net`: the nets of a sub-optimal arm

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:net`] Under Assumption `ass:schedule`, for `ℓ` large, let `c` be a
sub-optimal arm, and let `w_ℓ` be the larger of its nets of degrees `β` and `1/2` at `2 t_{ℓ+1}`.
For every outcome with `w_ℓ > 1`:
(i) `w_ℓ ≤ Δ_c^{-2β} exp(min(Z_ℓ, R_ℓ)) t_ℓ^{-γ}`;
(ii) if `β ≥ (1 + ω) x² / (x - ½)`, then
`log(Δ_c w_ℓ) ≤ min(Z_ℓ, R_ℓ) + (x - ½ + (ω' - ω)/4) log t_ℓ + o(log t_ℓ)`.

The conventions common to the lemmas of the upper bound are in the docstring of
`Incognita.Statements.P015.targets_served`.
* The paper's `w_ℓ` is the real number `v`, given by its equation. The two nets are those of the
  target: degree `b` and level `(1 + w/4) x_ℓ`, degree `1/2` and level `1/2 - w/8`. -/
theorem Incognita.Statements.P015.suboptimal_net {α : Type*} [Fintype α] [DecidableEq α]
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
        ∀ v : ℝ, v =
          max (NAP.net g ℓ (IT.hist (g.t ℓ) ω') c (2 * g.t (ℓ + 1)) b ((1 + w / 4) * g.ratio ℓ))
            (NAP.net g ℓ (IT.hist (g.t ℓ) ω') c (2 * g.t (ℓ + 1)) (1 / 2) (1 / 2 - w / 8)) →
        1 < v →
          v ≤ ((⨆ i, μ i) - μ c) ^ (-2 * b) *
            Real.exp (min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) (NAP.ceiling g w ℓ)) *
              (g.t ℓ : ℝ) ^ (-NAP.driftRate x b w) ∧
          ((1 + w) * x ^ 2 / (x - 1 / 2) ≤ b →
            Real.log (((⨆ i, μ i) - μ c) * v) ≤
              min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) (NAP.ceiling g w ℓ) +
                (x - 1 / 2 + (w' - w) / 4) * Real.log (g.t ℓ) + δ ℓ * Real.log (g.t ℓ)) := by
  sorry
