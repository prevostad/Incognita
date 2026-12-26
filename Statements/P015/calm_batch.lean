/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:path`: one batch on a calm path

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:path`] Under Assumption `ass:gap`, let `F` be the function of Definition
`def:recursion` for the pair used at `t_ℓ`. There are `η₀ > 0` and `C ≥ 1`, which depend only on
`g₀`, the grid, `K` and the two pairs, such that for every `η ∈ (0, η₀]` there is `ℓ₁`, which
depends on the same quantities and on `η`, with the following property. For every `ℓ ≥ ℓ₁` that is
`η`-calm, that is, `Z_ℓ ≤ η log t_ℓ`, with `ϱ = C √η`,
(i) the leader `b_ℓ` is optimal, and `z_ℓ ≤ 1/x²`;
(ii) `min((1 - ϱ) x z_ℓ, F(z_ℓ) - ϱ) ≤ z_{ℓ+1} ≤ F(z_ℓ) + ϱ`;
(iii) `N_c(t_{ℓ+1}) ≤ max(N_c(t_ℓ), 16 x³ Δ_c^{-2} log t_{ℓ+1}) + 1`.

The conventions common to the lemmas of the upper bound are in the docstring of
`Incognita.Statements.P015.targets_served`.
* Assumption `ass:gap` is Assumption `ass:schedule` with a number `g₀ ∈ (0, 1]` (the paper's `g`)
  that bounds from below all the positive gaps of the instance, and a sub-optimal arm `c`.
* `z_k = log t_k / (½ Δ_c² N_c(t_k))` (Definition `def:calm`) is given by its equation. `F` is
  `NAP.recMap x (ENNReal.ofReal b) w`. -/
theorem Incognita.Statements.P015.calm_batch {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (b w b' w' : ℝ) {g₀ : ℝ} (hg₀ : g₀ ∈ Set.Ioc 0 1) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ η ∈ Set.Ioc 0 η₀, ∃ ℓ₁ : ℕ, ∀ ℓ, ℓ₁ ≤ ℓ →
      ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ),
      NAP.IsSchedule x β ω → β ℓ = b → ω ℓ = w → β (ℓ - 1) = b' → ω (ℓ - 1) = w' →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, μ i < ⨆ j, μ j → g₀ ≤ (⨆ j, μ j) - μ i) →
      ∀ c, μ c < ⨆ i, μ i →
      ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ ≤ η * Real.log (g.t ℓ) →
        ∀ z : ℕ → ℝ, (∀ k, z k = Real.log (g.t k) /
            (((⨆ i, μ i) - μ c) ^ 2 / 2 * pullCount IT.action c (g.t k) ω')) →
          (μ (NAP.leader e g ℓ (IT.hist (g.t ℓ) ω')) = ⨆ i, μ i ∧ z ℓ ≤ 1 / x ^ 2) ∧
          (min ((1 - C * √η) * x * z ℓ)
              (NAP.recMap x (ENNReal.ofReal b) w (z ℓ) - C * √η) ≤ z (ℓ + 1) ∧
            z (ℓ + 1) ≤ NAP.recMap x (ENNReal.ofReal b) w (z ℓ) + C * √η) ∧
          (pullCount IT.action c (g.t (ℓ + 1)) ω' : ℝ) ≤
            max (pullCount IT.action c (g.t ℓ) ω' : ℝ)
              (16 * x ^ 3 / ((⨆ i, μ i) - μ c) ^ 2 * Real.log (g.t (ℓ + 1))) + 1 := by
  sorry
