/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:noisy`: noisy paths

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:noisy`] Under Assumption `ass:gap`, assume that Lemma `lem:onestep` holds
at every rank from `ℓ₀` on. Let `η > 0`. For every `ℓ ≥ ℓ₀`,
`P_μ(Z_ℓ > η log t_ℓ) + E_μ[N_c(t_{ℓ+1}) 1(Z_ℓ > η log t_ℓ)] ≤ q_ℓ`, where the sequence `q` depends
only on the grid, `K`, `ℓ₀`, `g₀`, `η` and the pair `(β, ω)` used at `t_ℓ`. For a fixed pair,
`∑_ℓ q_ℓ < ∞`.

The conventions common to the lemmas of the upper bound are in the docstring of
`Incognita.Statements.P015.targets_served`.
* Assumption `ass:gap` is as in `Incognita.Statements.P015.calm_batch`.
* The pair `(b, w)` is fixed first, then `q`, then everything else; the bound is claimed at the
  ranks `ℓ ≥ ℓ₀` where the pair used is `(b, w)`.
* "Lemma `lem:onestep` holds" is its first claim, as in `Incognita.Statements.P015.unroll_batches`,
  for the instance and the arm of the conclusion. Its second claim is not needed. -/
theorem Incognita.Statements.P015.noisy_paths {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {ℓ₀ : ℕ} (hℓ₀ : 1 ≤ ℓ₀) {g₀ : ℝ} (hg₀ : g₀ ∈ Set.Ioc 0 1) {η : ℝ} (hη : 0 < η) (b w : ℝ) :
    ∃ q : ℕ → ℝ, Summable q ∧
      ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ), NAP.IsSchedule x β ω →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, μ i < ⨆ j, μ j → g₀ ≤ (⨆ j, μ j) - μ i) →
      ∀ c, μ c < ⨆ i, μ i →
      (∀ i, ℓ₀ ≤ i → ∀ᵐ ω' ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))),
        (pullCount IT.action c (g.t (i + 1)) ω' : ℝ) ≤
          3 * Real.log (2 * g.t (i + 1)) ^ 2 * pullCount IT.action c (g.t i) ω' +
            ((⨆ i, μ i) - μ c) ^ (-2 * β i) *
              Real.exp (min (NAP.information g i (IT.hist (g.t i) ω') μ) (NAP.ceiling g (ω i) i)) *
                (g.t i : ℝ) ^ (-NAP.driftRate x (β i) (ω i))) →
      ∀ ℓ, ℓ₀ ≤ ℓ → β ℓ = b → ω ℓ = w →
        (trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))).real
            {ω' | η * Real.log (g.t ℓ) < NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ} +
          ∫ ω', {ω' | η * Real.log (g.t ℓ) < NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ}.indicator
              (fun ω' ↦ (pullCount IT.action c (g.t (ℓ + 1)) ω' : ℝ)) ω'
            ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤ q ℓ := by
  sorry
