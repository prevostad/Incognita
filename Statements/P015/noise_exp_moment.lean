/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:noise`: (iv), exponential moments of the noise

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:noise`(iv)] Under Assumption `ass:schedule`, for every `ℓ ≥ 1`, every
`θ ∈ (0, 1)` and every `r ≥ 0`, `E_μ[exp(θ Z_ℓ)] ≤ (1 - θ)^{-K ℓ / 2}` and
`E_μ[exp(min(Z_ℓ, r))] ≤ 1 + e r (r + 1)^{K ℓ / 2}`.

The conventions common to the lemmas of the upper bound are in the docstring of
`Incognita.Statements.P015.targets_served`.
* The integrability of `exp(θ Z_ℓ)` is part of the statement, since the integral of a function that
  is not integrable is `0` in Lean. The variable of the second bound is bounded. -/
theorem Incognita.Statements.P015.noise_exp_moment {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    (e : Fin (Fintype.card α) ≃ α) {β ω : ℕ → ℝ} (hs : NAP.IsSchedule x β ω)
    {μ : α → ℝ} (hμ : ∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      Integrable (fun ω' ↦ Real.exp (θ * NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ))
        (trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ∧
      ∫ ω', Real.exp (θ * NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ)
        ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
        (1 - θ) ^ (-((Fintype.card α : ℝ) * ℓ / 2))) ∧
    ∀ r : ℝ, 0 ≤ r →
      ∫ ω', Real.exp (min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) r)
        ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
        1 + Real.exp 1 * r * (r + 1) ^ ((Fintype.card α : ℝ) * ℓ / 2) := by
  sorry
