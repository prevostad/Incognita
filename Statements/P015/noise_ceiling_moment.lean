/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.MeanBandit
public import Incognita.BatchedBandits.NAPSchedule

/-! # P015, `lem:noise`: (v), the noise truncated at the ceiling

One frozen statement of the paper P015 (`papers/P015-optimality-vs-gap-uniformity`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P015, Lemma `lem:noise`(v)] Under Assumption `ass:schedule`, there is a constant `C`,
which depends only on the grid and `K`, such that for every `ℓ ≥ 1`,
`E_μ[exp(min(Z_ℓ, R_ℓ))] ≤ exp(C (log log (16 t_ℓ))²)`.

The conventions common to the lemmas of the upper bound are in the docstring of
`Incognita.Statements.P015.targets_served`.
* `C` is chosen before the order of the arms, the sequences and the instance. `R_ℓ` is computed
  with the margin `ω ℓ` used at `t_ℓ`. -/
theorem Incognita.Statements.P015.noise_ceiling_moment {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x)) :
    ∃ C : ℝ, ∀ (e : Fin (Fintype.card α) ≃ α) (β ω : ℕ → ℝ), NAP.IsSchedule x β ω →
      ∀ μ : α → ℝ, (∀ i, μ i ∈ Set.Icc (0 : ℝ) 1) → ∀ ℓ, 1 ≤ ℓ →
      ∫ ω', Real.exp (min (NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) (NAP.ceiling g (ω ℓ) ℓ))
        ∂(trajMeasure (nap e g β ω)
        (Environment.bandit (meanBandit (gaussianReal 0 1) μ))) ≤
        Real.exp (C * Real.log (Real.log (16 * g.t ℓ)) ^ 2) := by
  sorry
