/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box

/-! # P019, `thm:exact`(iii): one future end is not enough on a fragile class

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Theorem `thm:exact`(iii), first claim] Let `F` be a fragile class with a logarithmic
box, `K ≥ 2` and `x ∈ [1, ∞)`. No learner `Π = (π^g)_g` of `𝓜_1` satisfies
`limsup_ℓ E_{ν,π^g}[N_a(t_ℓ)] / log t_ℓ ≤ x² / 𝒦_a` for every grid `g` with limit `x` and long
batches, every instance `ν` of elements of `F` and every sub-optimal arm `a`.

The second claim ("More precisely…") is `Incognita.Statements.P019.exact_fragile_growth`. The
conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* `𝒦_a` is `dInf F (ν a) m⋆`. The learner `π` is chosen after `x`: it may depend on `x`.
* The logarithmic box is a hypothesis of the whole theorem; it does not appear in the claim. -/
theorem Incognita.Statements.P019.exact_fragile {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box)
    (hfr : IsFragile F) {x : ℝ} (hx : 1 ≤ x) :
    ¬ ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, InfoModel (1 : ℕ∞) π ∧
      ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) → g.HasLongBatches →
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) →
          ∀ a : α, 0 < gap ν a →
            limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
              ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t ℓ))) atTop ≤
                ENNReal.ofReal (x ^ 2) *
                  (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹ := by
  sorry
