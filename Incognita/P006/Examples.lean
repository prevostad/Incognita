/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.Grid
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # P006, `prop:witnesses`(a)–(b): the class `𝒫` and the example grids

Proofs of two frozen statements of [INC-P006, Proposition `prop:witnesses`], each with exactly the
type of `Incognita.Statements.P006.<name>`:

* (a) `witnesses_class`: Bernoulli instances with means `< 1` are in `𝒫`; an arm `δ_1` or an arm
  `𝒩(0, 1)` excludes an instance from `𝒫` (the Gaussian charges `(1, ∞)`, since the Lebesgue
  measure is absolutely continuous with respect to it);
* (b) `witnesses_grids`: `𝖲_s`, `𝖦_s`, `𝖣_s` are grids, with ratios tending to `1`, `1`, and
  equal to `2`; `t_ℓ = ℓ` is not a grid.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Incognita.P006

open Incognita.BatchedBandits

/-- The law `𝒩(0, 1)` is not a law on `[0, 1]`: it charges `(1, ∞)`. -/
lemma gaussianReal_not_mem_unitLaws : gaussianReal 0 1 ∉ unitLaws := by
  rintro ⟨-, h⟩
  have hvol : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le h
  have : volume (Set.Ioi (1 : ℝ)) = 0 :=
    measure_mono_null (t := {x | x ∉ Set.Icc (0 : ℝ) 1})
      (fun x hx hx' ↦ (not_le.mpr (Set.mem_Ioi.mp hx)) hx'.2) (ae_iff.mp hvol)
  simp at this

/-- [INC-P006, Proposition `prop:witnesses`(a)] Bernoulli instances with all means `< 1` are in
`𝒫`; an instance with an arm `δ_1`, or an arm `𝒩(0, 1)`, is not. The hypothesis `K ≥ 2` is not
used. -/
@[nolint unusedArguments]
theorem witnesses_class {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) :
    (∀ p : α → unitInterval, (∀ c, (p c : ℝ) < 1) →
        LMLExplore.Bandits.bernoulliBandit p ∈ Incognita.BatchedBandits.unitBandits α) ∧
      (∀ (ν : ProbabilityTheory.Kernel α ℝ) (a : α), ν a = MeasureTheory.Measure.dirac 1 →
        ν ∉ Incognita.BatchedBandits.unitBandits α) ∧
      (∀ (ν : ProbabilityTheory.Kernel α ℝ) (a : α), ν a = ProbabilityTheory.gaussianReal 0 1 →
        ν ∉ Incognita.BatchedBandits.unitBandits α) :=
  ⟨fun p hp ↦ bernoulliBandit_mem_unitBandits_of_lt_one p hp,
    fun ν a ha ↦ not_mem_unitBandits_of_integral_eq_one (a := a) (by simp [ha]),
    fun ν a ha hν ↦ gaussianReal_not_mem_unitLaws (ha ▸ hν.1 a)⟩

/-- [INC-P006, Proposition `prop:witnesses`(b)] `𝖲_s`, `𝖦_s`, `𝖣_s` are grids; `x_ℓ → 1` on `𝖲_s`
and `𝖦_s`, `x_ℓ = 2` on `𝖣_s` for `ℓ ≥ 2`; `t_ℓ = ℓ` is not a grid. The hypothesis `K ≥ 2` is
not used. -/
@[nolint unusedArguments]
theorem witnesses_grids {α : Type*} [Fintype α]
    (_hK : 2 ≤ Fintype.card α) {s : ℕ} (hs : max 2 (Fintype.card α) ≤ s) :
    (∃ g : Incognita.BatchedBandits.Grid (Fintype.card α), ∀ ℓ, 1 ≤ ℓ → g.t ℓ = s + ℓ - 1) ∧
      (∃ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        ∀ ℓ, 1 ≤ ℓ → g.t ℓ = s * 2 ^ (ℓ - 1)) ∧
      (∃ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        ∀ ℓ, 1 ≤ ℓ → g.t ℓ = s ^ 2 ^ (ℓ - 1)) ∧
      Filter.Tendsto (Incognita.BatchedBandits.Grid.sequential s hs).ratio Filter.atTop
        (nhds 1) ∧
      Filter.Tendsto (Incognita.BatchedBandits.Grid.geometric s hs).ratio Filter.atTop
        (nhds 1) ∧
      (∀ ℓ, 2 ≤ ℓ → (Incognita.BatchedBandits.Grid.doublyExp s hs).ratio ℓ = 2) ∧
      ¬ ∃ g : Incognita.BatchedBandits.Grid (Fintype.card α), ∀ ℓ, g.t ℓ = ℓ :=
  ⟨⟨Grid.sequential s hs, fun _ hℓ ↦ Grid.sequential_t hℓ⟩,
    ⟨Grid.geometric s hs, fun _ hℓ ↦ Grid.geometric_t hℓ⟩,
    ⟨Grid.doublyExp s hs, fun _ hℓ ↦ Grid.doublyExp_t hℓ⟩,
    Grid.tendsto_ratio_sequential hs, Grid.tendsto_ratio_geometric hs,
    fun _ hℓ ↦ Grid.ratio_doublyExp hℓ,
    fun ⟨g, hg⟩ ↦ Grid.not_exists_t_eq_id ⟨g, funext hg⟩⟩

end Incognita.P006
