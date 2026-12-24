/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P003.CyclicLaw
public import Incognita.P003.PriorGame
public import Incognita.P003.TwoArms
public import Incognita.TransferBandits.UnitRetraction

/-! # P003: size rules and stopped games on the stacks with values in `[0,1]`

Proofs of the statements of [INC-P003, prop:stopped-games] on the paper's source space `Ω'`, whose
stacks have values in `[0,1]` (statement corrections SC2 and SC4), from the statements on the real
stacks: the truncation `ρ` of the stacks to `[0,1]` (`exists_unitRetraction`) carries a size rule
`N` on `Ω'` to the size rule `N ∘ ρ`, and a stopping time on `Ω'` extends to one on the real stacks
(`PriorStrategy.exists_isStoppingTime_of_unit`).

## Main statements

* `isUnitSizeRule_iff_exists_isSizeRule`: the size rules on `Ω'` are the restrictions of the size
  rules on the real stacks.
* `unitStoppedCounts_isUnitSizeRule`, `two_arms_unitSizeRule_eq_stoppedCounts`,
  `cyclicSize_not_unitStoppedCounts`: prop:stopped-games (a), (b), (c) on `Ω'`.

The hypotheses `K ≥ 2` and `K ≥ 3` (`_hK`) of the frozen statements are not used, except `K = 2` in
prop:stopped-games (b).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

namespace Incognita.P003

/-- [INC-P003, thm:main (a), prop:stopped-games (b), lem:lookahead: the size rules of the paper] A
map on the stacks with values in `[0,1]` is a size rule there if and only if it is the restriction
of a size rule on the real stacks. -/
theorem isUnitSizeRule_iff_exists_isSizeRule {α : Type*} [Fintype α] (_hK : 2 ≤ Fintype.card α)
    (N : unitSourceSpace α → α → ℕ) :
    IsUnitSizeRule N ↔
      ∃ N' : SourceSpace α → α → ℕ, IsSizeRule N' ∧ ∀ ω : unitSourceSpace α, N' ω = N ω := by
  refine ⟨fun hN ↦ ?_, fun ⟨N', hN', h⟩ ↦ ?_⟩
  · obtain ⟨ρ, -, hρid, hρ, hρn⟩ := exists_unitRetraction α
    exact ⟨N ∘ ρ, hN.comp_retraction hρ hρn, fun ω ↦ congrArg N (hρid ω)⟩
  · rw [← funext h]
    exact hN'.isUnitSizeRule

/-- [INC-P003, prop:stopped-games (a)] On the stacks with values in `[0,1]`, the stopped counts of a
prior game over `T'` rounds form a size rule whose total is at most `T'`. -/
theorem unitStoppedCounts_isUnitSizeRule {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    (g : PriorStrategy α) {T' : ℕ} {τ : unitSourceSpace α → ℕ} (hτ : g.IsUnitStoppingTime T' τ) :
    IsUnitSizeRule (g.unitStoppedCounts τ) ∧ ∀ ω, ∑ a, g.unitStoppedCounts τ ω a ≤ T' := by
  obtain ⟨g', τ', hτ', h⟩ := g.exists_isStoppingTime_of_unit hτ
  obtain ⟨h1, h2⟩ := stoppedCounts_isSizeRule hK g' hτ'
  rw [← funext h]
  exact ⟨h1.isUnitSizeRule, fun ω ↦ h2 ω⟩

/-- [INC-P003, prop:stopped-games (b)] With two arms, every bounded size rule on the stacks with
values in `[0,1]` is, at every point, the stopped counts of a prior game over `sup |N'|` rounds. -/
theorem two_arms_unitSizeRule_eq_stoppedCounts {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : Fintype.card α = 2)
    {N : unitSourceSpace α → α → ℕ} (hN : IsUnitSizeRule N)
    (hbdd : ∃ M : ℕ, ∀ ω, ∑ a, N ω a ≤ M) :
    ∃ (g : PriorStrategy α) (τ : unitSourceSpace α → ℕ),
      g.IsUnitStoppingTime (sSup (Set.range fun ω ↦ ∑ a, N ω a)) τ ∧
        ∀ ω, g.unitStoppedCounts τ ω = N ω := by
  obtain ⟨ρ, -, hρid, hρ, hρn⟩ := exists_unitRetraction α
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨g, τ, hτ, h⟩ := two_arms_sizeRule_eq_stoppedCounts hK (hN.comp_retraction hρ hρn)
    ⟨M, fun ω ↦ hM (ρ ω)⟩
  -- `ρ` is onto, so `N ∘ ρ` and `N` have the same totals.
  have hrange : (Set.range fun ω ↦ ∑ a, (N ∘ ρ) ω a) = Set.range fun ω ↦ ∑ a, N ω a :=
    Function.Surjective.range_comp (f := ρ) (fun ω ↦ ⟨ω, hρid ω⟩) fun ω ↦ ∑ a, N ω a
  rw [hrange] at hτ
  exact ⟨g, fun ω ↦ τ ω, hτ.isUnitStoppingTime, fun ω ↦
    (h ω).trans (congrArg N (hρid ω))⟩

/-- [INC-P003, prop:stopped-games (c)] On the stacks with values in `[0,1]`, the cyclic map is a
size rule with total at most `3`, and no stopped prior game has its law under every source
instance. -/
theorem cyclicSize_not_unitStoppedCounts {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 3 ≤ Fintype.card α) {a₁ a₂ a₃ : α}
    (h₁₂ : a₁ ≠ a₂) (h₂₃ : a₂ ≠ a₃) (h₁₃ : a₁ ≠ a₃) :
    IsUnitSizeRule (fun ω : unitSourceSpace α ↦ cyclicSize a₁ a₂ a₃ ω) ∧
      (∀ ω : unitSourceSpace α, ∑ a, cyclicSize a₁ a₂ a₃ ω a ≤ 3) ∧
      ¬ ∃ (T' : ℕ) (g : PriorStrategy α) (τ : unitSourceSpace α → ℕ), g.IsUnitStoppingTime T' τ ∧
        ∀ ν' ∈ unitBandits α, (unitSourceMeasure ν').map (g.unitStoppedCounts τ) =
          (unitSourceMeasure ν').map (fun ω : unitSourceSpace α ↦ cyclicSize a₁ a₂ a₃ ω) := by
  obtain ⟨hsize, hsum, hnot⟩ := cyclicSize_not_stoppedCounts hK h₁₂ h₂₃ h₁₃
  refine ⟨hsize.isUnitSizeRule, fun ω ↦ hsum ω, fun ⟨T', g, τ, hτ, hlaw⟩ ↦ hnot ?_⟩
  obtain ⟨g', τ', hτ', h⟩ := g.exists_isStoppingTime_of_unit hτ
  refine ⟨T', g', τ', hτ', fun ν' hν' ↦ ?_⟩
  have : IsMarkovKernel ν' := hν'.1
  rw [← map_val_unitSourceMeasure hν'.2,
    Measure.map_map (g'.measurable_stoppedCounts hτ') measurable_subtypeVal,
    Measure.map_map hsize.measurable measurable_subtypeVal]
  exact (congrArg (fun f ↦ (unitSourceMeasure ν').map f) (funext h)).trans (hlaw ν' hν')

end Incognita.P003
