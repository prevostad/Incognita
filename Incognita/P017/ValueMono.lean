/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.FourMono
public import Incognita.P017.ScalingRescale
public import Incognita.StochasticBandits.LimitGameDuplication

/-! # P017, `prop:value`(iv): the anytime value is nondecreasing in the number of arms

The proof of the frozen statement `Incognita.Statements.P017.value_mono` [INC-P017, Proposition
`prop:value`(iv)]. The `K + 1` arms are `Option α`. As in the paper, the duplication of an arm
[INC-P001, Lemma `lem:g-act`(iii)] is applied at each time `t`, through the change of unit of Lemma
`lem:scaling`(i): the two maps commute (`rescaleHalfLine_map_dup`). The proof takes any policy on
`K + 1` arms and an infimum, so it does not need a minimiser.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Duplication

variable {α : Type*} [DecidableEq α]

/-- Playing the arm `k₀` for the arms `some k₀` and `none` commutes with the change of unit. -/
lemma rescaleHalfLine_map_dup [Finite α] {k₀ : α} {L : C(Option α → ℝ, α → ℝ)}
    (hL : ∀ v k, L v k = v (some k) + if k = k₀ then v none else 0) (t : ℝ≥0)
    (Q : Measure (OmegaHalfLine (Option α))) :
    rescaleHalfLine α t (Q.map fun ω ↦ (L.comp ω.1, L.comp ω.2)) =
      (rescaleHalfLine (Option α) t Q).map (dupMap α k₀) := by
  have hΨ : Measurable fun ω : OmegaHalfLine (Option α) ↦
      ((L.comp ω.1, L.comp ω.2) : OmegaHalfLine α) :=
    ((ContinuousMap.continuous_postcomp L).measurable.comp measurable_fst).prodMk
      ((ContinuousMap.continuous_postcomp L).measurable.comp measurable_snd)
  rw [rescaleHalfLine, rescaleHalfLine, Measure.map_map (measurable_rescaleMap _ _) hΨ,
    Measure.map_map (measurable_dupMap α k₀) (measurable_rescaleMap _ _)]
  congr 1
  funext ω
  refine Prod.ext ?_ ?_ <;> ext s k <;>
    simp [rescaleMap, dupMap, dupPath, hL, mul_add]

end Duplication

/-- [INC-P017, Proposition `prop:value`(iv)] For every `K ≥ 2`, `W_K ≤ W_{K+1}`: the `K + 1` arms
are `Option α`. A policy on `K + 1` arms gives a policy on `K` arms, whose risk at time `t` in the
instance `h` is a risk of the first policy at time `t`. -/
theorem value_mono
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    Incognita.StochasticBandits.LimitGame.anytimeValue α ≤
      Incognita.StochasticBandits.LimitGame.anytimeValue (Option α) := by
  obtain ⟨k₀⟩ := (inferInstance : Nonempty α)
  let L : C(Option α → ℝ, α → ℝ) :=
    ⟨fun v k ↦ v (some k) + if k = k₀ then v none else 0, by
      refine continuous_pi fun k ↦ ?_
      split_ifs <;> fun_prop⟩
  have hL : ∀ v k, L v k = v (some k) + if k = k₀ then v none else 0 := fun _ _ ↦ rfl
  refine le_iInf₂ fun Q hQ ↦ ?_
  have := hQ.isProbabilityMeasure
  have hdup : ∀ t : ℝ≥0, 0 < t → IsLimitPolicy α
      ((rescaleHalfLine (Option α) t Q).map (dupMap α k₀)) := fun t ht ↦
    Incognita.P001.isLimitPolicy_map_dup (isLimitPolicy_rescaleHalfLine hQ ht)
      (dupMap_fst_apply α k₀) (dupMap_snd_apply α k₀)
  have hΨ : Measurable fun ω : OmegaHalfLine (Option α) ↦
      ((L.comp ω.1, L.comp ω.2) : OmegaHalfLine α) :=
    ((ContinuousMap.continuous_postcomp L).measurable.comp measurable_fst).prodMk
      ((ContinuousMap.continuous_postcomp L).measurable.comp measurable_snd)
  have hpol : IsHalfLinePolicy α (Q.map fun ω ↦ (L.comp ω.1, L.comp ω.2)) :=
    isHalfLinePolicy_of_rescaleHalfLine fun n ↦ by
      rw [rescaleHalfLine_map_dup hL]
      exact hdup _ (by positivity)
  refine iInf₂_le_of_le _ hpol (iSup₂_mono fun t ht ↦ iSup_le fun h ↦ ?_)
  refine le_trans (le_of_eq ?_)
    (le_iSup (fun h ↦ riskAt Q h t / ENNReal.ofReal √t) fun o ↦ o.elim (h k₀) h)
  rw [riskAt_eq_mul_risk_rescaleHalfLine ht, riskAt_eq_mul_risk_rescaleHalfLine ht,
    rescaleHalfLine_map_dup hL,
    Incognita.P001.risk_map_dup _ (dupMap_fst_apply α k₀) (dupMap_snd_apply α k₀)]
  congr 3
  funext o
  cases o <;> rfl

end Incognita.P017
