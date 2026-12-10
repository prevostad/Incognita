/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.FourLocal
public import TauCeti.Probability.BrownianMotion.Filtered
public import TauCeti.Probability.BrownianMotion.WienerMeasure

/-! # P001, `lem:g-min`(iii): the minima are attained

The proof of the frozen statement `Incognita.Statements.P001.values_attained`: the infima
`V_K(H)`, `B_K(Π)` and `V_K` over the limit policies are attained.

* The set `𝒲` of limit policies is nonempty (`exists_isLimitPolicy`): the policy that gives all
  the time to one arm and observes a Brownian motion on it (`isLimitPolicy_singleArmPolicy`),
  built from Wiener measure (TauCeti's `wienerMeasure`).
* `𝒲` is compact (`limitPolicies_convex_compact`, `lem:g-compact`) and the worst-case and Bayes
  risks are lower semicontinuous on it (`supRisk_semicontinuous`, `bayesRisk_semicontinuous`,
  `lem:g-min`(i), (ii)), so they attain their infima on it (Mathlib's
  `LowerSemicontinuousOn.exists_isMinOn`), as in the paper: `exists_supRisk_eq_valueOn` (from
  `Incognita.P001.FourLocal`) for `V_K(H)` and `V_K`, `exists_bayesRisk_eq_bayesValue` for
  `B_K(Π)`.

## Main statements

* `Incognita.P001.exists_isLimitPolicy`: there is a limit policy.
* `Incognita.P001.exists_bayesRisk_eq_bayesValue`: `B_K(Π)` is attained, given a limit policy.
* `Incognita.P001.values_attained` [INC-P001, Lemma `lem:g-min`(iii)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

/-- There is a limit policy on every finite nonempty set of arms: the policy that gives all the time
to one arm and observes on it the Brownian motion `ω ↦ ω(t) - ω(0)` of Wiener measure on
`C(ℝ≥0, ℝ)`, relative to its natural filtration (`isLimitPolicy_singleArmPolicy`). -/
lemma exists_isLimitPolicy {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    ∃ Q : Measure (Omega α), IsLimitPolicy α Q := by
  let W : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun t ω ↦ ω t - ω 0
  have hcont : ∀ ω, Continuous (W · ω) := fun ω ↦ ω.continuous.sub continuous_const
  have hmeas : ∀ t, StronglyMeasurable (W t) := fun t ↦
    ((continuous_eval_const t).sub (continuous_eval_const 0)).stronglyMeasurable
  have hB : IsPreBrownianReal W TauCeti.wienerMeasure :=
    TauCeti.isPreBrownianReal_eval_wienerMeasure.congr fun _ ↦
      TauCeti.ae_eval_zero_wienerMeasure.mono fun ω h ↦ by simp [W, h]
  exact ⟨_, isLimitPolicy_singleArmPolicy (hB.isFilteredPreBrownianReal_natural hmeas) hcont
    (fun _ ↦ sub_self _) (Classical.arbitrary α)⟩

/-- [INC-P001, Lemma `lem:g-min`(iii)] for `B_K(Π)`, given a limit policy: the infimum
`B_K(Π) = inf_{Q ∈ 𝒲} ∫ r(Q, h) Π(dh)` is attained (a lower semicontinuous function on the compact
set `𝒲`), as `exists_supRisk_eq_valueOn` for `V_K(H)`. -/
lemma exists_bayesRisk_eq_bayesValue {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    (prior : Measure (α → ℝ)) [IsProbabilityMeasure prior]
    (hW : ∃ Q : Measure (Omega α), IsLimitPolicy α Q) :
    ∃ Q : Measure (Omega α), IsLimitPolicy α Q ∧
      ∫⁻ h, risk α Q h ∂prior = bayesValue α prior := by
  obtain ⟨Q₀, hQ₀⟩ := hW
  have := hQ₀.isProbabilityMeasure
  obtain ⟨Q, hQ, hmin⟩ := (bayesRisk_semicontinuous prior).2.1.exists_isMinOn
    ⟨⟨Q₀, inferInstance⟩, hQ₀⟩ (limitPolicies_convex_compact (α := α)).2
  refine ⟨Q, hQ, le_antisymm ?_ ?_⟩ <;> unfold bayesValue
  · refine le_iInf₂ fun Q' hQ' ↦ ?_
    have := hQ'.isProbabilityMeasure
    exact hmin (show IsLimitPolicy α ((⟨Q', inferInstance⟩ : ProbabilityMeasure _) : Measure _)
      from hQ')
  · exact iInf₂_le (f := fun (Q' : Measure (Omega α)) (_ : IsLimitPolicy α Q') ↦
      ∫⁻ h, risk α Q' h ∂prior) _ hQ

-- The frozen statement's `⨆` in `ℝ≥0∞` is elaborated without Mathlib's
-- `CompleteLattice.toCompletePartialOrder` (not imported there): erased here too, so that the
-- `SupSet` instance, hence the type, is the same term (as for `huntStein_average`).
attribute [-instance] CompleteLattice.toCompletePartialOrder in
/-- [INC-P001, Lemma `lem:g-min`(iii)] For a nonempty `H ⊆ ℝ^K` and a Borel probability `Π` on
`ℝ^K`, the infima `V_K(H) = inf_Q sup_{h ∈ H} r(Q, h)` (in particular `V_K = V_K(ℝ^K)`) and
`B_K(Π) = inf_Q ∫ r(Q, h) Π(dh)` are attained by limit policies. -/
theorem values_attained
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {H : Set (α → ℝ)} (hH : H.Nonempty)
    (prior : MeasureTheory.Measure (α → ℝ)) [MeasureTheory.IsProbabilityMeasure prior] :
    (∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
        ⨆ h ∈ H, Incognita.StochasticBandits.LimitGame.risk α Q h =
          Incognita.StochasticBandits.LimitGame.valueOn α H) ∧
    (∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
        ∫⁻ h, Incognita.StochasticBandits.LimitGame.risk α Q h ∂prior =
          Incognita.StochasticBandits.LimitGame.bayesValue α prior) ∧
    ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
        ⨆ h, Incognita.StochasticBandits.LimitGame.risk α Q h =
          Incognita.StochasticBandits.LimitGame.value α := by
  have hW := exists_isLimitPolicy (α := α)
  obtain ⟨Q₁, hQ₁, h₁⟩ := exists_supRisk_eq_valueOn hH hW
  obtain ⟨Q₃, hQ₃, h₃⟩ := exists_supRisk_eq_valueOn Set.univ_nonempty hW
  exact ⟨⟨Q₁, hQ₁, h₁⟩, exists_bayesRisk_eq_bayesValue prior hW,
    ⟨Q₃, hQ₃, by simpa [value, valueOn] using h₃⟩⟩

end Incognita.P001
