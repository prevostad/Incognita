/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.FourMono
public import Incognita.P001.Girsanov

/-! # P001, `prop:four`(c): the translations of the limit game

The translation `𝒯_c Q = (Φ_c)_#(ℓ_{-c𝟙} · Q)` of a limit policy is a limit policy
(`isLimitPolicy_translate`, the first claim of [INC-P001, Lemma `lem:g-act`(i)]): under
`ℓ_{-c𝟙} · Q` the processes `X + cτ` and `(X_k + cτ_k)(X_j + cτ_j) - 1{k = j} τ_k` are
martingales by Girsanov's theorem `Incognita.P001.likelihood_girsanov` (`lem:g-like`(c)) with
`h = -c𝟙`, and these are the defining processes of `IsLimitPolicy` read through `Φ_c`. With the
risk identity `LimitGame.risk_translate`, `r(𝒯_c Q, h) = r(Q, h - c𝟙)`, this gives the invariance
of the values on translated sets.

## Main statements

* `Incognita.P001.four_translate` [INC-P001, Proposition `prop:four`(c)]: `V_K(H + c𝟙) = V_K(H)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

section Helpers

variable {α : Type*} [Fintype α]

/-- `Φ_c` reads the coordinates up to time `s` from those up to time `s`. -/
lemma measurable_coord_shiftMap (c : ℝ) (r s : I) (hrs : r ≤ s) :
    Measurable[filtration α s] fun ω ↦ ((shiftMap α c ω).1 r, (shiftMap α c ω).2 r) := by
  have hr : Measurable[filtration α r] fun ω : Omega α ↦ (ω.1 r, ω.2 r) :=
    (Filtration.stronglyAdapted_natural
      (fun t ↦ (measurable_coord α t).stronglyMeasurable) r).measurable
  have hg : Continuous fun p : (α → ℝ) × (α → ℝ) ↦ (p.1 + c • p.2, p.2) := by fun_prop
  exact hg.measurable.comp (hr.mono ((filtration α).mono hrs) le_rfl)

/-- `Φ_c` sends a pair `(X(0) = 0, τ ∈ 𝒜)` to such a pair. -/
lemma shiftMap_mem_allocations (c : ℝ) {ω : Omega α} (hω : ω.1 0 = 0 ∧ ω.2 ∈ allocations α) :
    (shiftMap α c ω).1 0 = 0 ∧ (shiftMap α c ω).2 ∈ allocations α := by
  obtain ⟨hx, hτ⟩ := hω
  refine ⟨?_, hτ⟩
  simp [shiftMap, hx, hτ.2.1]

variable [Nontrivial α] [DecidableEq α]

/-- The measure `ℓ_h · Q` of a limit policy `Q` is a probability: `E_Q[ℓ_h] = 1`
(`likelihood_martingale`, [INC-P001, Lemma `lem:g-like`(a)]). -/
lemma isProbabilityMeasure_withDensity_likelihood {Q : Measure (Omega α)}
    (hQ : IsLimitPolicy α Q) (h : α → ℝ) :
    IsProbabilityMeasure (Q.withDensity fun ω ↦ ENNReal.ofReal (likelihood α h ω)) := by
  have hm := likelihood_martingale hQ h
  have hint : Integrable (likelihood α h) Q := hm.1.integrable 1
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _), hm.2,
    ENNReal.ofReal_one]

/-- [INC-P001, Lemma `lem:g-act`(i), first claim] The translation `𝒯_c Q` of a limit policy is a
limit policy. -/
lemma isLimitPolicy_translate {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (c : ℝ) :
    IsLimitPolicy α (translate α c Q) := by
  have hS := measurable_shiftMap α c
  have := isProbabilityMeasure_withDensity_likelihood hQ (fun _ ↦ -c)
  have hG := likelihood_girsanov hQ (fun _ ↦ -c)
  have hF := measurable_coord_shiftMap (α := α) c
  refine ⟨by rw [translate]; infer_instance, ?_, fun k ↦ ?_,
    fun k j ↦ ?_⟩
  · exact (ae_map_iff hS.aemeasurable (measurableSet_setOf_mem_allocations α)).2
      ((withDensity_absolutelyContinuous _ _).ae_le
        (hQ.ae_mem.mono fun ω hω ↦ shiftMap_mem_allocations c hω))
  · refine martingale_map_of_martingale_comp hS hF
      (fun t ↦ stronglyMeasurable_comp_coord (g := fun p ↦ p.1 k) (by fun_prop) t) ?_
    convert hG.1 k using 1
    funext t ω
    simp [shiftMap]
  · refine martingale_map_of_martingale_comp hS hF (fun t ↦ ?_) ?_
    · by_cases hkj : k = j
      · simpa [hkj] using
          stronglyMeasurable_comp_coord (g := fun p ↦ p.1 j * p.1 j - p.2 j) (by fun_prop) t
      · simpa [hkj] using
          stronglyMeasurable_comp_coord (g := fun p ↦ p.1 k * p.1 j) (by fun_prop) t
    · convert hG.2 k j using 1
      funext t ω
      simp [shiftMap]

omit [Nontrivial α] [DecidableEq α] in
/-- `sup_{h ∈ H} r(𝒯_c Q, h + c𝟙) = sup_{h ∈ H} r(Q, h)`. -/
lemma iSup_risk_translate (c : ℝ) (Q : Measure (Omega α)) (H : Set (α → ℝ)) :
    ⨆ h ∈ (fun h ↦ h + fun _ ↦ c) '' H, risk α (translate α c Q) h = ⨆ h ∈ H, risk α Q h := by
  rw [iSup_image]
  simp only [risk_translate, add_sub_cancel_right]

end Helpers

/-- [INC-P001, Proposition `prop:four`(c), translations] `V_K(H + c𝟙) = V_K(H)`: `𝒯_c` maps the
limit policies to limit policies and `r(𝒯_c Q, h + c𝟙) = r(Q, h)`; the converse inequality is the
same with `-c`. The compactness of `H` is not used. -/
theorem four_translate
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {H : Set (α → ℝ)} (_hH : IsCompact H) (c : ℝ) :
    Incognita.StochasticBandits.LimitGame.valueOn α ((fun h ↦ h + fun _ ↦ c) '' H) =
      Incognita.StochasticBandits.LimitGame.valueOn α H := by
  refine le_antisymm (le_iInf₂ fun Q hQ ↦ ?_) (le_iInf₂ fun Q hQ ↦ ?_)
  · exact (iInf₂_le _ (isLimitPolicy_translate hQ c)).trans (iSup_risk_translate c Q H).le
  · refine (iInf₂_le _ (isLimitPolicy_translate hQ (-c))).trans (le_of_eq ?_)
    rw [iSup_image]
    simp only [risk_translate]
    congr! 3 with h
    congr 1
    funext k
    simp

end Incognita.P001
