/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.ValuesAttained
public import Incognita.P017.ScalingCompact

/-! # P017, `prop:value`(i): the minima of the anytime game are attained

The proof of the frozen statement `Incognita.Statements.P017.value_attained` [INC-P017, Proposition
`prop:value`(i)]. Both parts are the same argument, `exists_iSup_eq_iInf`: a minimising sequence of
policies has a subsequence whose risks converge, at all times and in all instances, to those of a
policy. On `[0, ∞)` this is Lemma `lem:scaling`(iv); on `[0, 1]` it is the compactness of `𝒲`
[INC-P001, Lemma `lem:g-compact`(iii)], with the continuity of the change of unit.

## Main statements

* `exists_iSup_eq_iInf`: a supremum of sequentially continuous functions attains its infimum on a
  sequentially compact set.
* `tendsto_riskAt_unit`: the risk at time `t` is weakly continuous on `𝒲`.
* `exists_tendsto_riskAt_unit`: the analogue of `scaling_compact` for the policies on `[0, 1]`.
* `Incognita.P017.value_attained` [INC-P017, Proposition `prop:value`(i)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

/-- If every sequence of a nonempty set `S` has a subsequence along which the functions `F · i`
converge, for all `i`, to their values at a point of `S`, then `⨆ i, F · i` attains its infimum
on `S`. -/
lemma exists_iSup_eq_iInf {X ι : Type*} {S : Set X} (hS : S.Nonempty) (F : X → ι → ℝ≥0∞)
    (hseq : ∀ u : ℕ → X, (∀ n, u n ∈ S) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x ∈ S,
      ∀ i, Tendsto (fun n ↦ F (u (φ n)) i) atTop (𝓝 (F x i))) :
    ∃ x ∈ S, ⨆ i, F x i = ⨅ y ∈ S, ⨆ i, F y i := by
  obtain ⟨v, -, hv, hvS⟩ := exists_seq_tendsto_sInf (hS.image fun x ↦ ⨆ i, F x i)
    (OrderBot.bddBelow _)
  rw [sInf_image] at hv
  choose u hu huv using hvS
  obtain ⟨φ, hφ, x, hx, hlim⟩ := hseq u hu
  refine ⟨x, hx, le_antisymm (iSup_le fun i ↦ ?_) (iInf₂_le x hx)⟩
  refine le_of_tendsto_of_tendsto' (hlim i) (hv.comp hφ.tendsto_atTop) fun n ↦ ?_
  simp only [Function.comp_apply, ← huv]
  exact le_iSup (F (u (φ n))) i

section Unit

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]

/-- For `t ∈ (0, 1]`, the risk at time `t` is weakly continuous on `𝒲`, along sequences. -/
lemma tendsto_riskAt_unit {Qs : ℕ → ProbabilityMeasure (Omega α)} {Q : ProbabilityMeasure (Omega α)}
    (hQs : ∀ n, IsLimitPolicy α (Qs n : Measure _)) (hQ : IsLimitPolicy α (Q : Measure _))
    (hlim : Tendsto Qs atTop (𝓝 Q)) {t : I} (ht : 0 < t) (h : α → ℝ) :
    Tendsto (fun n ↦ riskAt (Qs n : Measure _) h t) atTop (𝓝 (riskAt (Q : Measure _) h t)) := by
  have hres := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ Q hlim
    (continuous_rescaleMap (α := α) (t : ℝ) (unitDilation t))
  simp_rw [riskAt_eq_mul_risk_rescaleUnit ht]
  exact ENNReal.Tendsto.const_mul (Incognita.P001.tendsto_risk
    (fun n ↦ isLimitPolicy_rescaleUnit (hQs n) ht) (isLimitPolicy_rescaleUnit hQ ht)
    hres tendsto_const_nhds) (Or.inr ENNReal.ofReal_ne_top)

/-- Every sequence of limit policies on `[0, 1]` has a subsequence whose risks converge, at all
times `t ∈ (0, 1]` and in all instances, to those of a limit policy. -/
lemma exists_tendsto_riskAt_unit (Qs : ℕ → Measure (Omega α)) (hQs : ∀ n, IsLimitPolicy α (Qs n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q : Measure (Omega α), IsLimitPolicy α Q ∧
      ∀ t : I, 0 < t → ∀ h : α → ℝ,
        Tendsto (fun n ↦ riskAt (Qs (φ n)) h t) atTop (𝓝 (riskAt Q h t)) := by
  let P : ℕ → ProbabilityMeasure (Omega α) := fun n ↦ ⟨Qs n, (hQs n).isProbabilityMeasure⟩
  obtain ⟨Q, hQ, φ, hφ, hlim⟩ :=
    (Incognita.P001.limitPolicies_convex_compact (α := α)).2.tendsto_subseq (x := P) hQs
  exact ⟨φ, hφ, Q, hQ, fun t ht h ↦ tendsto_riskAt_unit (fun n ↦ hQs (φ n)) hQ hlim ht h⟩

end Unit

/-- [INC-P017, Proposition `prop:value`(i)] For every `K ≥ 2`, the minima that define `W_K` and
`W_K^η`, `η ∈ (0, 1]`, are attained. -/
theorem value_attained
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    (∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α),
      Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q ∧
      ⨆ (t : NNReal) (_ : 0 < t), ⨆ h : α → ℝ,
          Incognita.StochasticBandits.LimitGame.riskAt Q h t / ENNReal.ofReal (Real.sqrt t) =
        Incognita.StochasticBandits.LimitGame.anytimeValue α) ∧
    ∀ η ∈ Set.Ioc (0 : ℝ) 1,
      ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
        ⨆ (t : unitInterval) (_ : η ≤ t), ⨆ h : α → ℝ,
            Incognita.StochasticBandits.LimitGame.riskAt Q h t /
              ENNReal.ofReal (Real.sqrt (t : ℝ)) =
          Incognita.StochasticBandits.LimitGame.windowValue α η := by
  have hdiv : ∀ {r : ℝ}, 0 < r → (ENNReal.ofReal √r)⁻¹ ≠ ⊤ := fun hr ↦
    ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hr)).ne'
  refine ⟨?_, fun η hη ↦ ?_⟩
  · obtain ⟨Q, hQ, h⟩ := exists_iSup_eq_iInf (S := {Q | IsHalfLinePolicy α Q})
      exists_isHalfLinePolicy
      (fun Q (p : {t : ℝ≥0 // 0 < t} × (α → ℝ)) ↦ riskAt Q p.2 p.1 / ENNReal.ofReal √(p.1 : ℝ≥0))
      fun u hu ↦ by
        obtain ⟨φ, hφ, Q, hQ, hlim⟩ := scaling_compact u hu
        exact ⟨φ, hφ, Q, hQ, fun p ↦ ENNReal.Tendsto.mul_const (hlim p.1 p.1.property p.2)
          (Or.inr (hdiv (NNReal.coe_pos.2 p.1.property)))⟩
    refine ⟨Q, hQ, ?_⟩
    simpa only [anytimeValue, iSup_prod, iSup_subtype, Set.mem_ofPred_eq] using h
  · have hpos : ∀ t : I, η ≤ t → 0 < t := fun t ht ↦ unitInterval.coe_pos.1 (hη.1.trans_le ht)
    obtain ⟨Q, hQ, h⟩ := exists_iSup_eq_iInf (S := {Q | IsLimitPolicy α Q})
      Incognita.P001.exists_isLimitPolicy
      (fun Q (p : {t : I // η ≤ t} × (α → ℝ)) ↦
        riskAt Q p.2 p.1 / ENNReal.ofReal √((p.1 : I) : ℝ))
      fun u hu ↦ by
        obtain ⟨φ, hφ, Q, hQ, hlim⟩ := exists_tendsto_riskAt_unit u hu
        exact ⟨φ, hφ, Q, hQ, fun p ↦ ENNReal.Tendsto.mul_const (hlim p.1 (hpos _ p.1.property) p.2)
          (Or.inr (hdiv (unitInterval.coe_pos.2 (hpos _ p.1.property))))⟩
    refine ⟨Q, hQ, ?_⟩
    simpa only [windowValue, iSup_prod, iSup_subtype, Set.mem_ofPred_eq] using h

end Incognita.P017
