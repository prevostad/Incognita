/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P010.CapTerm

/-! # P010, `lem:termB`: the expected cap term is at most `∑_{t ≥ 2} t^{-2}`

Proof of the second half of the display of [INC-P010, Lemma `lem:termB`], with its middle term. As
in the paper, the bound `P'(Γ_{k⋆}(t) < μ⋆) ≤ t^{-2}` at each round (`Incognita.P010.cap_term`) is
summed over the rounds `t ∈ [K, T)`, which are a finite part of the integers `t ≥ 2`.

## Main statements

* `Incognita.P010.cap_term_sum`: the frozen statement `Incognita.Statements.P010.cap_term_sum`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Incognita.TransferBandits

namespace Incognita.P010

/-- A finite part `∑_{t = K}^{T-1} t^{-2}` of the series, for `K ≥ 2`, is at most `∑_{t ≥ 2} t^{-2}`
[INC-P010, proof of Lemma `lem:termB`, last line]. -/
lemma sum_Ico_one_div_sq_le_tsum {K : ℕ} (hK : 2 ≤ K) (T : ℕ) :
    ∑ t ∈ Ico K T, 1 / (t : ℝ) ^ 2 ≤ ∑' t : {t : ℕ // 2 ≤ t}, 1 / (t : ℝ) ^ 2 := by
  have hsum : Summable fun t : {t : ℕ // 2 ≤ t} ↦ 1 / (t : ℝ) ^ 2 :=
    hasSum_zeta_two.summable.comp_injective Subtype.val_injective
  rw [← sum_subtype_of_mem (p := (2 ≤ ·)) (fun t : ℕ ↦ 1 / (t : ℝ) ^ 2)
    fun t ht ↦ hK.trans (mem_Ico.1 ht).1]
  exact hsum.sum_le_tsum _ fun t _ ↦ by positivity

/-- `∑_{t ≥ 2} t^{-2} ≤ 0.65` [INC-P010, Lemma `lem:termB`]: every finite part of the series is
(`sum_Ico_one_div_sq_le`). -/
lemma tsum_one_div_sq_le : ∑' t : {t : ℕ // 2 ≤ t}, 1 / (t : ℝ) ^ 2 ≤ 0.65 := by
  refine Real.tsum_le_of_sum_le (fun t ↦ by positivity) fun u ↦ ?_
  have hsub : u.map (Function.Embedding.subtype _) ⊆
      Ico 2 ((u.map (Function.Embedding.subtype _)).sup id + 1) := fun t ht ↦ by
    obtain ⟨x, -, rfl⟩ := mem_map.1 ht
    exact mem_Ico.2 ⟨x.property, Nat.lt_succ_of_le (le_sup (f := id) ht)⟩
  calc ∑ t ∈ u, 1 / (t : ℝ) ^ 2
      = ∑ t ∈ u.map (Function.Embedding.subtype _), 1 / (t : ℝ) ^ 2 := by simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ by positivity
    _ ≤ 0.65 := sum_Ico_one_div_sq_le le_rfl _

/-- [INC-P010, Lemma `lem:termB`, the bound of the expectation by the series] Let `K ≥ 2`,
`L ∈ (0,1)^K`, `(ν, ν') ∈ 𝒫_L`, `a` a suboptimal arm, `k⋆` an optimal arm and `T ≥ 3`. For every
`n ∈ ℕ^K`, with the source data `D` of the constant size rule `N' ≡ n`,
`E'_{ν'}[E_cap] ≤ ∑_{t ≥ 2} t^{-2}` and `∑_{t ≥ 2} t^{-2} ≤ 0.65`. The suboptimal arm `a` and
`T ≥ 3` serve only to apply `cap_term`, whose proof does not use them. -/
theorem cap_term_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ}
    (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L)
    {a k₀ : α}
    (ha : ∃ b, (ν a)[id] < (ν b)[id]) (hk₀ : (ν k₀)[id] = bestMean ν) {T : ℕ} (hT : 3 ≤ T)
    (n : α → ℕ) :
    ∫ ω, (capTerm L (sourceData (constSize n) ω) k₀ (bestMean ν) T : ℝ) ∂(sourceMeasure ν') ≤
        ∑' t : {t : ℕ // 2 ≤ t}, 1 / (t : ℝ) ^ 2 ∧
      ∑' t : {t : ℕ // 2 ≤ t}, 1 / (t : ℝ) ^ 2 ≤ 0.65 := by
  classical
  refine ⟨?_, tsum_one_div_sq_le⟩
  have := hνν'.2.1.1
  set E : ℕ → Set (SourceSpace α) :=
    fun t ↦ {ω | bcucbCap L (sourceData (constSize n) ω) t k₀ < (bestMean ν : EReal)} with hE
  have hEm : ∀ t, MeasurableSet (E t) := fun t ↦
    measurableSet_lt (measurable_bcucbCap_constSize L n t k₀) measurable_const
  calc ∫ ω, (capTerm L (sourceData (constSize n) ω) k₀ (bestMean ν) T : ℝ) ∂(sourceMeasure ν')
      = ∫ ω, ∑ t ∈ Ico (Fintype.card α) T, (E t).indicator 1 ω ∂(sourceMeasure ν') := by
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        simp only [capTerm, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
          Set.indicator_apply, hE, Set.mem_ofPred_eq, Pi.one_apply]
    _ = ∑ t ∈ Ico (Fintype.card α) T, (sourceMeasure ν').real (E t) := by
        rw [integral_finsetSum (f := fun t ω ↦ (E t).indicator 1 ω) _
          fun t _ ↦ (integrable_const 1).indicator (hEm t)]
        exact sum_congr rfl fun t _ ↦ integral_indicator_one (hEm t)
    _ ≤ ∑ t ∈ Ico (Fintype.card α) T, 1 / (t : ℝ) ^ 2 :=
        sum_le_sum fun t ht ↦ (cap_term hK hL hνν' ha hk₀ hT n).1 t (hK.trans (mem_Ico.1 ht).1)
    _ ≤ _ := sum_Ico_one_div_sq_le_tsum hK T

end Incognita.P010
