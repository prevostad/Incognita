/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.PriceLower

/-! # P014, `thm:price`(iii): the lower bounds for the regret

`price_regret_lower`, the frozen statement of [INC-P014, Theorem `thm:price`(iii), lower bound]: the
regret over `S(ν)` is a weighted count, to which `ofReal_le_worstFactor` applies. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P014

section Aux

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [DecidableEq α] in
/-- The weights `w_c = Δ_c / S(ν)` of the regret satisfy the conditions of `ofReal_le_worstFactor`,
and the regret over `S(ν) L` is the weighted count over `L`. -/
lemma regret_weight_spec {ν : Kernel α ℝ} (hν : ν ∈ unitBandits α)
    (hsub : ∃ a : α, 0 < gap ν a) {S : ℝ} (hS : S = ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
      gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal) :
    (∀ c, 0 ≤ gap ν c / S) ∧ (∀ c, 0 < gap ν c / S → 0 < gap ν c) ∧ (∑ c, gap ν c / S /
      (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal = 1) ∧
      ∀ (v : α → ℝ) (L : ℝ), (∑ c, gap ν c * v c) / (S * L) = (∑ c, gap ν c / S * v c) / L := by
  have h0 (c : α) : 0 ≤ gap ν c := gap_nonneg
  have hS0 : 0 < S := by
    obtain ⟨a, ha⟩ := hsub
    exact hS ▸ Finset.sum_pos (fun c hc ↦ div_pos (Finset.mem_filter.1 hc).2
      (P000.toReal_dInf_pos hν (Finset.mem_filter.1 hc).2)) ⟨a, by simpa using ha⟩
  refine ⟨fun c ↦ div_nonneg (h0 c) hS0.le, fun c h ↦ (div_pos_iff_of_pos_right hS0).1 h, ?_,
    fun v L ↦ ?_⟩
  · simp_rw [div_right_comm _ S]
    rw [← Finset.sum_div, div_eq_one_iff_eq hS0.ne', hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs with h
    · rfl
    · rw [(not_lt.1 h).antisymm (h0 c), zero_div]
  · simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, div_div]

end Aux

/-- [INC-P014, Theorem `thm:price`(iii), lower bound] `ofReal_le_worstFactor` for the regret. -/
theorem price_regret_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {X : ℝ} (hX : 1 ≤ X) (k : ℕ)
    (π : Grid (Fintype.card α) → Algorithm Unit α ℝ) (hπ : InfoModel (k : ℕ∞) π)
    (hc : ∀ g ∈ gridClass (Fintype.card α) X, IsConsistentAtBatchEnds (π g) g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (hsub : ∃ a : α, 0 < gap ν a) :
    ENNReal.ofReal (if k ≤ 1 then X ^ 2 else if k = 2 then X else 1) ≤
      worstFactor (gridClass (Fintype.card α) X) (fun g ℓ ↦
        (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (π g) (Environment.bandit ν))) /
        ((∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
          gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal) *
          Real.log (g.t (ℓ + 2)))) := by
  obtain ⟨h0, h1, h2, h3⟩ := regret_weight_spec hν hsub rfl
  simp_rw [h3]
  exact ofReal_le_worstFactor hK hX k π hπ hc ν hν h0 h1 h2

end Incognita.P014
