/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.Value

/-! # P018, `cor:product`: the value when the arms have no common parameter

When the laws of the arm `k` and of its source depend on their own coordinate of `θ` only, one
constraint per suboptimal arm is enough, and the programme splits.

## Main statements

* `forall_alternatives_iff_of_product`: the constraints are lower bounds of the coordinates `x_a`.
* `product_value` [INC-P018, cor:product]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Bandits Incognita.TransferBandits

open Incognita.BatchedBandits (allocationCost)

open scoped ENNReal NNReal

namespace Incognita.P018

section Constraints

variable {α : Type*} {Θ' : α → Type*} [∀ k, TopologicalSpace (Θ' k)] [Fintype α] [Nonempty α]
  [MeasurableSpace α] {M : StructuredModel (∀ k, Θ' k) α α} {θ : ∀ k, Θ' k}

/-- In a product model, an allocation satisfies all the constraints exactly when each coordinate
`x_a`, `a ≠ k⋆`, is at least `(1 - c_a κ'_a(θ, ϑ))_+ / κ_a(θ, ϑ)` for every `ϑ` with
`μ_a(ϑ) > μ⋆(θ)`. -/
lemma forall_alternatives_iff_of_product (hM : M.HasContinuousDivergences)
    (hprod : ∀ k θ ϑ, θ k = ϑ k → M.target θ k = M.target ϑ k ∧ M.source θ k = M.source ϑ k)
    (c : α → ℝ≥0) (x : α → ℝ≥0) :
    (∀ ϑ ∈ M.alternatives θ, 1 ≤ M.information θ x (fun k ↦ (c k : ℝ≥0∞)) ϑ) ↔
      ∀ a ≠ bestArm (M.target θ), ⨆ ϑ ∈ {ϑ | bestMean (M.target θ) < (M.target ϑ a)[id]},
        (1 - c a * M.sourceKL a θ ϑ) / M.targetKL a θ ϑ ≤ x a := by
  classical
  set s := bestArm (M.target θ) with hs
  have hbest : bestMean (M.target θ) = (M.target θ s)[id] :=
    LMLExplore.Bandits.iSup_integral_eq_integral_bestArm _
  -- the constraint of the arm `a` alone, as a lower bound of `x_a`
  have hone : ∀ a ϑ, bestMean (M.target θ) < (M.target ϑ a)[id] →
      ((1 - c a * M.sourceKL a θ ϑ) / M.targetKL a θ ϑ ≤ x a ↔
        1 ≤ x a * M.targetKL a θ ϑ + c a * M.sourceKL a θ ϑ) := by
    intro a ϑ hϑ
    have h0 : M.targetKL a θ ϑ ≠ 0 := fun h ↦ by
      rw [mean_eq_of_targetKL_eq_zero h, hbest] at hϑ
      exact absurd (le_bestArm a) (not_le.2 hϑ)
    rw [ENNReal.div_le_iff h0 (hM.targetKL_ne_top a θ ϑ), tsub_le_iff_right]
  constructor
  · intro hx a ha
    refine iSup₂_le fun ϑ hϑ ↦ (hone a ϑ hϑ).2 ?_
    -- change the coordinate `a` of `θ` only
    set ϑ' := Function.update θ a (ϑ a) with hϑ'
    have hsame : M.target ϑ' a = M.target ϑ a ∧ M.source ϑ' a = M.source ϑ a :=
      hprod a _ _ (by simp [hϑ'])
    have hother : ∀ k ≠ a, M.target ϑ' k = M.target θ k ∧ M.source ϑ' k = M.source θ k :=
      fun k hk ↦ hprod k _ _ (by simp [hϑ', hk])
    have hT0 : ∀ k ≠ a, M.targetKL k θ ϑ' = 0 := fun k hk ↦ by
      rw [StructuredModel.targetKL, (hother k hk).1, klDiv_self]
    have hS0 : ∀ k ≠ a, M.sourceKL k θ ϑ' = 0 := fun k hk ↦ by
      rw [StructuredModel.sourceKL, (hother k hk).2, klDiv_self]
    have hmem : ϑ' ∈ M.alternatives θ := by
      refine ⟨mem_suboptimalAt_iff_exists.2 ⟨a, ?_⟩, hT0 _ (Ne.symm ha)⟩
      rw [(hother _ (Ne.symm ha)).1, hsame.1, ← hbest]
      exact hϑ
    have h := hx ϑ' hmem
    rw [StructuredModel.information,
      Finset.sum_eq_single_of_mem a (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩)
        fun k _ hk ↦ by rw [hT0 k hk, mul_zero],
      Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
        fun k _ hk ↦ by rw [hS0 k hk, mul_zero]] at h
    rwa [StructuredModel.targetKL, StructuredModel.sourceKL, hsame.1, hsame.2] at h
  · intro hx ϑ hϑ
    obtain ⟨a, ha⟩ := mem_suboptimalAt_iff_exists.1 hϑ.1
    have has : a ≠ s := fun h ↦ by simp [h, hs] at ha
    have hgt : bestMean (M.target θ) < (M.target ϑ a)[id] := by
      rwa [hbest, ← mean_eq_of_targetKL_eq_zero hϑ.2]
    refine ((hone a ϑ hgt).1 ((le_iSup₂ (f := fun ϑ _ ↦
      (1 - c a * M.sourceKL a θ ϑ) / M.targetKL a θ ϑ) ϑ hgt).trans (hx a has))).trans ?_
    exact add_le_add
      (Finset.single_le_sum (f := fun k ↦ (x k : ℝ≥0∞) * M.targetKL k θ ϑ) (fun _ _ ↦ zero_le)
        (Finset.mem_erase.2 ⟨has, Finset.mem_univ a⟩))
      (Finset.single_le_sum (f := fun k ↦ (c k : ℝ≥0∞) * M.sourceKL k θ ϑ) (fun _ _ ↦ zero_le)
        (Finset.mem_univ a))

end Constraints

open Classical in
/-- [INC-P018, Corollary `cor:product`] Let `Θ = ∏_k Θ^{(k)}` and `𝒥 = [K]`, where the laws of the
arm `k` and of the source `k` depend on `θ` only through its coordinate `θ^{(k)}`. For `θ ∈ Θ_1` and
`c ∈ [0, ∞)^K`, `V_θ(c) = ∑_{k ≠ k⋆} Δ_k sup {(1 - c_k κ'_k(θ, ϑ))_+ / κ_k(θ, ϑ) : ϑ ∈ Θ, μ_k(ϑ) >
μ⋆(θ)}`. Compactness is not used. -/
@[nolint unusedArguments]
theorem product_value {α : Type*} {Θ' : α → Type*} [∀ k, MetricSpace (Θ' k)]
    [∀ k, CompactSpace (Θ' k)] [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {M : StructuredModel (∀ k, Θ' k) α α}
    (hM : M.HasContinuousDivergences)
    (hprod : ∀ k θ ϑ, θ k = ϑ k → M.target θ k = M.target ϑ k ∧ M.source θ k = M.source ϑ k)
    {θ : ∀ k, Θ' k} (hθ : θ ∈ M.uniqueOptimal) (c : α → ℝ≥0) :
    (M.value θ fun k ↦ (c k : ℝ≥0∞)) = ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)),
      ENNReal.ofReal (gap (M.target θ) k) *
        ⨆ ϑ ∈ {ϑ | bestMean (M.target θ) < (M.target ϑ k)[id]},
          (1 - c k * M.sourceKL k θ ϑ) / M.targetKL k θ ϑ := by
  set s := bestArm (M.target θ) with hs
  set B : α → ℝ≥0∞ := fun k ↦ ⨆ ϑ ∈ {ϑ | bestMean (M.target θ) < (M.target ϑ k)[id]},
    (1 - c k * M.sourceKL k θ ϑ) / M.targetKL k θ ϑ with hB
  have hcost : ∀ x : α → ℝ≥0, ENNReal.ofReal (allocationCost x (M.target θ)) =
      ∑ k ∈ Finset.univ.erase s, ENNReal.ofReal (gap (M.target θ) k) * x k := fun x ↦ by
    rw [ofReal_allocationCost, ← Finset.add_sum_erase _ _ (Finset.mem_univ s), hs, gap_bestArm,
      ENNReal.ofReal_zero, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  refine le_antisymm ?_ (le_iInf₂ fun x hx ↦ ?_)
  · by_cases htop : ∃ k ≠ s, B k = ∞
    · obtain ⟨k, hk, hkB⟩ := htop
      refine le_top.trans (le_of_eq_of_le ?_ (Finset.single_le_sum
        (f := fun k ↦ ENNReal.ofReal (gap (M.target θ) k) * B k) (fun _ _ ↦ zero_le)
        (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)))
      rw [hkB, ENNReal.mul_top (by simpa using hθ k hk)]
    · push Not at htop
      refine (iInf₂_le (fun k ↦ (B k).toNNReal)
        ((forall_alternatives_iff_of_product hM hprod c _).2 fun a ha ↦ ?_)).trans ?_
      · exact (ENNReal.coe_toNNReal (htop a ha)).ge
      · rw [hcost]
        gcongr
        exact ENNReal.coe_toNNReal_le_self
  · rw [hcost]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    gcongr
    exact (forall_alternatives_iff_of_product hM hprod c x).1 hx k (Finset.ne_of_mem_erase hk)

end Incognita.P018
