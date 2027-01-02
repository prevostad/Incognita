/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustTransfer

/-! # Trimmed sums and the perturbed robust constant

Two objects of [INC-P021] (paper `P021-price-of-unknown-drift`) about the constant `D_a(c)`
(`robustConstant`).

## Main definitions

* `trimmedSum q y`: `trim_q(y)`, the sum of the `M - q` smallest of the `M` values of `y`
  [INC-P021, cor:count].
* `perturbedRobustConstant β ν ν' a ε η c`: `Φ_{ε,η}(c)` [INC-P021, eq:Phi], the perturbation of
  `𝒦_a D_a(c)` with the level `μ⋆ - 2ε` and the divergences of the sources lowered by `η`.

## Main statements

* `trimmedSum_eq_sum` (known case): if no value of `y` outside `I` is below a value in `I`, and `I`
  has `M - q` elements, then `trim_q(y) = ∑_{i ∈ I} y_i`; `trimmedSum_zero`, `trimmedSum_card`.
* `perturbedRobustConstant_mem_Icc`: `Φ_{ε,η}(c) ∈ [0, 1]` [INC-P021, eq:Phi].
* `perturbedRobustConstant_zero` (known case): `Φ_{0,0}(c) = 𝒦_a D_a(c)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Bandits
open Incognita.BatchedBandits (unitLaws)

namespace Incognita.TransferBandits

/-! ### Trimmed sums -/

section Trim

variable {σ R : Type*} [Fintype σ] [AddCommMonoid R] [LinearOrder R]

/-- The **trimmed sum** `trim_q(y)` [INC-P021, cor:count]: the sum of the `M - q` smallest of the
`M` values of `y`, written as the least sum of `M - q` values (`trimmedSum_eq_sum`). It is used for
`q ≤ M`; for `q ≥ M` it is the empty sum. -/
def trimmedSum (q : ℕ) (y : σ → R) : R :=
  (Finset.univ.powersetCard (Fintype.card σ - q)).inf'
    (Finset.powersetCard_nonempty_of_le (Nat.sub_le _ _)) fun I ↦ ∑ i ∈ I, y i

/-- Limit case: without trimming, the whole sum. -/
lemma trimmedSum_zero (y : σ → R) : trimmedSum 0 y = ∑ i, y i := by
  simp [trimmedSum, ← Finset.card_univ, Finset.powersetCard_self]

/-- Limit case: when everything is trimmed, the empty sum. -/
lemma trimmedSum_card (y : σ → R) : trimmedSum (Fintype.card σ) y = 0 := by
  simp [trimmedSum]

/-- Known case: `trim_q(y)` is the sum over any set `I` of `M - q` indices that carries the smallest
values, that is, such that no value outside `I` is below a value in `I`. -/
lemma trimmedSum_eq_sum [IsOrderedAddMonoid R] {q : ℕ} {y : σ → R} {I : Finset σ}
    (hI : I.card = Fintype.card σ - q) (h : ∀ i ∈ I, ∀ j ∉ I, y i ≤ y j) :
    trimmedSum q y = ∑ i ∈ I, y i := by
  classical
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hI⟩))
    (Finset.le_inf' _ _ fun I' hI' ↦ ?_)
  let e := Finset.equivOfCardEq
    (Finset.card_sdiff_comm (hI.trans (Finset.mem_powersetCard.1 hI').2.symm))
  rw [← Finset.sum_inter_add_sum_sdiff I I', ← Finset.sum_inter_add_sum_sdiff I' I,
    Finset.inter_comm I' I]
  refine add_le_add le_rfl ?_
  rw [← Finset.sum_coe_sort (I \ I'), ← Finset.sum_coe_sort (I' \ I), ← e.sum_comp]
  exact Finset.sum_le_sum fun i _ ↦
    h i (Finset.mem_sdiff.1 i.property).1 (e i) (Finset.mem_sdiff.1 (e i).property).2

end Trim

/-! ### The perturbed constant -/

section Perturbed

variable {α σ : Type*} [MeasurableSpace α] [MeasurableSpace σ] [Fintype σ]

/-- The **perturbed constant** `Φ_{ε,η}(c) = sup_{s ∈ [0, μ⋆ - 2ε]^σ} {1 - β_a(μ⋆ - 2ε - s) -
∑_i c_i (𝒦_inf(ν'_{a,i}, s_i) - η)_+}` [INC-P021, eq:Phi], for `ε ∈ (0, μ⋆/2)`, `η > 0` and
`c ≥ 0`. It is in `[0, 1]` (`perturbedRobustConstant_mem_Icc`). -/
noncomputable def perturbedRobustConstant (β : α → (σ → ℝ) → ℝ) (ν : Kernel α ℝ)
    (ν' : Kernel (α × σ) ℝ) (a : α) (ε η : ℝ) (c : σ → ℝ) : ℝ :=
  sSup ((fun s : σ → ℝ ↦ 1 - β a (fun i ↦ bestMean ν - 2 * ε - s i) -
    ∑ i, c i * max ((dInf unitLaws (ν' (a, i)) (s i)).toReal - η) 0) ''
      Set.Icc 0 fun _ ↦ bestMean ν - 2 * ε)

variable {β : α → (σ → ℝ) → ℝ} {ν : Kernel α ℝ} {ν' : Kernel (α × σ) ℝ}

/-- `Φ_{ε,η}(c) ∈ [0, 1]` [INC-P021, eq:Phi]. -/
lemma perturbedRobustConstant_mem_Icc (hβ : IsRobustnessProfile β) (hν' : ν' ∈ unitBandits (α × σ))
    (hμ : bestMean ν ≤ 1) (a : α) {ε η : ℝ} (hε : 0 ≤ ε) (hε' : 2 * ε ≤ bestMean ν) (hη : 0 ≤ η)
    {c : σ → ℝ} (hc : 0 ≤ c) : perturbedRobustConstant β ν ν' a ε η c ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 : ∀ x ∈ (fun s : σ → ℝ ↦ 1 - β a (fun i ↦ bestMean ν - 2 * ε - s i) -
      ∑ i, c i * max ((dInf unitLaws (ν' (a, i)) (s i)).toReal - η) 0) ''
        Set.Icc 0 fun _ ↦ bestMean ν - 2 * ε, x ≤ 1 := by
    rintro _ ⟨s, hs, rfl⟩
    have h2 := (hβ.mem_Icc a _ (sub_mem_Icc_of_mem_Icc (by linarith) hs)).1
    have h3 : 0 ≤ ∑ i, c i * max ((dInf unitLaws (ν' (a, i)) (s i)).toReal - η) 0 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (le_max_right _ _)
    dsimp only
    linarith
  have h0 : (0 : σ → ℝ) ∈ Set.Icc 0 fun _ : σ ↦ bestMean ν - 2 * ε :=
    ⟨le_rfl, fun _ ↦ sub_nonneg.2 hε'⟩
  refine ⟨le_csSup_of_le ⟨1, h1⟩ ⟨0, h0, rfl⟩ ?_, csSup_le ⟨_, 0, h0, rfl⟩ h1⟩
  have h2 := (hβ.mem_Icc a _ (sub_mem_Icc_of_mem_Icc (by linarith) h0)).2
  have h3 : ∀ i, dInf unitLaws (ν' (a, i)) 0 = 0 := fun i ↦
    have := hν'.1
    dInf_unitLaws_zero ⟨inferInstance, hν'.2 (a, i)⟩
  simp only [Pi.zero_apply, h3, ENNReal.toReal_zero, zero_sub, max_eq_right (neg_nonpos.2 hη),
    mul_zero, Finset.sum_const_zero, sub_zero] at h2 ⊢
  linarith

/-- Known case: without perturbation, `Φ_{0,0}(c) = 𝒦_a D_a(c)`. -/
lemma perturbedRobustConstant_zero (hν : ν ∈ unitBandits α) (hμ : bestMean ν < 1) {a : α}
    (ha : (ν a)[id] < bestMean ν) (c : σ → ℝ) : perturbedRobustConstant β ν ν' a 0 0 c =
      (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c := by
  rw [robustConstant, mul_inv_cancel_left₀ (toReal_dInf_bestMean_pos hν hμ ha).ne']
  simp [perturbedRobustConstant]

end Perturbed

end Incognita.TransferBandits
