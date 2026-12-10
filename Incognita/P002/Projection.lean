/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftTilt

/-! # P002: the Kullback–Leibler projection

Proofs of [INC-P002, lem:projection]: the binding case `m(ρ) < ℓ < x_max` (`projection`), from
existence by compactness (`Incognita.TransferBandits.exists_isKLProj`), the tilted form
(`exists_mul_eq_of_isKLProj`), uniqueness (`eq_of_isKLProj`), the level of the projection
(`vecMean_eq_of_isKLProj`) and `K_S(ρ, ℓ) ∈ (0, ∞)` (`vecKs_pos`, `vecKs_ne_top`); and the case
`ℓ ≤ m(ρ)` (`projection_of_le`), from Gibbs' equality case (`vecKL_eq_zero_iff`).

`|S| ≥ 2` (`_hS2`) is not used, nor, in `projection_of_le`, `S ⊆ [0,1]` (`_hS`).
-/

@[expose] public section

open Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P002

/-- [INC-P002, Lemma `lem:projection`, case `m(ρ) < ℓ < x_max`] The KL projection of `ρ` on
`{m ≥ ℓ}` exists, is unique, is the tilt `Q(y) = ρ(y)/(1 - λ(y - ℓ))` on `supp ρ` with
`λ ∈ (0, 1/(x_max - ℓ)]`, vanishes off `supp ρ ∪ {x_max}`, charges a new point `x_max` only if
`λ = 1/(x_max - ℓ)`, has mean `ℓ`, and `K_S(ρ, ℓ) = KL(ρ, Q) ∈ (0, ∞)`. `|S| ≥ 2` is not used. -/
theorem projection
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    (hSne : S.Nonempty) {ρ : S → ℝ} (hρ : ρ ∈ probVecs S) {ℓ : ℝ} (hℓ : vecMean ρ < ℓ)
    (hℓmax : ℓ < S.max' hSne) :
    ∃ (lam : ℝ) (Q : S → ℝ), 0 < lam ∧ lam ≤ 1 / (S.max' hSne - ℓ) ∧ Q ∈ probVecs S ∧
      (∀ y : S, 0 < ρ y → Q y = ρ y / (1 - lam * ((y : ℝ) - ℓ))) ∧
      (∀ y : S, ρ y = 0 → (y : ℝ) ≠ S.max' hSne → Q y = 0) ∧
      (∀ y : S, (y : ℝ) = S.max' hSne → 0 < Q y → ρ y = 0 → lam = 1 / (S.max' hSne - ℓ)) ∧
      vecMean Q = ℓ ∧
      IsKLProj ρ ℓ Q ∧ (∀ Q', IsKLProj ρ ℓ Q' → Q' = Q) ∧
      vecKs S ρ ℓ = vecKL ρ Q ∧ 0 < vecKL ρ Q ∧ vecKL ρ Q < ∞ := by
  set b := S.max' hSne
  set y₁ : S := ⟨b, S.max'_mem hSne⟩
  have hy₁ : (y₁ : ℝ) = b := rfl
  have hSb : ∀ y ∈ S, y ≤ b := fun y hy ↦ S.le_max' y hy
  have hbℓ : 0 < b - ℓ := sub_pos.2 hℓmax
  obtain ⟨Q, hQ⟩ := exists_isKLProj hρ (y₁ := y₁) hℓmax.le
  obtain ⟨t, ht, htb, hQw⟩ := exists_mul_eq_of_isKLProj hS hSb hy₁ hρ hℓ hℓmax hQ
  have hpos : 0 < vecKs S ρ ℓ := vecKs_pos hS hρ hℓ
  have hfin : vecKs S ρ ℓ ≠ ∞ := vecKs_ne_top hy₁ hρ hℓmax
  have hKL := vecKs_eq_of_isKLProj hQ
  refine ⟨t, Q, ht, (le_div_iff₀ hbℓ).2 htb, hQ.1,
    fun y hy ↦ ?_, fun y hy0 hyb ↦ ?_, fun y hyb hQy hy0 ↦ ?_,
    vecMean_eq_of_isKLProj hρ hQ hpos hfin, hQ,
    fun Q' hQ' ↦ eq_of_isKLProj hS hSb hy₁ hρ hℓmax hQ' hQ, hKL, hKL ▸ hpos,
    lt_top_iff_ne_top.2 (hKL ▸ hfin)⟩
  · -- on `supp ρ` the weight is nonzero
    have hw : 1 - t * ((y : ℝ) - ℓ) ≠ 0 := fun h ↦ by
      have := hQw y
      rw [h, mul_zero] at this
      exact hy.ne this
    exact eq_div_of_mul_eq hw (hQw y)
  · -- off `supp ρ ∪ {x_max}` the weight is positive
    have hw := tilt_weight_pos (ℓ := ℓ) ht.le htb (hSb y y.property)
      (Or.inl (lt_of_le_of_ne (hSb y y.property) hyb))
    have := hQw y
    rw [hy0] at this
    exact (mul_eq_zero.1 this).resolve_right hw.ne'
  · -- a new atom at `x_max` forces `λ (x_max - ℓ) = 1`
    have := hQw y
    rw [hy0, hyb] at this
    have hw : 1 - t * (b - ℓ) = 0 := (mul_eq_zero.1 this).resolve_left hQy.ne'
    field_simp
    linarith

/-- [INC-P002, Lemma `lem:projection`, case `ℓ ≤ m(ρ)`] If `ℓ ≤ m(ρ)`, then `ρ` is the unique KL
projection of `ρ` on `{m ≥ ℓ}`, and `K_S(ρ, ℓ) = 0`. `S ⊆ [0,1]` and `|S| ≥ 2` are not used. -/
theorem projection_of_le
    {S : Finset ℝ} (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    {ρ : S → ℝ} (hρ : ρ ∈ probVecs S) {ℓ : ℝ} (hℓ : ℓ ≤ vecMean ρ) :
    IsKLProj ρ ℓ ρ ∧ (∀ Q, IsKLProj ρ ℓ Q → Q = ρ) ∧ vecKs S ρ ℓ = 0 := by
  refine ⟨⟨hρ, hℓ, fun q _ _ ↦ vecKL_self.trans_le zero_le⟩, fun Q hQ ↦ ?_, vecKs_eq_zero hρ hℓ⟩
  have h0 : vecKL ρ Q = 0 := le_antisymm ((hQ.2.2 ρ hρ hℓ).trans_eq vecKL_self) zero_le
  exact ((vecKL_eq_zero_iff hρ hQ.1).1 h0).symm

end Incognita.P002
