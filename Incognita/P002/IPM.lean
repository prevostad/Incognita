/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferSource

/-! # P002: integral probability metrics

Proofs of [INC-P002, lem:ipm] (`ipm_pseudometric`, `ipm_convex`, `ipm_tv`, `ipm_continuous`) and
[INC-P002, lem:ipm-order] (`ipm_order_abel`, `ipm_order`), from the properties of `ipm` proved
in `Incognita/TransferBandits/` (`ipm_triangle`, `ipm_mix_eq`, `ipm_tvClass`, `continuous_ipm`,
the order `ipm_w1Class_le_ipm_ksClass`, `ipm_ksClass_le_ipm_tvClass`,
`abs_vecMean_sub_le_ipm_w1Class`).

The hypotheses `S ⊆ [0,1]` and `|S| ≥ 2` (`_hS`, `_hS2`) are not used by the items of lem:ipm
other than the mean bound of (c); nor are `q, q' ∈ 𝒫_S` by the Abel identity, beyond
`∑_y (q(y) - q'(y)) = 0`.
-/

@[expose] public section

open Incognita.TransferBandits Finset

namespace Incognita.P002

variable {S : Finset ℝ}

/-- `d_𝓕` is symmetric (any `𝓕`). -/
private lemma ipm_comm (𝓕 : Set (S → ℝ)) (q q' : S → ℝ) : ipm 𝓕 q q' = ipm 𝓕 q' q := by
  refine iSup_congr fun f ↦ ?_
  rw [← abs_neg, ← sum_neg_distrib]
  exact congrArg _ (sum_congr rfl fun y _ ↦ by ring)

/-- If `a - b = c (q - q')` pointwise with `c ≥ 0`, then `d(a, b) = c d(q, q')`. -/
private lemma ipm_eq_mul_of_sub_eq (𝓕 : Set (S → ℝ)) {a b q q' : S → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, a y - b y = c * (q y - q' y)) : ipm 𝓕 a b = c * ipm 𝓕 q q' := by
  simp only [ipm]
  rw [Real.mul_iSup_of_nonneg hc]
  refine iSup_congr fun f ↦ ?_
  rw [← abs_of_nonneg hc, ← abs_mul, mul_sum]
  exact congrArg _ (sum_congr rfl fun y _ ↦ by rw [h]; ring)

/-- [INC-P002, lem:ipm (a)] `d_𝓕` is a pseudometric on `𝒫_S`: symmetric, zero on the
diagonal, and satisfies the triangle inequality. `S ⊆ [0,1]`, `|S| ≥ 2` and `q, q', r ∈ 𝒫_S` are not
used. -/
theorem ipm_pseudometric
    {S : Finset ℝ} (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {q q' r : S → ℝ} (_hq : q ∈ probVecs S) (_hq' : q' ∈ probVecs S) (_hr : r ∈ probVecs S) :
    ipm 𝓕 q q' = ipm 𝓕 q' q ∧ ipm 𝓕 q q = 0 ∧ ipm 𝓕 q r ≤ ipm 𝓕 q q' + ipm 𝓕 q' r :=
  ⟨ipm_comm 𝓕 q q', ipm_self 𝓕 q, ipm_triangle h𝓕 q q' r⟩

/-- [INC-P002, lem:ipm (b)] Joint convexity of `d_𝓕`, the identity for mixtures with a
common law `r`, and its particular case `d((1-τ)q + τr, q) = τ d(r, q)`. `S ⊆ [0,1]`, `|S| ≥ 2`
and the laws being probability vectors are not used. -/
theorem ipm_convex
    {S : Finset ℝ} (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {q q' r r' : S → ℝ} (_hq : q ∈ probVecs S) (_hq' : q' ∈ probVecs S) (_hr : r ∈ probVecs S)
    (_hr' : r' ∈ probVecs S) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ipm 𝓕 ((1 - τ) • q + τ • r) ((1 - τ) • q' + τ • r') ≤
        (1 - τ) * ipm 𝓕 q q' + τ * ipm 𝓕 r r' ∧
      ipm 𝓕 ((1 - τ) • q + τ • r) ((1 - τ) • q' + τ • r) = (1 - τ) * ipm 𝓕 q q' ∧
      ipm 𝓕 ((1 - τ) • q + τ • r) q = τ * ipm 𝓕 r q := by
  have : Nonempty 𝓕 := h𝓕.1.to_subtype
  have h1τ : 0 ≤ 1 - τ := sub_nonneg.2 hτ.2
  refine ⟨ciSup_le fun f ↦ ?_, ipm_mix_eq h𝓕 q q' r hτ.2,
    ipm_eq_mul_of_sub_eq 𝓕 hτ.1 fun y ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have hsplit : ∑ y, (f : S → ℝ) y * (((1 - τ) • q + τ • r : S → ℝ) y -
      ((1 - τ) • q' + τ • r' : S → ℝ) y) = (1 - τ) * ∑ y, (f : S → ℝ) y * (q y - q' y) +
        τ * ∑ y, (f : S → ℝ) y * (r y - r' y) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h1τ, abs_of_nonneg hτ.1]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_ipm h𝓕.2 q q') f) h1τ)
    (mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_ipm h𝓕.2 r r') f) hτ.1)

/-- `d_𝓕 ≤ TV` for a test class. -/
private lemma ipm_le_ipm_tvClass {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) (q q' : S → ℝ) :
    ipm 𝓕 q q' ≤ ipm (tvClass S) q q' :=
  ipm_mono (fun f hf ↦ h𝓕.2 f hf) h𝓕.1 (fun _ hf ↦ hf) q q'

/-- [INC-P002, lem:ipm (c)] `TV(q, q') = ∑_y (q(y) - q'(y))_+` equals `d_TV(q, q')` and is
the maximum of `∑_y f(y)(q(y) - q'(y))` over `f : S → [0,1]`; `d ≤ TV ≤ 1`; and
`|m(q) - m(q')| ≤ TV(q, q')`. `|S| ≥ 2` is not used. -/
theorem ipm_tv
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {q q' : S → ℝ} (hq : q ∈ probVecs S) (hq' : q' ∈ probVecs S) :
    ipm (tvClass S) q q' = ∑ y, max (q y - q' y) 0 ∧
      IsGreatest {s | ∃ f ∈ tvClass S, s = ∑ y, f y * (q y - q' y)}
        (∑ y, max (q y - q' y) 0) ∧
      ipm 𝓕 q q' ≤ ∑ y, max (q y - q' y) 0 ∧ ∑ y, max (q y - q' y) 0 ≤ 1 ∧
      |vecMean q - vecMean q'| ≤ ∑ y, max (q y - q' y) 0 := by
  have hTV := ipm_tvClass (S := S) (q := q) (q' := q') (by rw [hq.2, hq'.2])
  refine ⟨hTV, ⟨?_, ?_⟩, hTV ▸ ipm_le_ipm_tvClass h𝓕 q q',
    hTV ▸ ipm_le_one tvClass_isTestClass hq hq', hTV ▸ hasMeanProperty_tvClass hS q hq q' hq'⟩
  · -- the indicator of `{q > q'}` attains the maximum
    refine ⟨fun y ↦ if 0 < q y - q' y then 1 else 0, fun y ↦ by dsimp only; split_ifs <;> simp, ?_⟩
    refine sum_congr rfl fun y _ ↦ ?_
    dsimp only
    split_ifs with h
    · rw [one_mul, max_eq_left h.le]
    · rw [zero_mul, max_eq_right (not_lt.mp h)]
  · rintro _ ⟨f, hf, rfl⟩
    have : Nonempty (tvClass S) := tvClass_isTestClass.1.to_subtype
    rw [← hTV]
    exact (le_abs_self _).trans (le_ciSup (bddAbove_ipm (fun _ hf ↦ hf) q q') ⟨f, hf⟩)

/-- [INC-P002, lem:ipm (d)] `|d(q, q') - d(r, r')| ≤ TV(q, r) + TV(q', r')` on `𝒫_S`, and
`d` is continuous on `𝒫_S²`. `S ⊆ [0,1]` and `|S| ≥ 2` are not used. -/
theorem ipm_continuous
    {S : Finset ℝ} (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕) :
    (∀ q ∈ probVecs S, ∀ q' ∈ probVecs S, ∀ r ∈ probVecs S, ∀ r' ∈ probVecs S,
      |ipm 𝓕 q q' - ipm 𝓕 r r'| ≤
        ∑ y, max (q y - r y) 0 + ∑ y, max (q' y - r' y) 0) ∧
      ContinuousOn (fun p : (S → ℝ) × (S → ℝ) ↦ ipm 𝓕 p.1 p.2) (probVecs S ×ˢ probVecs S) := by
  refine ⟨fun q hq q' hq' r hr r' hr' ↦ ?_, (continuous_ipm h𝓕).continuousOn⟩
  -- `d(a, b) ≤ TV(a, b)`, with `TV` symmetric
  have hTV : ∀ a ∈ probVecs S, ∀ b ∈ probVecs S,
      ipm 𝓕 a b ≤ ∑ y, max (a y - b y) 0 ∧ ipm 𝓕 b a ≤ ∑ y, max (a y - b y) 0 :=
    fun a ha b hb ↦ by
      rw [← ipm_tvClass (by rw [ha.2, hb.2])]
      exact ⟨ipm_le_ipm_tvClass h𝓕 a b, (ipm_le_ipm_tvClass h𝓕 b a).trans_eq (ipm_comm _ b a)⟩
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · linarith [ipm_triangle h𝓕 q r q', ipm_triangle h𝓕 r r' q', (hTV q hq r hr).1,
      (hTV q' hq' r' hr').2]
  · linarith [ipm_triangle h𝓕 r q r', ipm_triangle h𝓕 q q' r', (hTV q hq r hr).2,
      (hTV q' hq' r' hr').1]

/-- Along an increasing enumeration `e` of `S`, the partial sum of `D` over `{z ≤ e k}` is the sum
of `D(e j)` over `j ≤ k` (the index `j` read in `ℕ`, capped at `M`). -/
private lemma sum_filter_le_eq_sum_range {M : ℕ} (e : Fin (M + 1) → S)
    (he : StrictMono fun i ↦ (e i : ℝ)) (he' : Function.Surjective e) (D : S → ℝ)
    (k : Fin (M + 1)) :
    ∑ z ∈ univ.filter (fun z : S ↦ (z : ℝ) ≤ e k), D z =
      ∑ j ∈ range (k + 1), D (e ⟨min j M, by omega⟩) := by
  have hinj : Function.Injective e := fun i j h ↦ he.injective (congrArg Subtype.val h)
  set E := Equiv.ofBijective e ⟨hinj, he'⟩
  have hE : ∀ i, E i = e i := fun _ ↦ rfl
  have hk := k.isLt
  symm
  refine sum_bij' (fun j _ ↦ e ⟨min j M, by omega⟩) (fun z _ ↦ ((E.symm z : Fin (M + 1)) : ℕ))
    (fun j hj ↦ ?_) (fun z hz ↦ ?_) (fun j hj ↦ ?_) (fun z _ ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_range] at hj
    rw [mem_filter, he.le_iff_le, Fin.le_def]
    exact ⟨mem_univ _, by simp only; omega⟩
  · rw [mem_filter, ← E.apply_symm_apply z, hE, he.le_iff_le, Fin.le_def] at hz
    rw [mem_range]
    omega
  · rw [mem_range] at hj
    rw [← hE, E.symm_apply_apply]
    simp only
    omega
  · exact (congrArg e (Fin.ext (min_eq_left (Nat.lt_succ_iff.mp (E.symm z).isLt)))).trans
      (E.apply_symm_apply z)

/-- [INC-P002, lem:ipm-order, Abel identity] For an increasing enumeration `y_0 < ⋯ < y_M`
of `S`, `∑_y f(y)(q(y) - q'(y)) = ∑_{i<M} (f(y_i) - f(y_{i+1}))(F_q(y_i) - F_{q'}(y_i))`. Abel
summation (Mathlib's `Finset.sum_range_by_parts'`), with `∑_y (q(y) - q'(y)) = 0`; `S ⊆ [0,1]` and
`|S| ≥ 2` are not used. -/
theorem ipm_order_abel
    {S : Finset ℝ} (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    {M : ℕ} (e : Fin (M + 1) → S) (he : StrictMono fun i ↦ (e i : ℝ))
    (he' : Function.Surjective e)
    (f : S → ℝ) {q q' : S → ℝ} (hq : q ∈ probVecs S) (hq' : q' ∈ probVecs S) :
    ∑ y, f y * (q y - q' y) =
      ∑ i : Fin M, (f (e i.castSucc) - f (e i.succ)) *
        (∑ z ∈ Finset.univ.filter (fun z : S ↦ (z : ℝ) ≤ e i.castSucc), q z -
          ∑ z ∈ Finset.univ.filter (fun z : S ↦ (z : ℝ) ≤ e i.castSucc), q' z) := by
  have hinj : Function.Injective e := fun i j h ↦ he.injective (congrArg Subtype.val h)
  set E := Equiv.ofBijective e ⟨hinj, he'⟩
  -- the enumerated values, extended to `ℕ`
  set e' : ℕ → S := fun j ↦ e ⟨min j M, by omega⟩
  have he'i : ∀ i : Fin (M + 1), e' i = E i :=
    fun i ↦ congrArg e (Fin.ext (min_eq_left (Nat.lt_succ_iff.mp i.isLt)))
  have hsum : ∀ h : S → ℝ, ∑ y, h y = ∑ j ∈ range (M + 1), h (e' j) := fun h ↦ by
    rw [← E.sum_comp, ← Fin.sum_univ_eq_sum_range (fun j ↦ h (e' j))]
    exact sum_congr rfl fun i _ ↦ by rw [he'i]
  have hD0 : ∑ j ∈ range (M + 1), (q (e' j) - q' (e' j)) = 0 := by
    rw [← hsum fun y ↦ q y - q' y, sum_sub_distrib, hq.2, hq'.2, sub_self]
  rw [hsum fun y ↦ f y * (q y - q' y)]
  have hbp := sum_range_by_parts' (fun j ↦ q (e' j) - q' (e' j)) (fun j ↦ f (e' j)) (M + 1)
  simp only [smul_eq_mul] at hbp
  rw [Finset.sum_congr rfl fun j _ ↦ mul_comm (f (e' j)) _, hbp, hD0, zero_mul, zero_sub,
    Nat.add_sub_cancel, ← sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_sub_distrib, sum_filter_le_eq_sum_range e he he' (fun z ↦ q z - q' z) i.castSucc]
  have h1 : e' i = e i.castSucc := congrArg e (Fin.ext (by simp only [Fin.val_castSucc]; omega))
  have h2 : e' (i + 1) = e i.succ := congrArg e (Fin.ext (by simp only [Fin.val_succ]; omega))
  rw [h1, h2, Fin.val_castSucc]
  ring

/-- [INC-P002, lem:ipm-order, order] `|m(q) - m(q')| ≤ W₁(q, q') ≤ KS(q, q') ≤ TV(q, q')`
on `𝒫_S²`, and the four examples have the mean property. `|S| ≥ 2` is not used. -/
theorem ipm_order
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card) :
    (∀ q ∈ probVecs S, ∀ q' ∈ probVecs S,
      |vecMean q - vecMean q'| ≤ ipm (w1Class S) q q' ∧
        ipm (w1Class S) q q' ≤ ipm (ksClass S) q q' ∧
        ipm (ksClass S) q q' ≤ ipm (tvClass S) q q') ∧
      HasMeanProperty (tvClass S) ∧ HasMeanProperty (ksClass S) ∧
      HasMeanProperty (w1Class S) ∧ HasMeanProperty (meanClass S) :=
  ⟨fun q _ q' _ ↦ ⟨abs_vecMean_sub_le_ipm_w1Class hS q q', ipm_w1Class_le_ipm_ksClass hS ‹_› ‹_›,
      ipm_ksClass_le_ipm_tvClass q q'⟩,
    hasMeanProperty_tvClass hS,
    fun q hq q' hq' ↦ (abs_vecMean_sub_le_ipm_w1Class hS q q').trans
      (ipm_w1Class_le_ipm_ksClass hS hq hq'),
    fun q _ q' _ ↦ abs_vecMean_sub_le_ipm_w1Class hS q q',
    hasMeanProperty_meanClass⟩

end Incognita.P002
