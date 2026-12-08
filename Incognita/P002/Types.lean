/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftRate
public import Incognita.TransferBandits.LawTransferSource
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-! # P002, lem:types: the method of types

Proof of [INC-P002, Lemma (lem:types)] (`types`), together with helper lemmas for `EReal.exp`
bounds and `tvRate` reused by `deviation` and `source_moment`.

## Main statements

* `ofReal_sq_div_two_le_tvRate`: Pinsker lower bound `θ² / 2 ≤ κ_q(θ)`, giving `κ_q(θ) > 0` for
  `θ > 0` without compactness.
* `measure_empVec_eq_le_ereal_exp`: `P(q̂_n = r) ≤ e^{-n KL(r, q)}` in `EReal.exp` form (extending
  `measure_empVec_eq_le` to `KL = ∞`).
* `measure_empVec_mem_le_ereal_exp`: union bound `P(q̂_n ∈ A) ≤ (n + 1)^|S| e^{-n K}` in
  `EReal.exp` form (extending `measure_empVec_mem_le` to `K = ∞`).
* `types`: [INC-P002, Lemma (lem:types)], parts (a), (b) and (c).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P002

variable {S : Finset ℝ}

/-- For a finite `x : ℝ≥0∞`, `EReal.exp (-x) = ENNReal.ofReal (Real.exp (-x.toReal))`. -/
lemma ereal_exp_neg_coe_ennreal_eq {x : ℝ≥0∞} (hx : x ≠ ∞) :
    EReal.exp (-(x : EReal)) = ENNReal.ofReal (Real.exp (-x.toReal)) := by
  have h1 : (x : EReal) = ((x.toReal : ℝ) : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hx]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [h1, ← EReal.coe_neg, EReal.exp_coe]

/-- Pinsker lower bound on the total-variation rate: `θ² / 2 ≤ κ_q(θ)` for `q ∈ 𝒫_S` and `θ ≥ 0`.
In particular `κ_q(θ) > 0` whenever `θ > 0` [INC-P002, lem:types (c)]. -/
lemma ofReal_sq_div_two_le_tvRate {q : S → ℝ} (hq : q ∈ probVecs S) {θ : ℝ} (hθ : 0 ≤ θ) :
    ENNReal.ofReal (θ ^ 2 / 2) ≤ tvRate q θ := by
  refine le_iInf₂ fun r hr ↦ ?_
  have hle : θ ≤ ∑ y, |r y - q y| := hr.2.trans (Finset.sum_le_sum fun y _ ↦
    max_le (le_abs_self _) (abs_nonneg _))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_sq_sum_abs_sub_div_two_le_vecKL hr.1 hq)
  gcongr

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {P : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- Method of types for one type in `EReal.exp` form [INC-P002, lem:types (b)], covering both
finite and infinite `KL(r, q)`. -/
lemma measure_empVec_eq_le_ereal_exp [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (hP : P (↑S : Set ℝ)ᶜ = 0) (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) (n : ℕ) {r : S → ℝ} (hr : r ∈ probVecs S) :
    μ {ω | empVec (fun y : S ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n = r} ≤
      EReal.exp (-(((n : ℝ≥0∞) * vecKL r (lawVec S P) : ℝ≥0∞) : EReal)) := by
  rcases eq_or_ne (vecKL r (lawVec S P)) ∞ with htop | hfin
  · have hzero : μ {ω | empVec (fun y : S ↦ ∑ j ∈ Finset.range n,
        if X j ω = (y : ℝ) then 1 else 0) n = r} = 0 := by
      refine measure_mono_null (t := {ω | ¬ ∀ j, ∃ y : S, X j ω = y ∧ 0 < lawVec S P y})
        (fun ω hω hall ↦ ?_) (ae_iff.1 (ae_forall_mem_lawVec_pos hP hX hlaw))
      have hne := vecKL_ne_top (r := r) (q := lawVec S P) fun y hy ↦
        pos_of_empVec_pos hall (hω ▸ hy)
      exact hne htop
    rw [hzero]
    exact bot_le
  · have hmul_fin : (n : ℝ≥0∞) * vecKL r (lawVec S P) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hfin
    rw [ereal_exp_neg_coe_ennreal_eq hmul_fin, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    exact measure_empVec_eq_le hP hX hlaw hind n hr (ENNReal.ofReal_toReal hfin).le

/-- Method of types union bound in `EReal.exp` form, covering both finite and infinite `K`. -/
lemma measure_empVec_mem_le_ereal_exp [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
    (hP : P (↑S : Set ℝ)ᶜ = 0) (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) {n : ℕ} (hn : 1 ≤ n) {A : Set (S → ℝ)} {K : ℝ≥0∞}
    (hA : ∀ r ∈ A, r ∈ probVecs S → K ≤ vecKL r (lawVec S P)) :
    μ {ω | empVec (fun y : S ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n ∈ A} ≤
      ((n : ℝ≥0∞) + 1) ^ S.card * EReal.exp (-(((n : ℝ≥0∞) * K : ℝ≥0∞) : EReal)) := by
  rcases eq_or_ne K ∞ with rfl | hfin
  · have hzero : μ {ω | empVec (fun y : S ↦ ∑ j ∈ Finset.range n,
        if X j ω = (y : ℝ) then 1 else 0) n ∈ A} = 0 := by
      refine measure_mono_null (t := {ω | ¬ ∀ j, ∃ y : S, X j ω = y ∧ 0 < lawVec S P y})
        (fun ω hω hall ↦ ?_) (ae_iff.1 (ae_forall_mem_lawVec_pos hP hX hlaw))
      have hmem : empVec (fun y : S ↦ ∑ j ∈ Finset.range n,
          if X j ω = (y : ℝ) then 1 else 0) n ∈ probVecs S :=
        empVec_mem_probVecs (Nat.pos_of_ne_zero (by omega)).ne'
          fun j ↦ (hall j).imp fun _ h ↦ h.1
      have hne := vecKL_ne_top (q := lawVec S P) fun y hy ↦ pos_of_empVec_pos (n := n) hall hy
      exact hne (top_unique (hA _ hω hmem))
    rw [hzero]
    exact bot_le
  · have hmul_fin : (n : ℝ≥0∞) * K ≠ ∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hfin
    rw [ereal_exp_neg_coe_ennreal_eq hmul_fin, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    exact measure_empVec_mem_le hP hX hlaw hind n fun r hrA hr ↦
      (ENNReal.ofReal_toReal hfin).le.trans (hA r hrA hr)

end

/-- [INC-P002, Lemma `lem:types`(a); Lemma `lem:types`(b); Lemma `lem:types`(c)] For `n ≥ 1` i.i.d.
draws from `q ∈ 𝒫_S`: (a) `q̂_n ∈ 𝒯_n` almost surely and `|𝒯_n| ≤ (n + 1)^|S|`; (b)
`P(q̂_n = r) ≤ e^{-n KL(r, q)}` for `r ∈ 𝒯_n`; (c) `κ_q(θ) > 0` and
`P(TV(q̂_n, q) ≥ θ) ≤ (n + 1)^|S| e^{-n κ_q(θ)}` for `θ > 0`.
`S ⊆ [0,1]` and `|S| ≥ 2` are not used. -/
theorem types
    {S : Finset ℝ} (_hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (_hS2 : 2 ≤ S.card)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : P (↑S : Set ℝ)ᶜ = 0)
    {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j)) (hlaw : ∀ j, μ.map (X j) = P)
    (hind : iIndepFun X μ) {n : ℕ} (hn : 1 ≤ n) :
    ((∀ᵐ ω ∂μ, empVec (fun y : S ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n ∈
        {r ∈ probVecs S | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k}) ∧
      {r ∈ probVecs S | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k}.Finite ∧
      {r ∈ probVecs S | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k}.ncard ≤ (n + 1) ^ S.card) ∧
    (∀ r ∈ {r ∈ probVecs S | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k},
      μ {ω | empVec (fun y : S ↦ ∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0) n = r} ≤
        EReal.exp (-(((n : ℝ≥0∞) * vecKL r (lawVec S P) : ℝ≥0∞) : EReal))) ∧
    ∀ θ : ℝ, 0 < θ → 0 < tvRate (lawVec S P) θ ∧
      μ {ω | θ ≤ ∑ y, max (empVec (fun y : S ↦ ∑ j ∈ Finset.range n,
          if X j ω = (y : ℝ) then 1 else 0) n y - lawVec S P y) 0} ≤
        ((n : ℝ≥0∞) + 1) ^ S.card *
          EReal.exp (-(((n : ℝ≥0∞) * tvRate (lawVec S P) θ : ℝ≥0∞) : EReal)) := by
  have hn0 : n ≠ 0 := by omega
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  set 𝒯 : Set (S → ℝ) := {r ∈ probVecs S | ∀ y, ∃ k : ℕ, (n : ℝ) * r y = k}
  set f : (S → Fin (n + 1)) → (S → ℝ) := fun c ↦ empVec (fun y ↦ (c y : ℕ)) n
  have hsub : 𝒯 ⊆ Set.range f := by
    intro r hr
    have hle1 : ∀ y : S, r y ≤ 1 := fun y ↦
      (Finset.single_le_sum (f := r) (fun z _ ↦ hr.1.1 z) (Finset.mem_univ y)).trans_eq hr.1.2
    have hfin : ∀ y : S, ∃ c : Fin (n + 1), (n : ℝ) * r y = (c : ℕ) := by
      intro y
      obtain ⟨k, hk⟩ := hr.2 y
      have hkn : k ≤ n := by
        have hkr : (k : ℝ) ≤ n := by
          rw [← hk]
          exact mul_le_of_le_one_right (Nat.cast_nonneg n) (hle1 y)
        exact_mod_cast hkr
      exact ⟨⟨k, Nat.lt_succ_of_le hkn⟩, hk⟩
    choose c hc using hfin
    refine ⟨c, funext fun y ↦ ?_⟩
    simp only [f, empVec, ← hc y, mul_div_cancel_left₀ _ hnr]
  have hfin_range : (Set.range f).Finite := Set.finite_range f
  have h𝒯_fin : 𝒯.Finite := hfin_range.subset hsub
  have h𝒯_card : 𝒯.ncard ≤ (n + 1) ^ S.card := by
    calc 𝒯.ncard ≤ (Set.range f).ncard := Set.ncard_le_ncard hsub hfin_range
      _ = (f '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (S → Fin (n + 1))).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = (n + 1) ^ S.card := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_coe]
  refine ⟨⟨?_, h𝒯_fin, h𝒯_card⟩, fun r hr ↦ measure_empVec_eq_le_ereal_exp hP hX hlaw hind n hr.1,
    fun θ hθ ↦ ⟨?_, ?_⟩⟩
  · filter_upwards [ae_forall_mem_lawVec_pos hP hX hlaw] with ω hω
    refine ⟨empVec_mem_probVecs hn0 fun j ↦ (hω j).imp fun _ h ↦ h.1, fun y ↦ ?_⟩
    refine ⟨∑ j ∈ Finset.range n, if X j ω = (y : ℝ) then 1 else 0, ?_⟩
    simp only [empVec, mul_div_cancel₀ _ hnr]
  · exact (ENNReal.ofReal_pos.2 (by positivity : 0 < θ ^ 2 / 2)).trans_le
      (ofReal_sq_div_two_le_tvRate (lawVec_mem_probVecs hP) hθ.le)
  · exact measure_empVec_mem_le_ereal_exp hP hX hlaw hind hn
      (A := {r | θ ≤ ∑ y, max (r y - lawVec S P y) 0}) (K := tvRate (lawVec S P) θ)
      fun r hrA hr ↦ biInf_le (fun r' ↦ vecKL r' (lawVec S P)) ⟨hr, hrA⟩

end Incognita.P002
