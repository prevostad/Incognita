/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftProj

/-! # The tilted form of the KL projection

The explicit form of the Kullback–Leibler projection of [INC-P002, lem:projection]: at a binding
level `m(ρ) < ℓ < x_max`, the projection `Q` of `ρ` is a tilt of `ρ`,
`Q(y) (1 - λ (y - ℓ)) = ρ(y)` for every `y ∈ S`, with `0 < λ ≤ 1/(x_max - ℓ)`. The identity holds on
the whole of `S`: it says `Q(y) = ρ(y)/(1 - λ(y - ℓ))` on `supp ρ`, `Q(y) = 0` off
`supp ρ ∪ {x_max}`, and, at `x_max`, that the atom `Q(x_max) > ρ(x_max) = 0` is only possible when
`λ = 1/(x_max - ℓ)`.

## Main statements

* `vecKL_le_of_mul_eq`: a law `T` with `T(y) (1 - λ (y - ℓ)) = ρ(y)` and `1 - λ (y - ℓ) ≥ 0` on `S`
  minimises `KL(ρ, ·)` on `{m(q) ≥ ℓ}` ([INC-P002, lem:projection], Step 2, from
  `log u ≤ u - 1`).
* `exists_mul_eq_of_isKLProj`: every KL projection at a binding level is such a tilt
  ([INC-P002, lem:projection], Steps 1–3: the construction by the intermediate value theorem,
  then uniqueness `eq_of_isKLProj`).
-/

@[expose] public section

open scoped ENNReal

namespace Incognita.TransferBandits

variable {S : Finset ℝ}

/-- **Optimality of a tilt** ([INC-P002, lem:projection], Step 2): if `T` is a law with
`T(y) (1 - λ (y - ℓ)) = ρ(y)` for every `y`, where `λ ≥ 0` and `1 - λ (y - ℓ) ≥ 0` on `S`, then
`KL(ρ, T) ≤ KL(ρ, q)` for every law `q` of mean at least `ℓ`: on `supp ρ`,
`ρ log (q/T) ≤ ρ (q/T - 1) = q (1 - λ (y - ℓ)) - ρ`, and the sum of the right side over `S` is
`-λ (m(q) - ℓ) ≤ 0`. -/
lemma vecKL_le_of_mul_eq {ρ T : S → ℝ} (hρ : ρ ∈ probVecs S) (hT : T ∈ probVecs S) {ℓ t : ℝ}
    (ht : 0 ≤ t) (hw : ∀ y : S, 0 ≤ 1 - t * ((y : ℝ) - ℓ))
    (hTw : ∀ y : S, T y * (1 - t * ((y : ℝ) - ℓ)) = ρ y) {q : S → ℝ} (hq : q ∈ probVecs S)
    (hqℓ : ℓ ≤ vecMean q) : vecKL ρ T ≤ vecKL ρ q := by
  have hTpos : ∀ y, 0 < ρ y → 0 < T y := fun y hy ↦ by
    rcases (hT.1 y).eq_or_lt with h | h
    · rw [← hTw y, ← h, zero_mul] at hy
      exact absurd hy (lt_irrefl 0)
    · exact h
  by_cases h2 : ∀ y, 0 < ρ y → 0 < q y
  swap
  · unfold vecKL
    rw [ite_eq_right h2]
    exact le_top
  unfold vecKL
  rw [ite_eq_left hTpos, ite_eq_left h2]
  refine ENNReal.ofReal_le_ofReal ?_
  -- termwise: `term_T ≤ term_q + q w - ρ`
  have hterm : ∀ y : S, (if 0 < ρ y then ρ y * Real.log (ρ y / T y) else 0) ≤
      (if 0 < ρ y then ρ y * Real.log (ρ y / q y) else 0) +
        (q y * (1 - t * ((y : ℝ) - ℓ)) - ρ y) := by
    intro y
    split_ifs with hy
    · have hTy := hTpos y hy
      have hqy := h2 y hy
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqy hTy)
      have e : Real.log (ρ y / T y) = Real.log (ρ y / q y) + Real.log (q y / T y) := by
        rw [Real.log_div hy.ne' hTy.ne', Real.log_div hy.ne' hqy.ne',
          Real.log_div hqy.ne' hTy.ne']
        ring
      have e2 : ρ y * (q y / T y - 1) = q y * (1 - t * ((y : ℝ) - ℓ)) - ρ y := by
        rw [← hTw y]
        field_simp
      rw [e, mul_add]
      nlinarith [mul_le_mul_of_nonneg_left hlog hy.le]
    · have hρ0 : ρ y = 0 := le_antisymm (not_lt.1 hy) (hρ.1 y)
      rw [hρ0, sub_zero, zero_add]
      exact mul_nonneg (hq.1 y) (hw y)
  have hsum : ∑ y : S, (q y * (1 - t * ((y : ℝ) - ℓ)) - ρ y) = -(t * (vecMean q - ℓ)) := by
    have e : ∀ y : S, q y * (1 - t * ((y : ℝ) - ℓ)) - ρ y =
        q y - ρ y - t * (q y * y) + t * ℓ * q y := fun y ↦ by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hq.2,
      hρ.2, vecMean]
    ring
  calc (∑ y, if 0 < ρ y then ρ y * Real.log (ρ y / T y) else 0)
      ≤ ∑ y : S, ((if 0 < ρ y then ρ y * Real.log (ρ y / q y) else 0) +
        (q y * (1 - t * ((y : ℝ) - ℓ)) - ρ y)) := Finset.sum_le_sum fun y _ ↦ hterm y
    _ = (∑ y, if 0 < ρ y then ρ y * Real.log (ρ y / q y) else 0) - t * (vecMean q - ℓ) := by
      rw [Finset.sum_add_distrib, hsum]; ring
    _ ≤ _ := by nlinarith

/-- The weight `1 - t (y - ℓ)` of the tilt is positive at `y ≤ b` when `0 ≤ t`, `t (b - ℓ) ≤ 1`,
and either `y < b` or `t (b - ℓ) < 1`. -/
lemma tilt_weight_pos {b ℓ t y : ℝ} (ht : 0 ≤ t) (htb : t * (b - ℓ) ≤ 1) (hyb : y ≤ b)
    (h : y < b ∨ t * (b - ℓ) < 1) : 0 < 1 - t * (y - ℓ) := by
  rcases h with h | h
  · rcases ht.eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · nlinarith
  · nlinarith

/-- [INC-P002, lem:projection], Step 1, from a root: let `h(t) = ∑_y ρ(y) (y - ℓ)/(1 - t (y - ℓ))`.
If `t > 0`, `t (b - ℓ) ≤ 1`, the weights `1 - t (y - ℓ)` are positive on `supp ρ`, `h(t) ≤ 0`, and
`h(t) = 0` or `t (b - ℓ) = 1`, then `ρ(y)/(1 - t (y - ℓ))`, completed by the atom `-t h(t)` at
`x_max = b`, is a law `T` of mean `ℓ` with `T(y) (1 - t (y - ℓ)) = ρ(y)` for every `y`. -/
private lemma exists_mul_eq_of_root {b : ℝ} (hSb : ∀ y ∈ S, y ≤ b) {y₁ : S}
    (hy₁ : (y₁ : ℝ) = b) {ρ : S → ℝ} (hρ : ρ ∈ probVecs S) {ℓ t : ℝ} (ht : 0 < t)
    (htb : t * (b - ℓ) ≤ 1) (hpos : ∀ y : S, 0 < ρ y → 0 < 1 - t * ((y : ℝ) - ℓ))
    (hh : ∑ y : S, ρ y * ((y : ℝ) - ℓ) / (1 - t * ((y : ℝ) - ℓ)) ≤ 0)
    (hh' : ∑ y : S, ρ y * ((y : ℝ) - ℓ) / (1 - t * ((y : ℝ) - ℓ)) = 0 ∨ t * (b - ℓ) = 1) :
    ∃ T ∈ probVecs S, vecMean T = ℓ ∧ ∀ y : S, T y * (1 - t * ((y : ℝ) - ℓ)) = ρ y := by
  classical
  set w : S → ℝ := fun y ↦ 1 - t * ((y : ℝ) - ℓ) with hw_def
  set H := ∑ y : S, ρ y * ((y : ℝ) - ℓ) / w y with hH
  set T : S → ℝ := fun y ↦ ρ y / w y + if y = y₁ then -(t * H) else 0 with hT_def
  have hw0 : ∀ y : S, 0 ≤ w y := fun y ↦ by
    have := hSb y y.property
    simp only [w]; nlinarith
  have hzero : ∀ y : S, ρ y = 0 ∨ w y ≠ 0 := fun y ↦ by
    rcases (hρ.1 y).eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (hpos y h).ne'
  have hdiv : ∀ y : S, ρ y / w y * w y = ρ y := fun y ↦ by
    rcases hzero y with h | h
    · rw [h, zero_div, zero_mul]
    · exact div_mul_cancel₀ _ h
  have hsplit : ∀ y : S, ρ y / w y = ρ y + t * (ρ y * ((y : ℝ) - ℓ) / w y) := fun y ↦ by
    rcases hzero y with h | h
    · simp [h]
    · field_simp
      simp only [w]; ring
  have hmass : ∑ y, T y = 1 := by
    simp only [T, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsplit,
      ← Finset.mul_sum, hρ.2]
    rw [← hH]; ring
  have hcent : ∑ y : S, T y * ((y : ℝ) - ℓ) = 0 := by
    have e : ∀ y : S, T y * ((y : ℝ) - ℓ) = ρ y * ((y : ℝ) - ℓ) / w y +
        if y = y₁ then -(t * H) * (b - ℓ) else 0 := fun y ↦ by
      simp only [T, add_mul, div_mul_eq_mul_div, ite_mul, zero_mul]
      congr 1
      split_ifs with h
      · rw [h, hy₁]
      · rfl
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← hH]
    rcases hh' with h | h
    · rw [h]; ring
    · linear_combination (-H) * h
  have hTmem : T ∈ probVecs S := by
    refine ⟨fun y ↦ ?_, hmass⟩
    refine add_nonneg (div_nonneg (hρ.1 y) (hw0 y)) ?_
    split_ifs
    · nlinarith
    · exact le_rfl
  refine ⟨T, hTmem, ?_, fun y ↦ ?_⟩
  · have e : vecMean T = ∑ y : S, T y * ((y : ℝ) - ℓ) + ℓ * ∑ y, T y := by
      simp only [vecMean, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [e, hcent, hmass]; ring
  · change (ρ y / w y + if y = y₁ then -(t * H) else 0) * w y = ρ y
    split_ifs with h
    · rw [add_mul, hdiv]
      have hw1 : w y = 1 - t * (b - ℓ) := by simp only [w, h, hy₁]
      rcases hh' with h' | h'
      · rw [h']; ring
      · rw [hw1, h']; ring
    · rw [add_zero, hdiv]

/-- [INC-P002, lem:projection], Step 1: at a level `m(ρ) < ℓ < x_max = b` on `S ⊆ [0,1]`, there is
`t ∈ (0, 1/(b - ℓ)]` satisfying the hypotheses of `exists_mul_eq_of_root`. If `ρ(b) = 0`, by the
intermediate value theorem on `[0, 1/(b - ℓ)]` (or `t = 1/(b - ℓ)` if `h ≤ 0` there); if `ρ(b) > 0`,
on `[0, t₁]` with `1 - t₁ (b - ℓ) = ρ(b) (b - ℓ)/2`, where `h(t₁) ≥ 2 - 1 > 0`. -/
private lemma exists_tilt_root (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) {b : ℝ}
    (hSb : ∀ y ∈ S, y ≤ b) {y₁ : S} (hy₁ : (y₁ : ℝ) = b) {ρ : S → ℝ} (hρ : ρ ∈ probVecs S)
    {ℓ : ℝ} (hρℓ : vecMean ρ < ℓ) (hℓb : ℓ < b) :
    ∃ t, 0 < t ∧ t * (b - ℓ) ≤ 1 ∧ (∀ y : S, 0 < ρ y → 0 < 1 - t * ((y : ℝ) - ℓ)) ∧
      ∑ y : S, ρ y * ((y : ℝ) - ℓ) / (1 - t * ((y : ℝ) - ℓ)) ≤ 0 ∧
      (∑ y : S, ρ y * ((y : ℝ) - ℓ) / (1 - t * ((y : ℝ) - ℓ)) = 0 ∨ t * (b - ℓ) = 1) := by
  set h : ℝ → ℝ := fun t ↦ ∑ y : S, ρ y * ((y : ℝ) - ℓ) / (1 - t * ((y : ℝ) - ℓ)) with hh_def
  have hbℓ : 0 < b - ℓ := sub_pos.2 hℓb
  have hlt_b : ∀ y : S, y ≠ y₁ → (y : ℝ) < b := fun y hy ↦
    lt_of_le_of_ne (hSb y y.property) fun h ↦ hy (Subtype.ext (h.trans hy₁.symm))
  have h0 : h 0 < 0 := by
    have e : h 0 = vecMean ρ - ℓ := by
      simp only [h, zero_mul, sub_zero, div_one, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hρ.2, one_mul, vecMean]
    rw [e]; linarith
  -- continuity of `h` on `[0, t₁]` when the weights stay positive on `supp ρ`
  have hcont : ∀ t₁, (∀ y : S, 0 < ρ y → ∀ t ∈ Set.Icc 0 t₁, 0 < 1 - t * ((y : ℝ) - ℓ)) →
      ContinuousOn h (Set.Icc 0 t₁) := fun t₁ hpos ↦ by
    refine continuousOn_finsetSum _ fun y _ ↦ ?_
    rcases (hρ.1 y).eq_or_lt with h0 | h0
    · simp only [← h0, zero_mul, zero_div]
      exact continuousOn_const
    · exact continuousOn_const.div (by fun_prop) fun t ht ↦ (hpos y h0 t ht).ne'
  have hIVT : ∀ t₁, 0 ≤ t₁ → ContinuousOn h (Set.Icc 0 t₁) → 0 ≤ h t₁ →
      ∃ t ∈ Set.Icc 0 t₁, h t = 0 ∧ 0 < t := fun t₁ ht₁ hc hpos ↦ by
    obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc ht₁ hc ⟨h0.le, hpos⟩
    refine ⟨t, ht, hzero, lt_of_le_of_ne ht.1 fun h' ↦ ?_⟩
    rw [← h'] at hzero
    exact h0.ne hzero
  set tb := 1 / (b - ℓ) with htb_def
  have htb : tb * (b - ℓ) = 1 := by rw [htb_def]; field_simp
  have htb0 : 0 < tb := by positivity
  rcases (hρ.1 y₁).eq_or_lt with hρ1 | hρ1
  · -- `ρ(x_max) = 0`: work on `[0, 1/(b - ℓ)]`
    have hpos : ∀ y : S, 0 < ρ y → ∀ t ∈ Set.Icc 0 tb, 0 < 1 - t * ((y : ℝ) - ℓ) :=
      fun y hy t ht ↦ by
        have hne : y ≠ y₁ := fun h ↦ by rw [h, ← hρ1] at hy; exact lt_irrefl 0 hy
        exact tilt_weight_pos ht.1 (by nlinarith [ht.2]) (hSb y y.property) (Or.inl (hlt_b y hne))
    rcases le_or_gt (h tb) 0 with hle | hgt
    · exact ⟨tb, htb0, htb.le, fun y hy ↦ hpos y hy tb ⟨htb0.le, le_rfl⟩, hle, Or.inr htb⟩
    · obtain ⟨t, ht, hzero, ht0⟩ := hIVT tb htb0.le (hcont tb hpos) hgt.le
      exact ⟨t, ht0, by nlinarith [ht.2], fun y hy ↦ hpos y hy t ht, hzero.le, Or.inl hzero⟩
  · -- `ρ(x_max) > 0`: work on `[0, t₁]` with `1 - t₁ (b - ℓ) = ε = ρ(b) (b - ℓ)/2`
    have hρ1le : ρ y₁ ≤ 1 := by
      rw [← hρ.2]
      exact Finset.single_le_sum (fun y _ ↦ hρ.1 y) (Finset.mem_univ y₁)
    have hb1 : b ≤ 1 := hy₁ ▸ (hS y₁ y₁.property).2
    have hℓ0 : 0 ≤ ℓ := le_trans (vecMean_nonneg hS hρ) hρℓ.le
    set ε := ρ y₁ * (b - ℓ) / 2 with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 := by
      have : ρ y₁ * (b - ℓ) ≤ 1 := by nlinarith
      linarith
    set t₁ := tb * (1 - ε) with ht₁
    have ht₁b : t₁ * (b - ℓ) = 1 - ε := by
      rw [ht₁, mul_right_comm, htb, one_mul]
    have ht₁0 : 0 < t₁ := mul_pos htb0 (by linarith)
    have hpos : ∀ y : S, 0 < ρ y → ∀ t ∈ Set.Icc 0 t₁, 0 < 1 - t * ((y : ℝ) - ℓ) :=
      fun y _ t ht ↦ tilt_weight_pos ht.1 (by nlinarith [ht.2]) (hSb y y.property)
        (Or.inr (by nlinarith [ht.2]))
    have hterm : ∀ y : S, -ρ y ≤ ρ y * ((y : ℝ) - ℓ) / (1 - t₁ * ((y : ℝ) - ℓ)) := fun y ↦ by
      have hw :=
        tilt_weight_pos (ℓ := ℓ) ht₁0.le (by linarith) (hSb y y.property) (Or.inr (by linarith))
      rw [le_div_iff₀ hw]
      have hy0 := (hS y y.property).1
      rcases le_or_gt ℓ y with hy | hy
      · nlinarith [hρ.1 y]
      · nlinarith [mul_nonneg (hρ.1 y) (by linarith : (0 : ℝ) ≤ y - ℓ + 1),
          mul_nonneg (hρ.1 y) (mul_nonneg ht₁0.le (by linarith : (0 : ℝ) ≤ ℓ - y))]
    have hterm1 : ρ y₁ * ((y₁ : ℝ) - ℓ) / (1 - t₁ * ((y₁ : ℝ) - ℓ)) = 2 := by
      rw [hy₁, ht₁b, hε]
      field_simp
      ring
    have hht₁ : 0 < h t₁ := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun y : S ↦ ρ y * ((y : ℝ) - ℓ) / (1 - t₁ * ((y : ℝ) - ℓ))) (Finset.mem_univ y₁)
      have hρsplit := Finset.add_sum_erase Finset.univ ρ (Finset.mem_univ y₁)
      have hlow := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ.erase y₁) ↦ hterm y
      simp only [Finset.sum_neg_distrib] at hlow
      simp only [h, ← hsplit, hterm1]
      rw [hρ.2] at hρsplit
      linarith
    obtain ⟨t, ht, hzero, ht0⟩ := hIVT t₁ ht₁0.le (hcont t₁ hpos) hht₁.le
    exact ⟨t, ht0, by nlinarith [ht.2], fun y hy ↦ hpos y hy t ht, hzero.le, Or.inl hzero⟩

/-- **The tilted form of the KL projection** [INC-P002, lem:projection]: on `S ⊆ [0,1]` with
maximum `b ∈ S`, at a level `m(ρ) < ℓ < b`, every KL projection `Q` of `ρ` is a tilt of `ρ`: there
is `t ∈ (0, 1/(b - ℓ)]` with `Q(y) (1 - t (y - ℓ)) = ρ(y)` for every `y ∈ S`. The tilt built by
`exists_tilt_root` and `exists_mul_eq_of_root` is a projection (`vecKL_le_of_mul_eq`), hence equals
`Q` (`eq_of_isKLProj`). -/
lemma exists_mul_eq_of_isKLProj (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) {b : ℝ}
    (hSb : ∀ y ∈ S, y ≤ b) {y₁ : S} (hy₁ : (y₁ : ℝ) = b) {ρ Q : S → ℝ} (hρ : ρ ∈ probVecs S)
    {ℓ : ℝ} (hρℓ : vecMean ρ < ℓ) (hℓb : ℓ < b) (hQ : IsKLProj ρ ℓ Q) :
    ∃ t, 0 < t ∧ t * (b - ℓ) ≤ 1 ∧ ∀ y : S, Q y * (1 - t * ((y : ℝ) - ℓ)) = ρ y := by
  obtain ⟨t, ht, htb, hpos, hh, hh'⟩ := exists_tilt_root hS hSb hy₁ hρ hρℓ hℓb
  obtain ⟨T, hT, hTm, hTw⟩ := exists_mul_eq_of_root hSb hy₁ hρ ht htb hpos hh hh'
  have hw : ∀ y : S, 0 ≤ 1 - t * ((y : ℝ) - ℓ) := fun y ↦ by
    have := hSb y y.property
    nlinarith
  have hTproj : IsKLProj ρ ℓ T :=
    ⟨hT, hTm.ge, fun q hq hqℓ ↦ vecKL_le_of_mul_eq hρ hT ht.le hw hTw hq hqℓ⟩
  obtain rfl := eq_of_isKLProj hS hSb hy₁ hρ hℓb hQ hTproj
  exact ⟨t, ht, htb, hTw⟩

end Incognita.TransferBandits
