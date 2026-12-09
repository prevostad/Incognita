/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftTilt

/-! # Likelihood-ratio order and `W₁` between two projections of one law

The tools of [INC-P002, prop:w1]: two laws `P`, `P'` on `S` in likelihood-ratio order
(`P(y') P'(y) ≤ P(y) P'(y')` for `y' ≤ y`, [INC-P002, lem:lr]) satisfy
`∑_y g(y) (P - P')(y) ≥ 0` for every nondecreasing `g`, so their `W₁` distance is their mean gap;
and the two KL projections of one law `ρ`, at the levels `μ` and `μ - L`, are in this order (proof
of [INC-P002, prop:w1], Step 1).

## Main statements

* `sum_mul_sub_nonneg_of_lr`: likelihood-ratio order gives `∑_y g(y) (P - P')(y) ≥ 0` for
  nondecreasing `g` (by symmetrising the double sum `∑_{y,y'} P(y) P'(y') (g(y) - g(y'))`; this
  replaces the distribution functions of [INC-P002, lem:lr] and the Abel summation of
  [INC-P002, lem:ipm-order]).
* `ipm_w1Class_le_of_lr`: then `W₁(P, P') ≤ m(P) - m(P')`.
* `apply_mul_apply_le_of_isKLProj`: the projections `Q` of `ρ` at `μ` and `Q'` of `ρ` at `μ - L`
  are in likelihood-ratio order.
-/

@[expose] public section

open scoped ENNReal

namespace Incognita.TransferBandits

variable {S : Finset ℝ}

/-- **Likelihood-ratio order gives stochastic order**: if `P(y') P'(y) ≤ P(y) P'(y')` for all
`y' ≤ y` in `S`, then `∑_y g(y) (P(y) - P'(y)) ≥ 0` for every nondecreasing `g`. Twice the sum is
`∑_{y,y'} (P(y) P'(y') - P(y') P'(y)) (g(y) - g(y'))`, a sum of nonnegative terms. -/
lemma sum_mul_sub_nonneg_of_lr {P P' : S → ℝ} (hP : P ∈ probVecs S) (hP' : P' ∈ probVecs S)
    (hlr : ∀ y y' : S, (y' : ℝ) ≤ y → P y' * P' y ≤ P y * P' y') {g : S → ℝ}
    (hg : ∀ y y' : S, (y' : ℝ) ≤ y → g y' ≤ g y) :
    0 ≤ ∑ y, g y * (P y - P' y) := by
  have key : ∀ y y' : S, 0 ≤ (P y * P' y' - P y' * P' y) * (g y - g y') := fun y y' ↦ by
    rcases le_total (y' : ℝ) y with h | h
    · exact mul_nonneg (by linarith [hlr y y' h]) (by linarith [hg y y' h])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hlr y' y h]) (by linarith [hg y' y h])
  have e : ∀ y y' : S, (P y * P' y' - P y' * P' y) * (g y - g y') =
      g y * P y * P' y' - P y * (g y' * P' y') - g y * P' y * P y' + P' y * (g y' * P y') :=
    fun y y' ↦ by ring
  have hsum := Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) ↦
    Finset.sum_nonneg fun y' (_ : y' ∈ Finset.univ) ↦ key y y'
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hP.2, hP'.2] at hsum
  have e2 : ∑ y, g y * (P y - P' y) = ∑ y, g y * P y - ∑ y, g y * P' y := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [e2]
  linarith

/-- **`W₁` under likelihood-ratio order** (proof of [INC-P002, prop:w1], Step 2): if
`P(y') P'(y) ≤ P(y) P'(y')` for `y' ≤ y`, then `W₁(P, P') ≤ m(P) - m(P')`. For a `1`-Lipschitz `f`,
`y ↦ y - f(y)` and `y ↦ y + f(y)` are nondecreasing, so `sum_mul_sub_nonneg_of_lr` bounds
`± ∑_y f(y) (P - P')(y)` by `m(P) - m(P')`. -/
lemma ipm_w1Class_le_of_lr {P P' : S → ℝ} (hP : P ∈ probVecs S) (hP' : P' ∈ probVecs S)
    (hlr : ∀ y y' : S, (y' : ℝ) ≤ y → P y' * P' y ≤ P y * P' y') :
    ipm (w1Class S) P P' ≤ vecMean P - vecMean P' := by
  have : Nonempty (w1Class S) := w1Class_isTestClass.1.to_subtype
  refine ciSup_le fun f ↦ abs_le.2 ⟨?_, ?_⟩
  · have h := sum_mul_sub_nonneg_of_lr hP hP' hlr (g := fun y ↦ (y : ℝ) + (f : S → ℝ) y)
      fun y y' hyy ↦ by
        have := (abs_le.1 (f.property.2 y y')).1
        rw [abs_of_nonneg (sub_nonneg.2 hyy)] at this
        linarith
    have e : ∑ y : S, ((y : ℝ) + (f : S → ℝ) y) * (P y - P' y) =
        vecMean P - vecMean P' + ∑ y : S, (f : S → ℝ) y * (P y - P' y) := by
      simp only [vecMean, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    linarith
  · have h := sum_mul_sub_nonneg_of_lr hP hP' hlr (g := fun y ↦ (y : ℝ) - (f : S → ℝ) y)
      fun y y' hyy ↦ by
        have := (abs_le.1 (f.property.2 y y')).2
        rw [abs_of_nonneg (sub_nonneg.2 hyy)] at this
        linarith
    have e : ∑ y : S, ((y : ℝ) - (f : S → ℝ) y) * (P y - P' y) =
        vecMean P - vecMean P' - ∑ y : S, (f : S → ℝ) y * (P y - P' y) := by
      simp only [vecMean, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    linarith

/-- Cross multiplication: if `a wa = r₁`, `b wb = r₂`, `c wc = r₂`, `d wd = r₁` with `wa, wb > 0`,
`c, d ≥ 0` and `wc wd ≤ wa wb`, then `a b ≤ c d`. -/
private lemma mul_le_mul_of_mul_eq {a b c d r₁ r₂ wa wb wc wd : ℝ} (ha : a * wa = r₁)
    (hb : b * wb = r₂) (hc : c * wc = r₂) (hd : d * wd = r₁) (hwa : 0 < wa) (hwb : 0 < wb)
    (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) (hw : wc * wd ≤ wa * wb) : a * b ≤ c * d := by
  have e : a * b * (wa * wb) = c * d * (wc * wd) := by
    calc a * b * (wa * wb) = (a * wa) * (b * wb) := by ring
      _ = (d * wd) * (c * wc) := by rw [ha, hb, hc, hd]
      _ = c * d * (wc * wd) := by ring
  have hle : c * d * (wc * wd) ≤ c * d * (wa * wb) :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg hc0 hd0)
  by_contra hlt
  have := mul_lt_mul_of_pos_right (not_le.1 hlt) (mul_pos hwa hwb)
  linarith

/-- **The two projections of one law are in likelihood-ratio order** (proof of [INC-P002, prop:w1],
Step 1): on `S ⊆ [0,1]` with maximum `b ∈ S`, for `m(ρ) < μ < b` and `L > 0`, the projection `Q` of
`ρ` at `μ` and the projection `Q'` of `ρ` at `μ - L` satisfy `Q(y') Q'(y) ≤ Q(y) Q'(y')` for
`y' ≤ y`. Both are tilts, `Q (1 - t (y - μ)) = ρ` and `Q' (1 - t' (y - μ + L)) = ρ`
(`exists_mul_eq_of_isKLProj`; `t' = 0` and `Q' = ρ` when `m(ρ) ≥ μ - L`), and the cross product
of the weights changes sign with `t - t' (1 + t L)` (the paper's comparison of the poles
`z' ≥ z`). If `t' (1 + t L) ≤ t`, the order follows by cross multiplication, and at `x_max`, when
both weights vanish there, from `t Q = t' Q'` off `x_max` and the masses. Otherwise the order is
reversed, which forces `m(Q') ≥ m(Q) ≥ μ` against `m(Q') = μ - L`. -/
lemma apply_mul_apply_le_of_isKLProj (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) {b : ℝ}
    (hSb : ∀ y ∈ S, y ≤ b) {y₁ : S} (hy₁ : (y₁ : ℝ) = b) {ρ Q Q' : S → ℝ} (hρ : ρ ∈ probVecs S)
    {μ L : ℝ} (hL : 0 < L) (hρμ : vecMean ρ < μ) (hμb : μ < b) (hQ : IsKLProj ρ μ Q)
    (hQ' : IsKLProj ρ (μ - L) Q') :
    ∀ y y' : S, (y' : ℝ) ≤ y → Q y' * Q' y ≤ Q y * Q' y' := by
  obtain ⟨t, ht, htb, hQt⟩ := exists_mul_eq_of_isKLProj hS hSb hy₁ hρ hρμ hμb hQ
  have hQ'tilt : ∃ t', 0 ≤ t' ∧ t' * (b - (μ - L)) ≤ 1 ∧
      (∀ y : S, Q' y * (1 - t' * ((y : ℝ) - (μ - L))) = ρ y) ∧
      (0 < t' → vecMean Q' = μ - L) := by
    rcases le_or_gt (μ - L) (vecMean ρ) with h | h
    · refine ⟨0, le_rfl, by simp, fun y ↦ ?_, fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
      rw [eq_of_isKLProj hS hSb hy₁ hρ (by linarith) hQ' (isKLProj_self hρ h)]
      ring
    · obtain ⟨t', ht', ht'b, hQ't⟩ :=
        exists_mul_eq_of_isKLProj hS hSb hy₁ hρ h (by linarith) hQ'
      exact ⟨t', ht'.le, ht'b, hQ't, fun _ ↦ vecMean_eq_of_isKLProj hρ hQ' (vecKs_pos hS hρ h)
        (vecKs_ne_top hy₁ hρ (by linarith))⟩
  obtain ⟨t', ht', ht'b, hQ't, hm'⟩ := hQ'tilt
  have hQ0 := hQ.1.1
  have hQ'0 := hQ'.1.1
  have hw0 : ∀ y : S, 0 ≤ 1 - t * ((y : ℝ) - μ) := fun y ↦ by
    have := hSb y y.property; nlinarith
  have hw'0 : ∀ y : S, 0 ≤ 1 - t' * ((y : ℝ) - (μ - L)) := fun y ↦ by
    have := hSb y y.property; nlinarith
  have hwpos : ∀ y : S, (y : ℝ) < b → 0 < 1 - t * ((y : ℝ) - μ) := fun y hy ↦
    tilt_weight_pos ht.le htb (hSb y y.property) (Or.inl hy)
  have hw'pos : ∀ y : S, (y : ℝ) < b → 0 < 1 - t' * ((y : ℝ) - (μ - L)) := fun y hy ↦
    tilt_weight_pos ht' ht'b (hSb y y.property) (Or.inl hy)
  have hcross : ∀ y y' : S, (1 - t * ((y' : ℝ) - μ)) * (1 - t' * ((y : ℝ) - (μ - L))) -
      (1 - t * ((y : ℝ) - μ)) * (1 - t' * ((y' : ℝ) - (μ - L))) =
      ((y : ℝ) - y') * (t - t' * (1 + t * L)) := fun y y' ↦ by ring
  by_cases hC : t' * (1 + t * L) ≤ t
  · intro y y' hyy
    rcases hyy.eq_or_lt with heq | hlt
    · rw [Subtype.ext heq]
    have hy'b : (y' : ℝ) < b := hlt.trans_le (hSb y y.property)
    by_cases hw'y : 0 < 1 - t' * ((y : ℝ) - (μ - L))
    · by_cases hwy : 0 < 1 - t * ((y : ℝ) - μ)
      · have hpos := mul_nonneg (sub_nonneg.2 hyy) (sub_nonneg.2 hC)
        exact mul_le_mul_of_mul_eq (hQt y') (hQ't y) (hQt y) (hQ't y') (hwpos y' hy'b) hw'y
          (hQ0 y) (hQ'0 y') (by nlinarith [hcross y y'])
      · -- `w(y) = 0`: then `ρ(y) = 0` and `Q'(y) = 0`
        have hwy0 : 1 - t * ((y : ℝ) - μ) = 0 := le_antisymm (not_lt.1 hwy) (hw0 y)
        have hρy : ρ y = 0 := by rw [← hQt y, hwy0, mul_zero]
        have hQ'y : Q' y = 0 := by
          have h := hQ't y
          rw [hρy] at h
          exact (mul_eq_zero.1 h).resolve_right hw'y.ne'
        rw [hQ'y, mul_zero]
        exact mul_nonneg (hQ0 y) (hQ'0 y')
    · -- `w'(y) = 0`: `y = x_max`, both weights vanish there, and `t Q = t' Q'` off `x_max`
      have hw'y0 : 1 - t' * ((y : ℝ) - (μ - L)) = 0 := le_antisymm (not_lt.1 hw'y) (hw'0 y)
      have hyb : (y : ℝ) = b := by
        by_contra hne
        exact hw'y (hw'pos y (lt_of_le_of_ne (hSb y y.property) hne))
      rw [hyb] at hw'y0
      have hbL : 0 ≤ b - (μ - L) := by linarith
      have htb1 : t * (b - μ) = 1 := by
        have h1 : t' * (1 + t * L) * (b - (μ - L)) = 1 + t * L := by
          linear_combination (-(1 + t * L)) * hw'y0
        have h2 := mul_le_mul_of_nonneg_right hC hbL
        rw [h1] at h2
        exact le_antisymm htb (by linarith)
      have hprop : ∀ u : S, (u : ℝ) < b → t * Q u = t' * Q' u := fun u hu ↦ by
        have h1 := hQt u
        have h2 := hQ't u
        have e1 : 1 - t * ((u : ℝ) - μ) = t * (b - u) := by linear_combination (-1 : ℝ) * htb1
        have e2 : 1 - t' * ((u : ℝ) - (μ - L)) = t' * (b - u) := by linear_combination hw'y0
        rw [e1] at h1
        rw [e2] at h2
        have hbu : (b - u) ≠ 0 := (sub_pos.2 hu).ne'
        have h3 : (t * Q u) * (b - u) = (t' * Q' u) * (b - u) := by linear_combination h1 - h2
        exact mul_right_cancel₀ hbu h3
      have hmass : t * Q y - t' * Q' y = t - t' := by
        have hsQ := Finset.add_sum_erase Finset.univ Q (Finset.mem_univ y)
        have hsQ' := Finset.add_sum_erase Finset.univ Q' (Finset.mem_univ y)
        have herase : t * ∑ u ∈ Finset.univ.erase y, Q u =
            t' * ∑ u ∈ Finset.univ.erase y, Q' u := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u hu ↦ hprop u (lt_of_le_of_ne (hSb u u.property) fun h ↦
            Finset.ne_of_mem_erase hu (Subtype.ext (h.trans hyb.symm)))
        rw [hQ.1.2] at hsQ
        rw [hQ'.1.2] at hsQ'
        linear_combination t * hsQ - t' * hsQ' - herase
      have ht't : t' ≤ t := by nlinarith [mul_nonneg ht' (mul_nonneg ht.le hL.le)]
      have h1 : t' * Q' y ≤ t * Q y := by linarith
      have hpy' := hprop y' hy'b
      have h2 : t * (Q y' * Q' y) ≤ t * (Q y * Q' y') := by
        calc t * (Q y' * Q' y) = Q' y' * (t' * Q' y) := by
              rw [← mul_assoc, hpy']; ring
          _ ≤ Q' y' * (t * Q y) := mul_le_mul_of_nonneg_left h1 (hQ'0 y')
          _ = t * (Q y * Q' y') := by ring
      exact le_of_mul_le_mul_left h2 ht
  · -- `t < t' (1 + t L)`: the order is reversed, a contradiction
    exfalso
    have hC' : t < t' * (1 + t * L) := not_le.1 hC
    have ht'pos : 0 < t' := by
      rcases ht'.eq_or_lt with h | h
      · rw [← h, zero_mul] at hC'; exact absurd hC' (not_lt.2 ht.le)
      · exact h
    have hbL : 0 < b - (μ - L) := by linarith
    have hwb : t * (b - μ) < 1 := by
      nlinarith [mul_lt_mul_of_pos_right hC' hbL,
        mul_le_mul_of_nonneg_left ht'b (by positivity : (0 : ℝ) ≤ 1 + t * L)]
    have hwall : ∀ y : S, 0 < 1 - t * ((y : ℝ) - μ) := fun y ↦
      tilt_weight_pos ht.le htb (hSb y y.property) (Or.inr hwb)
    have hrev : ∀ y y' : S, (y' : ℝ) ≤ y → Q' y' * Q y ≤ Q' y * Q y' := by
      intro y y' hyy
      rcases hyy.eq_or_lt with heq | hlt
      · rw [Subtype.ext heq]
      have hy'b : (y' : ℝ) < b := hlt.trans_le (hSb y y.property)
      by_cases hw'y : 0 < 1 - t' * ((y : ℝ) - (μ - L))
      · have hpos := mul_nonneg (sub_nonneg.2 hyy) (sub_nonneg.2 hC'.le)
        exact mul_le_mul_of_mul_eq (hQ't y') (hQt y) (hQ't y) (hQt y') (hw'pos y' hy'b)
          (hwall y) (hQ'0 y) (hQ0 y') (by nlinarith [hcross y y'])
      · have hw'y0 : 1 - t' * ((y : ℝ) - (μ - L)) = 0 := le_antisymm (not_lt.1 hw'y) (hw'0 y)
        have hρy : ρ y = 0 := by rw [← hQ't y, hw'y0, mul_zero]
        have hQy : Q y = 0 := by
          have h := hQt y
          rw [hρy] at h
          exact (mul_eq_zero.1 h).resolve_right (hwall y).ne'
        rw [hQy, mul_zero]
        exact mul_nonneg (hQ'0 y) (hQ0 y')
    have hsum := sum_mul_sub_nonneg_of_lr hQ'.1 hQ.1 hrev (g := fun y ↦ (y : ℝ))
      fun _ _ h ↦ h
    have e : ∑ y : S, (y : ℝ) * (Q' y - Q y) = vecMean Q' - vecMean Q := by
      simp only [vecMean, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [e, hm' ht'pos] at hsum
    linarith [hQ.2.1]

end Incognita.TransferBandits
