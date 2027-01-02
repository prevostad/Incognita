/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Upper limits of quotients of real functions, in `[0, ∞]`

* `limsup_ofReal_div_le`, a change of normalisation: from `limsup u / l ≤ C` and `limsup l / w ≤ κ`
  to `limsup u / w ≤ κ C`, for real functions, along a map `φ`.
* `isBigO_of_limsup_ofReal_div_lt_top`: if `limsup u / w < ∞`, then `u = O(w)`. -/

@[expose] public section

open Filter

open scoped ENNReal

namespace Incognita

/-- If `limsup u / l ≤ C` and `limsup (l ∘ φ) / w ≤ κ`, where `φ` tends to the first filter along
the second one and `0 < κ < ∞`, then `limsup (u ∘ φ) / w ≤ κ C`. Here `C` can be `∞`. -/
lemma limsup_ofReal_div_le {ι ι' : Type*} {F : Filter ι} {F' : Filter ι'} {u l : ι → ℝ}
    {w : ι' → ℝ} {φ : ι' → ι} (hφ : Tendsto φ F' F) {C : ℝ≥0∞} {κ : ℝ} (hκ : 0 < κ)
    (h : limsup (fun t ↦ ENNReal.ofReal (u t / l t)) F ≤ C) (hl : ∀ᶠ n in F', 0 < l (φ n))
    (hw : ∀ᶠ n in F', 0 < w n)
    (hlw : limsup (fun n ↦ ENNReal.ofReal (l (φ n) / w n)) F' ≤ ENNReal.ofReal κ) :
    limsup (fun n ↦ ENNReal.ofReal (u (φ n) / w n)) F' ≤ ENNReal.ofReal κ * C := by
  rcases eq_or_ne C ∞ with rfl | hC
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 hκ).ne']
    exact le_top
  have h1 : limsup (fun n ↦ ENNReal.ofReal (u (φ n) / l (φ n))) F' ≤ C :=
    (limsup_le_limsup_of_le (f := map φ F') hφ).trans h
  have h2 : (fun n ↦ ENNReal.ofReal (u (φ n) / w n)) =ᶠ[F']
      (fun n ↦ ENNReal.ofReal (l (φ n) / w n)) * fun n ↦ ENNReal.ofReal (u (φ n) / l (φ n)) := by
    filter_upwards [hl, hw] with n h3 h4
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [limsup_congr h2]
  exact (ENNReal.limsup_mul_le' (Or.inr (h1.trans_lt hC.lt_top).ne)
    (Or.inl (hlw.trans_lt ENNReal.ofReal_lt_top).ne)).trans (mul_le_mul' hlw h1)

/-- If `limsup u / w < ∞`, where `u ≥ 0` and `w > 0` eventually, then `u = O(w)`. -/
lemma isBigO_of_limsup_ofReal_div_lt_top {ι : Type*} {F : Filter ι} {u w : ι → ℝ}
    (hu : ∀ᶠ t in F, 0 ≤ u t) (hw : ∀ᶠ t in F, 0 < w t)
    (h : limsup (fun t ↦ ENNReal.ofReal (u t / w t)) F < ∞) : Asymptotics.IsBigO F u w := by
  obtain ⟨C, hC, hC'⟩ := exists_between h
  refine .of_bound C.toReal ?_
  filter_upwards [eventually_lt_of_limsup_lt hC, hu, hw] with t h1 h2 h3
  rw [Real.norm_of_nonneg h2, Real.norm_of_nonneg h3.le]
  exact ((div_lt_iff₀ h3).1 ((ENNReal.ofReal_lt_iff_lt_toReal (div_nonneg h2 h3.le)
    hC'.ne).1 h1)).le

end Incognita
