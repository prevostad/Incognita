/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitTvDual

/-! # P013: the integrand of the dual for total variation

[INC-P013, Theorem `thm:tv-dual`(a)]. The supremum `Φ_{x,c}(p, p'; A, v, η)` has three regimes.

With `a = x p`, `b = c p'` and `r = A + η g`, the objective is
`a log (r/x) + b log ((A + v - r)/c)`, and `r` ranges over the interval `[A, A + η] ∩ [0, A + v]`
(`tvDualIntegrand_eq`). The maximiser is the point of this interval closest to
`a (A + v)/(a + b)`: `A + η`, `A`, or this point itself, in the three regimes. Its optimality is
the inequality `log t ≤ t - 1` for each of the two logarithms (`mul_log_add_mul_log_le`), instead
of the monotonicity of the objective given by its derivative.
-/

@[expose] public section

open Incognita.TransferBandits

namespace Incognita.P013

variable {a b k k' r s r₀ s₀ : ℝ}

/-- `a log (r/k)` in `EReal` for `a, r > 0`: a real number. -/
lemma mul_log_ofReal_div (hk : 0 < k) (hr : 0 < r) :
    (a : EReal) * ENNReal.log (ENNReal.ofReal (r / k)) = ((a * Real.log (r / k) : ℝ) : EReal) := by
  rw [ENNReal.log_ofReal_of_pos (div_pos hr hk), EReal.coe_mul]

/-- `a log 0 = -∞` for `a > 0`. -/
lemma mul_log_ofReal_zero_div (ha : 0 < a) :
    (a : EReal) * ENNReal.log (ENNReal.ofReal (0 / k)) = ⊥ := by
  rw [zero_div, ENNReal.ofReal_zero, ENNReal.log_zero, EReal.coe_mul_bot_of_pos ha]

/-- `a log (r/k) ≤ a log (r₀/k) + a (r - r₀)/r₀`, from `log t ≤ t - 1`, with the values `-∞` at `0`.
At `r₀ = 0 < a`, it is asked that `r = 0`. -/
lemma mul_log_le (hk : 0 < k) (ha : 0 ≤ a) (hr : 0 ≤ r) (hr₀ : 0 ≤ r₀)
    (h0 : 0 < a → r₀ = 0 → r = 0) :
    (a : EReal) * ENNReal.log (ENNReal.ofReal (r / k)) ≤
      (a : EReal) * ENNReal.log (ENNReal.ofReal (r₀ / k)) +
        ((a * ((r - r₀) / r₀) : ℝ) : EReal) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  rcases hr.eq_or_lt with rfl | hr
  · rw [mul_log_ofReal_zero_div ha]
    exact bot_le
  have hr₀' : 0 < r₀ := lt_of_le_of_ne hr₀ fun h ↦ hr.ne' (h0 ha h.symm)
  rw [mul_log_ofReal_div hk hr, mul_log_ofReal_div hk hr₀', ← EReal.coe_add, EReal.coe_le_coe_iff,
    ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ ha.le
  have h := Real.log_le_sub_one_of_pos (div_pos hr hr₀')
  rw [Real.log_div hr.ne' hr₀'.ne'] at h
  rw [Real.log_div hr.ne' hk.ne', Real.log_div hr₀'.ne' hk.ne', sub_div, div_self hr₀'.ne']
  linarith

/-- [INC-P013, proof of Theorem `thm:tv-dual`, Step 1] A first-order condition for the maximality of
`a log (r₀/k) + b log (s₀/k')`. -/
lemma mul_log_add_mul_log_le (hk : 0 < k) (hk' : 0 < k') (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hr₀ : 0 ≤ r₀) (hs₀ : 0 ≤ s₀) (h0 : 0 < a → r₀ = 0 → r = 0)
    (h0' : 0 < b → s₀ = 0 → s = 0) (h : a * ((r - r₀) / r₀) + b * ((s - s₀) / s₀) ≤ 0) :
    (a : EReal) * ENNReal.log (ENNReal.ofReal (r / k)) +
        (b : EReal) * ENNReal.log (ENNReal.ofReal (s / k')) ≤
      (a : EReal) * ENNReal.log (ENNReal.ofReal (r₀ / k)) +
        (b : EReal) * ENNReal.log (ENNReal.ofReal (s₀ / k')) := by
  refine (add_le_add (mul_log_le hk ha hr hr₀ h0) (mul_log_le hk' hb hs hs₀ h0')).trans ?_
  rw [add_add_add_comm, ← EReal.coe_add]
  exact (add_le_add_right (EReal.coe_nonpos.2 h) _).trans_eq (add_zero _)

variable {x c p p' A v η : ℝ}

/-- [INC-P013, proof of Theorem `thm:tv-dual`, Step 1] The numbers `A + η g`, for the feasible `g`,
are those of the interval `[A, A + η] ∩ [0, A + v]`. -/
lemma exists_mem_tvDualFeasible (hA : A ≤ r) (hAη : r ≤ A + η) (hr : 0 ≤ r) (hAv : r ≤ A + v) :
    ∃ g ∈ tvDualFeasible A v η, A + η * g = r := by
  rcases (sub_nonneg.2 hA).eq_or_lt with h0 | h0
  · refine ⟨0, ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_⟩, ?_⟩ <;> linarith
  have hη : 0 < η := by linarith
  have hg : η * ((r - A) / η) = r - A := mul_div_cancel₀ _ hη.ne'
  refine ⟨(r - A) / η, ⟨⟨div_nonneg h0.le hη.le, (div_le_one hη).2 (by linarith)⟩, ?_, ?_⟩, ?_⟩ <;>
    rw [hg] <;> linarith

/-- [INC-P013, proof of Theorem `thm:tv-dual`, Step 1] The value of `Φ_{x,c}` from a maximiser `r₀`
on the interval `[A, A + η] ∩ [0, A + v]`. -/
lemma tvDualIntegrand_eq (hη : 0 ≤ η) (hA : A ≤ r₀) (hAη : r₀ ≤ A + η) (hr₀ : 0 ≤ r₀)
    (hAv : r₀ + s₀ = A + v) (hs₀ : 0 ≤ s₀)
    (hmax : ∀ r s, A ≤ r → r ≤ A + η → 0 ≤ r → 0 ≤ s → r + s = A + v →
      ((x * p : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (r / x)) +
          ((c * p' : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (s / c)) ≤
        ((x * p : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (r₀ / x)) +
          ((c * p' : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (s₀ / c))) :
    tvDualIntegrand x c p p' A v η =
      ((x * p : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (r₀ / x)) +
        ((c * p' : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (s₀ / c)) := by
  refine le_antisymm (iSup₂_le fun g hg ↦ hmax _ _ ?_ ?_ hg.2.1 hg.2.2 (by ring)) ?_
  · linarith [mul_nonneg hη hg.1.1]
  · linarith [mul_le_of_le_one_right hη hg.1.2]
  · obtain ⟨g, hg, hgr⟩ := exists_mem_tvDualFeasible hA hAη hr₀ (by linarith : r₀ ≤ A + v)
    have hgs : v - η * g = s₀ := by linarith
    refine le_of_eq_of_le ?_ (le_iSup₂ g hg)
    rw [hgr, hgs]

/-- [INC-P013, Theorem `thm:tv-dual`(a)] The three regimes of `Φ_{x,c}(p, p'; A, v, η)`. -/
theorem tv_dual_integrand {x c : ℝ} (hx : 0 < x) (hc : 0 < c) {p p' A v η : ℝ} (hp : 0 ≤ p)
    (hp' : 0 ≤ p') (hη : 0 ≤ η) (hv : 0 ≤ v) (hAη : 0 ≤ A + η) (hAv : 0 ≤ A + v) :
    (tvDualFeasible A v η).Nonempty ∧
    (η < v ∧ (A + η) * (c * p') < (v - η) * (x * p) →
      tvDualIntegrand x c p p' A v η =
        ((x * p : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ((A + η) / x)) +
          ((c * p' : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ((v - η) / c))) ∧
    (0 < A ∧ v * (x * p) < A * (c * p') →
      tvDualIntegrand x c p p' A v η =
        ((x * p : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (A / x)) +
          ((c * p' : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (v / c))) ∧
    (¬(η < v ∧ (A + η) * (c * p') < (v - η) * (x * p)) →
      ¬(0 < A ∧ v * (x * p) < A * (c * p')) →
      tvDualIntegrand x c p p' A v η =
        ((x * p : ℝ) : EReal) *
            ENNReal.log (ENNReal.ofReal (p * (A + v) / (x * p + c * p'))) +
          ((c * p' : ℝ) : EReal) *
            ENNReal.log (ENNReal.ofReal (p' * (A + v) / (x * p + c * p')))) := by
  have ha : 0 ≤ x * p := mul_nonneg hx.le hp
  have hb : 0 ≤ c * p' := mul_nonneg hc.le hp'
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun h1 h2 ↦ ?_⟩
  · obtain ⟨g, hg, -⟩ := exists_mem_tvDualFeasible (le_max_left A 0)
      (max_le (by linarith) hAη) (le_max_right A 0) (max_le (by linarith) hAv)
    exact ⟨g, hg⟩
  · -- the maximiser is `g = 1`
    have hs₀ : 0 < v - η := sub_pos.2 h1
    refine tvDualIntegrand_eq hη (by linarith) le_rfl hAη (by ring) hs₀.le
      fun r s _ hr2 hr hs hrs ↦ mul_log_add_mul_log_le hx hc ha hb hr hs hAη hs₀.le
        (fun _ h ↦ by linarith) (fun _ h ↦ absurd h hs₀.ne') ?_
    have hs' : s - (v - η) = A + η - r := by linarith
    rw [hs']
    rcases hAη.eq_or_lt with h0 | h0
    · have : r = 0 := by linarith
      simp [← h0, this]
    · have h3 : c * p' / (v - η) ≤ x * p / (A + η) := by
        rw [div_le_div_iff₀ hs₀ h0]
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 hr2)
      calc _ = c * p' / (v - η) * (A + η - r) - x * p / (A + η) * (A + η - r) := by ring
        _ ≤ 0 := sub_nonpos.2 h4
  · -- the maximiser is `g = 0`
    refine tvDualIntegrand_eq hη le_rfl (by linarith) h1.le rfl hv
      fun r s hr1 _ hr hs hrs ↦ mul_log_add_mul_log_le hx hc ha hb hr hs h1.le hv
        (fun _ h ↦ absurd h h1.ne') (fun _ h ↦ by linarith) ?_
    have hs' : s - v = -(r - A) := by linarith
    rw [hs']
    rcases hv.eq_or_lt with h0 | h0
    · have : r - A = 0 := by linarith
      simp [this]
    · have h3 : x * p / A ≤ c * p' / v := by
        rw [div_le_div_iff₀ h1 h0]
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 hr1)
      calc _ = x * p / A * (r - A) - c * p' / v * (r - A) := by ring
        _ ≤ 0 := sub_nonpos.2 h4
  · -- the maximiser is the critical point `r₀ = a (A + v)/(a + b)`
    set a := x * p with ha'
    set b := c * p' with hb'
    rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
    · -- `a = b = 0`: the objective is `0`
      have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      obtain ⟨g, hg, -⟩ := exists_mem_tvDualFeasible (le_max_left A 0)
        (max_le (by linarith) hAη) (le_max_right A 0) (max_le (by linarith) hAv)
      simp [tvDualIntegrand, ← ha', ← hb', ha0, hb0, biSup_const (⟨g, hg⟩ : Set.Nonempty _)]
    have hx' : p * (A + v) / (a + b) = a * (A + v) / (a + b) / x := by
      rw [ha']
      field_simp
    have hc' : p' * (A + v) / (a + b) = b * (A + v) / (a + b) / c := by
      rw [hb']
      field_simp
    rw [hx', hc']
    refine tvDualIntegrand_eq hη ?_ ?_ (by positivity) ?_ (by positivity)
      fun r s _ _ hr hs hrs ↦ mul_log_add_mul_log_le hx hc ha hb hr hs (by positivity)
        (by positivity) (fun ha0 h ↦ ?_) (fun hb0 h ↦ ?_) ?_
    · rw [le_div_iff₀ h0]
      rcases le_or_gt A 0 with hA | hA
      · nlinarith [mul_nonneg ha hAv]
      · have := not_lt.1 fun h ↦ h2 ⟨hA, h⟩
        linarith
    · rw [div_le_iff₀ h0]
      rcases le_or_gt v η with hvη | hvη
      · nlinarith [mul_nonneg hb hAη]
      · have := not_lt.1 fun h ↦ h1 ⟨hvη, h⟩
        linarith
    · field_simp
    · have : A + v = 0 := by
        rcases div_eq_zero_iff.1 h with h | h
        · exact (mul_eq_zero.1 h).resolve_left ha0.ne'
        · exact absurd h h0.ne'
      linarith
    · have : A + v = 0 := by
        rcases div_eq_zero_iff.1 h with h | h
        · exact (mul_eq_zero.1 h).resolve_left hb0.ne'
        · exact absurd h h0.ne'
      linarith
    · -- each term is at most `(a + b) r/(A + v) - a`, with equality when `a > 0`
      rcases hAv.eq_or_lt with hm | hm
      · simp [← hm]
      have key : ∀ {d t : ℝ}, 0 ≤ d → 0 ≤ t →
          d * ((t - d * (A + v) / (a + b)) / (d * (A + v) / (a + b))) ≤
            (a + b) * t / (A + v) - d := by
        intro d t hd ht
        rcases hd.eq_or_lt with rfl | hd
        · rw [zero_mul, sub_zero]
          positivity
        · refine le_of_eq ?_
          field_simp
      refine (add_le_add (key ha hr) (key hb hs)).trans_eq ?_
      have : (a + b) * r / (A + v) + (a + b) * s / (A + v) = a + b := by
        rw [← add_div, ← mul_add, hrs, mul_div_cancel_right₀ _ hm.ne']
      linarith

end Incognita.P013
