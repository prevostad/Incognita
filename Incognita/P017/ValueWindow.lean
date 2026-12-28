/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.ScalingExtend
public import Incognita.P017.ValueAttained

/-! # P017, `prop:value`(ii): the value of a window, from the known horizon to the anytime game

The proof of the frozen statement `Incognita.Statements.P017.value_window` [INC-P017, Proposition
`prop:value`(ii)], as in the paper. The equality `W_K^1 = V_K` and the monotonicity are checks of
the definitions (`windowValue_one`, `windowValue_anti`). For the limit, a minimiser for the window
`[(n + 1)⁻², 1]` is extended to `[0, ∞)` with the unit of time `n + 1` (Lemma `lem:scaling`(ii)): it
is then good on `[(n + 1)⁻¹, n + 1]`, and a limit point of these policies (Lemma `lem:scaling`(iv))
is good at all times.

## Main statements

* `riskAt_div_sqrt_rescaleHalfLine`: the ratio `r_t(Q, h) / √t` after a change of unit.
* `windowValue_le_anytimeValue`: `W_K^η ≤ W_K` for `η > 0`.
* `anytimeValue_le_of_windowValue_le`: a bound of all the `W_K^η`, `η > 0`, is a bound of `W_K`.
* `Incognita.P017.value_window` [INC-P017, Proposition `prop:value`(ii)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Window

variable {α : Type*} [Fintype α]

/-- The ratio of the risk to the square root of the time, after the change of unit `L > 0`:
`r_{Lu}(Q, h) / √(Lu) = r_u(Q^{[L]}, √L h) / √u`. -/
lemma riskAt_div_sqrt_rescaleHalfLine {L : ℝ≥0} (hL : 0 < L) (Q : Measure (OmegaHalfLine α))
    (h : α → ℝ) (u : I) :
    riskAt Q h (unitToHalfLine L u) / ENNReal.ofReal √(unitToHalfLine L u : ℝ≥0) =
      riskAt (rescaleHalfLine α L Q) (√(L : ℝ) • h) u / ENNReal.ofReal √(u : ℝ) := by
  have hs : 0 < √(L : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 hL)
  have hs' : ENNReal.ofReal √(L : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
  rw [riskAt_rescaleHalfLine hL, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, coe_unitToHalfLine,
    Real.sqrt_mul L.coe_nonneg, ENNReal.ofReal_mul hs.le, ENNReal.ofReal_inv_of_pos hs,
    div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hs') (Or.inl ENNReal.ofReal_ne_top)]
  change riskAt Q h (unitToHalfLine L u) * _ = _ * riskAt Q h (unitToHalfLine L u) * _
  ring

variable [DecidableEq α]

/-- `W_K^η ≤ W_K` for `η > 0`: the restriction to `[0, 1]` of a policy on `[0, ∞)` is admissible for
the window. -/
lemma windowValue_le_anytimeValue {η : ℝ} (hη : 0 < η) : windowValue α η ≤ anytimeValue α := by
  refine le_iInf₂ fun Q hQ ↦ iInf₂_le_of_le _ (isLimitPolicy_rescaleHalfLine hQ one_pos) ?_
  refine iSup₂_le fun u hu ↦ iSup_le fun h ↦ ?_
  have hpos : 0 < unitToHalfLine 1 u := by
    rw [← NNReal.coe_pos, coe_unitToHalfLine, NNReal.coe_one, one_mul]
    exact hη.trans_le hu
  have heq := riskAt_div_sqrt_rescaleHalfLine one_pos Q h u
  rw [NNReal.coe_one, Real.sqrt_one, one_smul] at heq
  rw [← heq]
  exact le_iSup₂_of_le (unitToHalfLine 1 u) hpos
    (le_iSup (fun h ↦ riskAt Q h (unitToHalfLine 1 u) /
      ENNReal.ofReal √(unitToHalfLine 1 u : ℝ≥0)) h)

/-- If `W_K^η ≤ V` for every `η > 0`, then `W_K ≤ V`. -/
lemma anytimeValue_le_of_windowValue_le [Nontrivial α] {V : ℝ≥0∞}
    (hV : ∀ η : ℝ, 0 < η → windowValue α η ≤ V) : anytimeValue α ≤ V := by
  have hpos : ∀ n : ℕ, (0 : ℝ≥0) < n + 1 := fun n ↦ by positivity
  -- a minimiser for the window `[(n + 1)⁻², 1]`, extended with the unit of time `n + 1`
  have hex : ∀ n : ℕ, ∃ Q' : Measure (OmegaHalfLine α), IsHalfLinePolicy α Q' ∧
      ∀ t : ℝ≥0, ((n + 1 : ℝ≥0) : ℝ)⁻¹ ≤ t → t ≤ n + 1 → ∀ h : α → ℝ,
        riskAt Q' h t / ENNReal.ofReal √(t : ℝ) ≤ V := fun n ↦ by
    have hn : (0 : ℝ) < ((n + 1 : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (hpos n)
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℝ≥0) : ℝ) := by
      push_cast
      linarith [n.cast_nonneg (α := ℝ)]
    have hη : 0 < (((n + 1 : ℝ≥0) : ℝ) ^ 2)⁻¹ := by positivity
    obtain ⟨Q, hQ, hQV⟩ := (value_attained (α := α)).2 _ ⟨hη, inv_le_one_of_one_le₀
      (one_le_pow₀ hn1)⟩
    obtain ⟨Q', hQ', hres⟩ := scaling_extend Q hQ (hpos n)
    refine ⟨Q', hQ', fun t ht htn h ↦ ?_⟩
    obtain ⟨u, rfl⟩ := exists_unitToHalfLine_eq (hpos n) htn
    have hu : (((n + 1 : ℝ≥0) : ℝ) ^ 2)⁻¹ ≤ u := by
      rw [coe_unitToHalfLine, inv_le_iff_one_le_mul₀ hn] at ht
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    rw [riskAt_div_sqrt_rescaleHalfLine (hpos n), hres]
    refine le_trans ?_ (hQV.trans_le (hV _ hη))
    exact le_iSup₂_of_le u hu
      (le_iSup (fun h ↦ riskAt Q h u / ENNReal.ofReal √(u : ℝ)) (√((n + 1 : ℝ≥0) : ℝ) • h))
  choose Qs hQs hbound using hex
  obtain ⟨φ, hφ, Q, hQ, hlim⟩ := scaling_compact Qs hQs
  refine iInf₂_le_of_le Q hQ (iSup₂_le fun t ht ↦ iSup_le fun h ↦ ?_)
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.2 ht
  refine le_of_tendsto (ENNReal.Tendsto.div_const (hlim t ht h)
    (Or.inr (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 ht')).ne')) ?_
  -- every time `t > 0` is in `[(n + 1)⁻¹, n + 1]` for `n` large
  obtain ⟨N, hN⟩ := exists_nat_ge (max t t⁻¹)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hle : max t t⁻¹ ≤ (φ n + 1 : ℝ≥0) := hN.trans
    ((Nat.cast_le.2 (hn.trans (hφ.id_le n))).trans (le_add_of_nonneg_right zero_le_one))
  refine hbound (φ n) t ?_ ((le_max_left _ _).trans hle) h
  exact inv_le_of_inv_le₀ ht' (NNReal.coe_le_coe.2 ((le_max_right _ _).trans hle))

end Window

/-- [INC-P017, Proposition `prop:value`(ii)] For every `K ≥ 2`, `W_K^1 = V_K`, the function
`η ↦ W_K^η` is nonincreasing on `(0, 1]`, and `lim_{η → 0} W_K^η = W_K`. -/
theorem value_window
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    Incognita.StochasticBandits.LimitGame.windowValue α 1 =
        Incognita.StochasticBandits.LimitGame.value α ∧
      AntitoneOn (Incognita.StochasticBandits.LimitGame.windowValue α) (Set.Ioc 0 1) ∧
      Filter.Tendsto (Incognita.StochasticBandits.LimitGame.windowValue α)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Incognita.StochasticBandits.LimitGame.anytimeValue α)) := by
  refine ⟨windowValue_one α, (windowValue_anti α).antitoneOn _, ?_⟩
  have hsup : sSup (windowValue α '' Set.Ioi 0) = anytimeValue α := by
    refine le_antisymm (sSup_le ?_) (anytimeValue_le_of_windowValue_le fun η hη ↦
      le_sSup ⟨η, hη, rfl⟩)
    rintro _ ⟨η, hη, rfl⟩
    exact windowValue_le_anytimeValue hη
  rw [← hsup]
  exact (windowValue_anti α).tendsto_nhdsGT 0

end Incognita.P017
