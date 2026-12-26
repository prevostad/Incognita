/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Plan
public import Incognita.P014.SubGridBounds
public import Incognita.P014.TwoAheadLimits

/-! # P014, `thm:allgrids`(ii): the plan on the sub-grid

Steps 1 and 2 of the paper's proof, on the grid only.

* `exists_logEnd_subGrid_succ_le`: the ratios of the sub-grid are bounded.
* `planFits_subGrid`: the plan `ψ_k = log t̃_{k+2}` with the full speed fits the sub-grid, Step 1.
* `eventually_logEnd_subGrid_le_windowLevel`: the window reaches the next kept end, Step 2. -/

@[expose] public section

open Filter Incognita.BatchedBandits

namespace Incognita.P014

variable {K : ℕ} {g : Grid K} {θ : ℕ → ℝ}

/-- [INC-P014, proof of Theorem `thm:allgrids`(ii), Step 1] The ratios of the sub-grid are
bounded. -/
lemma exists_logEnd_subGrid_succ_le (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hθ : g.IsWindow θ) (hθt : Tendsto θ atTop atTop) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ᶠ k in atTop,
      (g.subGrid θ).logEnd (k + 1) ≤ X * (g.subGrid θ).logEnd k := by
  obtain ⟨X, hX⟩ := hratio
  have hX1 : 1 ≤ X := by
    obtain ⟨ℓ, h⟩ := hX.exists
    exact (g.one_le_ratio ℓ).trans h
  refine ⟨2 * X, by linarith, ?_⟩
  filter_upwards [(g.keptRank_strictMono θ).tendsto_atTop.eventually
    (TwoAhead.eventually_logEnd_succ_le_mul hX),
    (subgrid_properties g ⟨X, hX⟩ hθ hθt).2 2 one_lt_two] with k h1 h2
  rw [div_lt_iff₀ (show 0 < Real.log (g.t (g.keptRank θ k + 1)) from
    g.logEnd_pos (by omega))] at h2
  refine h2.le.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 zero_le_two

/-- [INC-P014, proof of Theorem `thm:allgrids`(ii), Step 1] The plan `ψ_k = log t̃_{k+2}` with the
full speed fits the sub-grid from rank `1`: the batches are at least `φ(t̃_k)` long. -/
lemma planFits_subGrid (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (hθ : g.IsWindow θ) (hθt : Tendsto θ atTop atTop) :
    (g.subGrid θ).PlanFits (fun k ↦ Real.log ((g.subGrid θ).t (k + 2)))
      (g.subGrid θ).fullSpeed 1 := by
  refine Grid.planFits_two _ ((tendsto_add_atTop_iff_nat 1).1 ?_)
  obtain ⟨X, hX1, hX⟩ := exists_logEnd_subGrid_succ_le hratio hθ hθt
  set s := g.subGrid θ
  -- the rank in the definition of `φ(t̃_k)` tends to infinity
  have hrank : Tendsto (fun k ↦ sInf {ℓ | s.t k ≤ 2 * g.t ℓ}) atTop atTop := by
    refine tendsto_atTop.2 fun N ↦ ?_
    filter_upwards [s.strictMono.tendsto_atTop.eventually_gt_atTop (2 * g.t N)] with k hk
    have h1 : s.t k ≤ 2 * g.t (sInf {ℓ | s.t k ≤ 2 * g.t ℓ}) :=
      Nat.sInf_mem (s := {ℓ | s.t k ≤ 2 * g.t ℓ})
        ⟨s.t k, by have := g.le_t (s.t k); simp only [Set.mem_ofPred_eq]; omega⟩
    exact (g.strictMono.lt_iff_lt.1 (by omega)).le
  have hmin : Tendsto (fun k ↦ min (s.logEnd k) (θ (sInf {ℓ | s.t k ≤ 2 * g.t ℓ})) / (5 * X ^ 3))
      atTop atTop :=
    (tendsto_atTop.2 fun b ↦ by
      filter_upwards [s.tendsto_logEnd_atTop.eventually_ge_atTop b,
        (hθt.comp hrank).eventually_ge_atTop b] with k h1 h2
      exact le_min h1 h2).atTop_div_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ hmin
  filter_upwards [hX, (tendsto_add_atTop_nat 1).eventually hX,
    (tendsto_add_atTop_nat 2).eventually hX, eventually_ge_atTop 1] with k h1 h2 h3 h4
  have hL : 0 < s.logEnd k := s.logEnd_pos h4
  have h5 : s.logEnd (k + 3) ≤ X ^ 3 * s.logEnd k := by
    calc s.logEnd (k + 3) ≤ X * (X * (X * s.logEnd k)) := h3.trans (mul_le_mul_of_nonneg_left
          (h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))) (by linarith))
      _ = X ^ 3 * s.logEnd k := by ring
  have h6 : g.skipWidth θ (s.t k) ≤ (s.t (k + 1) : ℝ) - s.t k := by
    linarith [g.add_skipWidth_le θ h4]
  have h7 : 0 ≤ g.skipWidth θ (s.t k) :=
    skipWidth_nonneg hθ (by have := s.two_le_t h4; omega)
  rw [Nat.add_sub_cancel]
  calc _ = g.skipWidth θ (s.t k) / (X ^ 3 * s.logEnd k) := by
        unfold Grid.skipWidth
        change _ = s.logEnd k / 5 * min (s.logEnd k) _ / _
        field_simp
    _ ≤ g.skipWidth θ (s.t k) / s.logEnd (k + 3) :=
        div_le_div_of_nonneg_left h7 (s.logEnd_pos (by omega)) h5
    _ ≤ _ := div_le_div_of_nonneg_right h6 (s.logEnd_nonneg _)

/-- [INC-P014, proof of Theorem `thm:allgrids`(ii), Step 2, (`eq:reach`)] The window that follows an
end `t_ℓ` with `t̃_k ≤ t_ℓ < t̃_{k+1}` reaches `t̃_{k+1}`, so that `β_ℓ(ϑ) ≥ (1 - ε) log t̃_{k+2}`
for `k` large. -/
lemma eventually_logEnd_subGrid_le_windowLevel
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) (hθ : g.IsWindow θ)
    (hθt : Tendsto θ atTop atTop) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ k in atTop, ∀ ℓ, g.keptRank θ k ≤ ℓ → ℓ < g.keptRank θ (k + 1) →
      (1 - ε) * (g.subGrid θ).logEnd (k + 2) ≤ g.windowLevel θ ℓ := by
  obtain ⟨hprop, hlim⟩ := subgrid_properties g hratio hθ hθt
  set s := g.subGrid θ
  have hs : Tendsto (fun k ↦ (s.t (k + 1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (s.strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (hlim (1 / (1 - ε))
      ((one_lt_div (by linarith)).2 (by linarith))),
    hs.eventually ((Real.isLittleO_pow_log_id_atTop (n := 2)).def
      (show (0 : ℝ) < 1 / 8 by norm_num)),
    (s.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop (5 * Real.log 2),
    eventually_ge_atTop 2] with k h1 h2 h3 h4 ℓ hℓ hℓ'
  have hT : (0 : ℝ) < s.t (k + 1) := s.t_pos (by omega)
  have ht : (0 : ℝ) < g.t (ℓ + 1) := g.t_pos (by omega)
  rw [Real.norm_of_nonneg (by positivity), id_eq, Real.norm_of_nonneg hT.le] at h2
  have h5 : (s.t (k + 1) : ℝ) ≤ g.t (ℓ + 1) + 4 * g.skipWidth θ (s.t (k + 1)) := by
    have h6 := (hprop k h4).2
    have h7 := g.t_le_t (Nat.succ_le_succ hℓ)
    linarith
  -- `t̃_{k+1} ≤ 2 t_{ℓ+1}`
  have h6 : (s.t (k + 1) : ℝ) ≤ 2 * g.t (ℓ + 1) := by
    linarith [g.skipWidth_le θ (s.t (k + 1))]
  have h7 : s.logEnd (k + 1) ≤ 5 / 4 * Real.log (g.t (ℓ + 1)) := by
    have h8 := Real.log_le_log hT h6
    rw [Real.log_mul two_ne_zero ht.ne'] at h8
    simp only [Function.comp_apply] at h3
    change s.logEnd (k + 1) ≤ _ at h8
    linarith
  have h8 : g.skipWidth θ (s.t (k + 1)) ≤ s.logEnd (k + 1) / 5 * θ (ℓ + 1) := by
    refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_)
      (div_nonneg (s.logEnd_nonneg _) (by norm_num))
    exact hθ.monotoneOn (one_le_sInf_half (by have := s.two_le_t (ℓ := k + 1) (by omega); omega))
      (Set.mem_Ici.2 (by omega)) (Nat.sInf_le (by exact_mod_cast h6))
  have hθ0 := hθ.pos (ℓ + 1) (by omega)
  have h9 : g.keptRank θ (k + 1) ∈ g.windowRanks θ ℓ := by
    refine ⟨hℓ', h5.trans (add_le_add_right ?_ _)⟩
    have := mul_le_mul_of_nonneg_right h7 hθ0.le
    linarith
  rw [div_lt_iff₀ (show 0 < Real.log (g.t (g.keptRank θ (k + 1) + 1)) from
    g.logEnd_pos (by omega)), one_div, ← div_eq_inv_mul, lt_div_iff₀ (by linarith)] at h1
  refine le_trans ?_ (g.log_le_windowLevel h9)
  rw [mul_comm]
  exact h1.le

end Incognita.P014
