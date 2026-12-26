/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.SubGrid

/-! # P014, `lem:subgrid`: properties of the sub-grid

The steps are on the ranks in `g` of the kept ends (`Grid.keptRank`, `Grid.keptStep`).

* `skipWidth_mono`: the length `φ` is non-decreasing.
* `farRank_le_of_isCritical`, `keptStep_le_of_isCritical`: no critical end is skipped, Steps 1 and 2
  of the paper's proof.
* `t_keptStep_le`: the claim (ii), Step 3.
* `subgrid_properties`: Lemma `lem:subgrid`, the frozen statement. -/

@[expose] public section

open Filter Incognita.BatchedBandits

namespace Incognita.P014

section Steps

variable {K : ℕ} {g : Grid K} {θ : ℕ → ℝ}

lemma one_le_sInf_half {t : ℕ} (ht : 1 ≤ t) : 1 ≤ sInf {ℓ | t ≤ 2 * g.t ℓ} := by
  by_contra h
  have h1 : t ≤ 2 * g.t (sInf {ℓ | t ≤ 2 * g.t ℓ}) :=
    Nat.sInf_mem (s := {ℓ | t ≤ 2 * g.t ℓ})
      ⟨t, by have := g.le_t t; simp only [Set.mem_ofPred_eq]; omega⟩
  rw [show sInf {ℓ | t ≤ 2 * g.t ℓ} = 0 by omega, g.t_zero] at h1
  omega

lemma skipWidth_nonneg (hθ : g.IsWindow θ) {t : ℕ} (ht : 1 ≤ t) : 0 ≤ g.skipWidth θ t :=
  mul_nonneg (div_nonneg (Real.log_natCast_nonneg t) (by norm_num))
    (le_min (Real.log_natCast_nonneg t) (hθ.pos _ (one_le_sInf_half ht)).le)

/-- "The function `φ` is non-decreasing" [INC-P014, after Definition `def:subgrid`]. -/
lemma skipWidth_mono (hθ : g.IsWindow θ) {t t' : ℕ} (ht : 1 ≤ t) (h : t ≤ t') :
    g.skipWidth θ t ≤ g.skipWidth θ t' := by
  have h1 : Real.log t ≤ Real.log t' :=
    Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast h)
  have h2 : sInf {ℓ | t ≤ 2 * g.t ℓ} ≤ sInf {ℓ | t' ≤ 2 * g.t ℓ} := by
    have h3 : t' ≤ 2 * g.t (sInf {ℓ | t' ≤ 2 * g.t ℓ}) :=
      Nat.sInf_mem (s := {ℓ | t' ≤ 2 * g.t ℓ})
        ⟨t', by have := g.le_t t'; simp only [Set.mem_ofPred_eq]; omega⟩
    exact Nat.sInf_le (h.trans h3)
  have h4 := hθ.monotoneOn (one_le_sInf_half ht) (one_le_sInf_half (ht.trans h)) h2
  exact mul_le_mul (div_le_div_of_nonneg_right h1 (by norm_num)) (min_le_min h1 h4)
    (le_min (Real.log_natCast_nonneg t) (hθ.pos _ (one_le_sInf_half ht)).le)
    (div_nonneg (Real.log_natCast_nonneg t') (by norm_num))

lemma farRank_le {m j : ℕ} (hj : m < j) (h : (g.t m : ℝ) + g.skipWidth θ (g.t m) ≤ g.t j) :
    g.farRank θ m ≤ j :=
  Nat.sInf_le ⟨hj, h⟩

/-- [INC-P014, Lemma `lem:subgrid`, Step 2] The next kept end is at most every critical end from `u`
on. -/
lemma keptStep_le_of_isCritical {m j : ℕ} (hj : g.IsCritical θ j) (h : g.farRank θ m ≤ j) :
    g.keptStep θ m ≤ j := by
  unfold Grid.keptStep
  split_ifs
  exacts [Nat.sInf_le ⟨h, hj⟩, h]

/-- [INC-P014, Lemma `lem:subgrid`, Step 1] Every critical end after the kept end `t̃_k`, `k ≥ 2`,
is at least the end `u` of the next step. -/
lemma farRank_le_of_isCritical (hθ : g.IsWindow θ) {m j : ℕ} (hj : g.IsCritical θ j)
    (h : g.keptStep θ m < j) : g.farRank θ (g.keptStep θ m) ≤ j := by
  by_cases hcrit : g.IsCritical θ (g.keptStep θ m)
  · exact (farRank_le (Nat.lt_succ_self _) hcrit.2).trans h
  have hpos : 1 ≤ g.t (g.keptStep θ m) := by
    have := (g.farRank_spec θ m).1.trans_le (g.farRank_le_keptStep θ m)
    have := g.two_le_t (ℓ := g.keptStep θ m) (by omega)
    omega
  have hφ := skipWidth_nonneg hθ hpos
  refine farRank_le h ?_
  -- the end `t̃_k` was the end `u` of the previous step
  unfold Grid.keptStep at h hcrit hφ ⊢
  split_ifs at h hcrit hφ ⊢ with hif
  · exact absurd (Nat.sInf_mem (s := {j | g.farRank θ m ≤ j ∧ g.IsCritical θ j}) hif.1).2 hcrit
  · have h1 := lt_of_not_ge fun h' ↦ hif ⟨⟨j, h.le, hj⟩, h'⟩
    have h2 : g.criticalRank θ (g.farRank θ m) ≤ j := Nat.sInf_le ⟨h.le, hj⟩
    linarith [g.t_le_t h2]

/-- [INC-P014, Lemma `lem:subgrid`(ii)] If no critical end is skipped after `t_m`, the next kept end
is at most `t_{m+1} + 4 φ`, `φ` being taken at the next kept end. -/
lemma t_keptStep_le (hθ : g.IsWindow θ) {m : ℕ} (hm : 1 ≤ m)
    (hskip : ∀ j, g.IsCritical θ j → m < j → g.keptStep θ m ≤ j) :
    (g.t (g.keptStep θ m) : ℝ) ≤
      g.t (m + 1) + 4 * g.skipWidth θ (g.t (g.keptStep θ m)) := by
  have hu := g.farRank_spec θ m
  have huv := g.farRank_le_keptStep θ m
  have hφ {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ g.keptStep θ m) :
      g.skipWidth θ (g.t j) ≤ g.skipWidth θ (g.t (g.keptStep θ m)) :=
    skipWidth_mono hθ (by have := g.two_le_t hj; omega) (g.strictMono.monotone hj')
  have hpos (j : ℕ) (hj : 1 ≤ j) : 0 ≤ g.skipWidth θ (g.t j) :=
    skipWidth_nonneg hθ (by have := g.two_le_t hj; omega)
  have h1 : (g.t (g.keptStep θ m) : ℝ) ≤
      g.t (g.farRank θ m) + 2 * g.skipWidth θ (g.t (g.farRank θ m)) := by
    have := hpos (g.farRank θ m) (by omega)
    unfold Grid.keptStep
    split_ifs with h
    exacts [h.2, by linarith]
  have h2 := hφ (j := g.farRank θ m) (by omega) huv
  have h3 := hφ hm (by omega)
  have h4 := hpos m hm
  by_cases hcrit : g.IsCritical θ m
  · rw [show g.farRank θ m = m + 1 from
      le_antisymm (farRank_le m.lt_succ_self hcrit.2) hu.1] at h1 h2
    linarith
  -- the end `t_i` before `u` is not critical, and it is less than `t_m + φ(t_m)`, or it is `t_m`
  obtain ⟨i, hi⟩ : ∃ i, g.farRank θ m = i + 1 := ⟨g.farRank θ m - 1, by omega⟩
  have h5 : ¬ g.IsCritical θ i := fun h ↦ by
    rcases (show m ≤ i by omega).eq_or_lt with h' | h'
    · exact hcrit (h' ▸ h)
    · have := hskip i h h'
      omega
  have h6 : (g.t (i + 1) : ℝ) < g.t i + g.skipWidth θ (g.t i) :=
    lt_of_not_ge fun h ↦ h5 ⟨by omega, h⟩
  have h7 : (g.t i : ℝ) ≤ g.t m + g.skipWidth θ (g.t m) := by
    rcases (show m ≤ i by omega).eq_or_lt with h' | h'
    · rw [← h']
      linarith
    · refine le_of_not_ge fun h ↦ ?_
      have := farRank_le h' h
      omega
  have h8 := hφ (j := i) (by omega) (by omega)
  have h9 := g.t_le_t (Nat.le_succ m)
  rw [hi] at h1 h2
  linarith

end Steps

/-- **Properties of the sub-grid** [INC-P014, Lemma `lem:subgrid`]: the paper's proof. The bounded
ratios and `ϑ_ℓ → ∞` are not used. -/
@[nolint unusedArguments]
theorem subgrid_properties {K : ℕ} (g : Grid K)
    (_hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    {ϑ : ℕ → ℝ} (hϑ : g.IsWindow ϑ) (_hϑtop : Tendsto ϑ atTop atTop) :
    (∀ k, 2 ≤ k →
      (((g.subGrid ϑ).t k : ℝ) + g.skipWidth ϑ ((g.subGrid ϑ).t k) ≤ (g.subGrid ϑ).t (k + 1) ∧
        ∀ ℓ, g.IsCritical ϑ ℓ → ¬ ((g.subGrid ϑ).t k < g.t ℓ ∧ g.t ℓ < (g.subGrid ϑ).t (k + 1))) ∧
      ((g.subGrid ϑ).t (k + 1) : ℝ) - g.t (g.keptRank ϑ k + 1) ≤
        4 * g.skipWidth ϑ ((g.subGrid ϑ).t (k + 1))) ∧
    ∀ c > (1 : ℝ), ∀ᶠ k in atTop,
      Real.log ((g.subGrid ϑ).t (k + 1)) / Real.log (g.t (g.keptRank ϑ k + 1)) < c := by
  have hskip (k : ℕ) (hk : 2 ≤ k) (j : ℕ) (hj : g.IsCritical ϑ j) (h : g.keptRank ϑ k < j) :
      g.keptStep ϑ (g.keptRank ϑ k) ≤ j := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact keptStep_le_of_isCritical hj (farRank_le_of_isCritical hϑ hj h)
  have hstep (k : ℕ) (hk : 2 ≤ k) :
      (g.subGrid ϑ).t (k + 1) = g.t (g.keptStep ϑ (g.keptRank ϑ k)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rfl
  have hii (k : ℕ) (hk : 2 ≤ k) : ((g.subGrid ϑ).t (k + 1) : ℝ) ≤
      g.t (g.keptRank ϑ k + 1) + 4 * g.skipWidth ϑ ((g.subGrid ϑ).t (k + 1)) := by
    rw [hstep k hk]
    exact t_keptStep_le hϑ (by have := (g.keptRank_strictMono ϑ).id_le k; simp at this; omega)
      (hskip k hk)
  refine ⟨fun k hk ↦ ⟨⟨g.add_skipWidth_le ϑ (by omega), fun j hj h ↦ ?_⟩,
    sub_le_iff_le_add'.2 (hii k hk)⟩, fun c hc ↦ ?_⟩
  · have h1 : g.keptRank ϑ k < j := g.strictMono.lt_iff_lt.1 h.1
    have h2 := g.strictMono.monotone (hskip k hk j hj h1)
    have h3 := h.2
    rw [hstep k hk] at h3
    omega
  · -- `4 φ(t̃_{k+1}) ≤ 4 (log t̃_{k+1})² ≤ t̃_{k+1} / 2`
    have h1 : Tendsto (fun k ↦ ((g.subGrid ϑ).t (k + 1) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        ((g.subGrid ϑ).strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
    have h2 := h1.eventually ((Real.isLittleO_pow_log_id_atTop (n := 2)).def
      (show (0 : ℝ) < 1 / 8 by norm_num))
    have h3 := (g.tendsto_logEnd_atTop.comp ((tendsto_add_atTop_nat 1).comp
      (g.keptRank_strictMono ϑ).tendsto_atTop)).eventually_gt_atTop (Real.log 2 / (c - 1))
    filter_upwards [h2, h3, eventually_ge_atTop 2] with k h4 h5 h6
    have hs : (0 : ℝ) < (g.subGrid ϑ).t (k + 1) := (g.subGrid ϑ).t_pos (by omega)
    have ht : (0 : ℝ) < g.t (g.keptRank ϑ k + 1) := g.t_pos (by omega)
    rw [Real.norm_of_nonneg (by positivity), id_eq, Real.norm_of_nonneg hs.le] at h4
    have h7 := g.skipWidth_le ϑ ((g.subGrid ϑ).t (k + 1))
    have h8 := Real.log_le_log hs (show ((g.subGrid ϑ).t (k + 1) : ℝ) ≤
      2 * g.t (g.keptRank ϑ k + 1) by linarith [hii k h6])
    rw [Real.log_mul two_ne_zero ht.ne'] at h8
    simp only [Function.comp_apply, Grid.logEnd] at h5
    rw [div_lt_iff₀ (sub_pos.2 hc)] at h5
    have h9 : 0 < Real.log (g.t (g.keptRank ϑ k + 1)) := g.logEnd_pos (by omega)
    rw [div_lt_iff₀ h9]
    linarith

end Incognita.P014
