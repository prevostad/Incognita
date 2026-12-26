/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.HorizonSees
public import Incognita.P014.Units

/-! # P014, proof of `thm:horizon`(ii), Steps 4 to 6: the plan of `Prepare_{Y,Z}`

On a grid `g` of `𝒢°_X`, let `r` be the grid of its ends `r_k` (`exists_longGrid_longEnd`), and let
`Z > X`.

* `eventually_logEnd_longGrid_le`: `log r_{k+1} ≤ Z log r_k`;
* `eventually_horizonTerm_mem`, `eventually_horizonTerm_le_mul`: `log r_{k+2} ≤ ψ°_k ≤ Z² log r_k`
  and `ψ°_k ≤ c log r_{k+2}` for every `c > max(1, Z² / Y)`;
* `eventually_horizonPlan_le`: such upper bounds pass from `ψ°_k` to the maximum `ψ_k`;
* `exists_planFits_horizon`: `(ψ, γ)` fits `r` from some rank. -/

@[expose] public section

open Filter Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P014

variable {K : ℕ} {g r : Grid K} {m : ℕ → ℕ} {X Y Z : ℝ}

/-- [INC-P014, proof of Theorem `thm:horizon`(ii), (`eq:ratioZ`)] `log r_{k+1} ≤ Z log r_k`. -/
lemma eventually_logEnd_longGrid_le (hg : g ∈ groupedGridClass K X) (hr : ∀ k, r.t k = g.t (m k))
    (hzero : Tendsto (fun k ↦ ((r.t (k + 1) : ℝ) - g.t (m k + 1)) / Real.log (g.t (m k + 1))) atTop
      (𝓝 0)) (hXZ : X < Z) : ∀ᶠ k in atTop, r.logEnd (k + 1) ≤ Z * r.logEnd k := by
  obtain ⟨b, hb1, hb2⟩ := exists_between hXZ
  have hratio : ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ b := by
    filter_upwards [eventually_lt_of_limsup_lt (hg.1.trans_lt (EReal.coe_lt_coe_iff.2 hb1))]
      with ℓ hℓ
    exact (EReal.coe_lt_coe_iff.1 hℓ).le
  obtain ⟨D, -, hD⟩ := eventually_log_end_le (r := r) (m := m)
    ⟨1, (hzero.eventually_le_const one_pos).mono fun k h ↦
      (div_le_iff₀ (g.logEnd_pos (by omega))).1 h⟩
  filter_upwards [hD, (strictMono_rank hr).tendsto_atTop.eventually
    (TwoAhead.eventually_logEnd_succ_le_mul hratio),
    (r.tendsto_logEnd_atTop.const_mul_atTop (sub_pos.2 hb2)).eventually_ge_atTop D] with k h1 h2 h3
  have h4 : g.logEnd (m k) = r.logEnd k := by rw [Grid.logEnd, Grid.logEnd, hr]
  rw [h4] at h2
  linarith

section Terms

variable (hr : ∀ k, 1 ≤ k → r.t k = g.longEnd k)
  (hZ : ∀ᶠ k in atTop, r.logEnd (k + 1) ≤ Z * r.logEnd k)

include hr

/-- The number `ψ°_k` in terms of the grid `r`. -/
lemma horizonTerm_cases {k : ℕ} (hk : 1 ≤ k) :
    g.horizonTerm Y Z k = r.logEnd (k + 2) ∨
      g.sightBound Y k < r.t (k + 2) ∧ (g.horizonTerm Y Z k = Z * r.logEnd (k + 1) ∨
        g.horizonTerm Y Z k = Z ^ 2 * r.logEnd k) := by
  have h1 : ¬ g.LongEndLE (k + 2) (g.sightBound Y k) → g.sightBound Y k < r.t (k + 2) := by
    intro h
    by_contra! h2
    refine h ⟨?_, by rwa [← hr _ (by omega)]⟩
    have := r.two_le_t (ℓ := k + 2) (by omega)
    rw [← hr _ (by omega)]
    omega
  unfold Grid.horizonTerm
  rw [← hr _ (show 1 ≤ k + 2 by omega), ← hr _ (show 1 ≤ k + 1 by omega), ← hr _ hk]
  split_ifs with h2 h3
  exacts [Or.inl rfl, Or.inr ⟨h1 h2, Or.inl rfl⟩, Or.inr ⟨h1 h2, Or.inr rfl⟩]

include hZ

/-- [INC-P014, proof of Theorem `thm:horizon`(ii), Step 4] `log r_{k+2} ≤ ψ°_k ≤ Z² log r_k`. -/
lemma eventually_horizonTerm_mem (hZ0 : 0 ≤ Z) : ∀ᶠ k in atTop,
    r.logEnd (k + 2) ≤ g.horizonTerm Y Z k ∧ g.horizonTerm Y Z k ≤ Z ^ 2 * r.logEnd k := by
  filter_upwards [hZ, (tendsto_add_atTop_nat 1).eventually hZ, eventually_ge_atTop 1]
    with k h1 h2 h3
  have h4 : Z * r.logEnd (k + 1) ≤ Z ^ 2 * r.logEnd k := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hZ0
  rcases horizonTerm_cases (Y := Y) (Z := Z) hr h3 with h | ⟨-, h | h⟩ <;> rw [h]
  exacts [⟨le_rfl, h2.trans h4⟩, ⟨h2, h4⟩, ⟨h2.trans h4, le_rfl⟩]

/-- [INC-P014, proof of Theorem `thm:horizon`(ii), Step 6] `ψ°_k ≤ (1 + o(1)) max(1, Z² / Y)
log r_{k+2}`: in the second and third cases, `r_{k+2} > T_k`. -/
lemma eventually_horizonTerm_le_mul (hZ0 : 0 ≤ Z) (hY : 0 < Y) {c : ℝ}
    (hc : max 1 (Z ^ 2 / Y) < c) : ∀ᶠ k in atTop, g.horizonTerm Y Z k ≤ c * r.logEnd (k + 2) := by
  have hc1 := (le_max_left _ _).trans_lt hc
  filter_upwards [eventually_horizonTerm_mem (Y := Y) hr hZ hZ0, eventually_ge_atTop 1,
    ((r.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 2)).const_mul_atTop
      (sub_pos.2 ((le_max_right _ _).trans_lt hc))).eventually_ge_atTop
        (Z ^ 2 / Y * ((Y + 1) * Real.log 2))] with k ⟨_, h1⟩ h2 h3
  rcases horizonTerm_cases (Y := Y) (Z := Z) hr h2 with h | ⟨h, -⟩
  · rw [h]
    exact le_mul_of_one_le_left (r.logEnd_nonneg _) hc1.le
  have h4 := r.t_pos h2
  have h5 : 0 < g.sightBound Y k := by
    rw [Grid.sightBound, ← hr k h2]
    positivity
  have h6 := Real.log_lt_log h5 h
  rw [Grid.sightBound, ← hr k h2, Real.log_mul (by norm_num) (by positivity),
    Real.log_rpow (by positivity), Real.log_div h4.ne' two_ne_zero, one_div, Real.log_inv] at h6
  simp only [Function.comp_apply] at h3
  have h7 : Y * r.logEnd k ≤ r.logEnd (k + 2) + (Y + 1) * Real.log 2 := by
    unfold Grid.logEnd
    linarith
  calc _ ≤ Z ^ 2 * r.logEnd k := h1
    _ = Z ^ 2 / Y * (Y * r.logEnd k) := by field_simp
    _ ≤ Z ^ 2 / Y * (r.logEnd (k + 2) + (Y + 1) * Real.log 2) :=
      mul_le_mul_of_nonneg_left h7 (by positivity)
    _ ≤ _ := by linarith

end Terms

/-- An upper bound of `ψ°_k` for large `k` by a sequence that increases to `+∞` is an upper bound of
the maximum `ψ_k` for large `k`. -/
lemma eventually_horizonPlan_le {L : ℕ → ℝ} (hL : Monotone L) (hL' : Tendsto L atTop atTop)
    (h : ∀ᶠ k in atTop, g.horizonTerm Y Z k ≤ L k) :
    ∀ᶠ k in atTop, g.horizonPlan Y Z k ≤ L k := by
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 h
  filter_upwards [hL'.eventually_ge_atTop (∑ i ∈ Finset.range i₀, |g.horizonTerm Y Z i|)] with k hk
  have h0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.range i₀) ↦ abs_nonneg (g.horizonTerm Y Z i)
  refine (Finset.fold_max_le _).2 ⟨h0.trans hk, fun i hi ↦ ?_⟩
  rcases Nat.lt_or_ge i i₀ with h1 | h1
  · exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun i ↦ |g.horizonTerm Y Z i|)
      (fun i _ ↦ abs_nonneg _) (Finset.mem_range.2 h1)).trans hk)
  · exact (hi₀ i h1).trans (hL (Finset.mem_Icc.1 hi).2)

/-- [INC-P014, proof of Theorem `thm:horizon`(ii), Step 4] The plan fits the grid `(r_k)` from some
rank on, no end is hurried from this rank on, and `ψ_k ≤ Z² log r_k` for large `k`. -/
lemma exists_planFits_horizon (hinf : {ℓ | g.IsLongEnd ℓ}.Infinite)
    (hr : ∀ k, 1 ≤ k → r.t k = g.longEnd k)
    (hlen : Tendsto (fun k ↦ ((r.t k : ℝ) - r.t (k - 1)) / Real.log (r.t k)) atTop atTop)
    (hZ0 : 0 < Z) (hZ : ∀ᶠ k in atTop, r.logEnd (k + 1) ≤ Z * r.logEnd k) :
    (∀ᶠ k in atTop, g.horizonPlan Y Z k ≤ Z ^ 2 * r.logEnd k) ∧
      ∀ᶠ k₀ in atTop, r.PlanFits (g.horizonPlan Y Z) g.horizonSpeed k₀ ∧
        ∀ k, k₀ ≤ k → r.logEnd (k + 2) ≤ g.horizonPlan Y Z k := by
  have hZ2 : 0 < Z ^ 2 := by positivity
  have hterm := eventually_horizonTerm_mem (Y := Y) hr hZ hZ0.le
  have hup : ∀ᶠ k in atTop, g.horizonPlan Y Z k ≤ Z ^ 2 * r.logEnd k :=
    eventually_horizonPlan_le (fun i j h ↦ mul_le_mul_of_nonneg_left (r.logEnd_monotone h) hZ2.le)
      (r.tendsto_logEnd_atTop.const_mul_atTop hZ2) (hterm.mono fun _ h ↦ h.2)
  have hγ : g.horizonSpeed = r.fullSpeed := funext fun k ↦ by
    rw [Grid.horizonSpeed, Grid.fullSpeed, hr _ (le_max_right _ _)]
  refine ⟨hup, ?_⟩
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 hterm
  filter_upwards [eventually_ge_atTop (max k₁ 1)] with k₀ hk₀
  have hlow (k : ℕ) (hk : k₀ ≤ k) : r.logEnd (k + 2) ≤ g.horizonPlan Y Z k :=
    (hk₁ k (by omega)).1.trans (g.horizonTerm_le_horizonPlan Y Z (by omega) le_rfl)
  exact ⟨⟨fun k hk ↦ (r.logEnd_monotone (Nat.le_succ _)).trans (hlow k hk),
    fun k _ ↦ (congrFun hγ k).le, tendsto_length_div_of_le hlen
      (g.isPlan_horizon hinf hZ0 Y).horizon_pos hup, hγ ▸ r.tendsto_fullSpeed⟩, hlow⟩

end Incognita.P014
