/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP
public import Incognita.BatchedBandits.HY.Ranks.XOne

/-! # P012, `lem:bsp-grid`: the ranks of the grid

`bsp_grid_ranks`: on a grid with ratio limit `x > 1`, every large rank `j` satisfies the conditions
(G1)–(G7) of [INC-P012, Lemma `lem:bsp-grid`], and `log t_j` grows at least geometrically from
there. The conditions are read on `L_j = log t_j → ∞`: `t_j = exp(L_j)` beats every polynomial of
`L_j` (`Incognita.BatchedBandits.eventually_mul_rpow_add_one_le_exp`) and `t_{j-1} ≤ t_j / 2`
(`Grid.eventually_two_mul_t_le`). -/

@[expose] public section

open Filter Topology Incognita.BatchedBandits

namespace Incognita.P012

variable {K : ℕ}

/-- [INC-P012, proof of Lemma `lem:bsp-grid`, Step 1] On a grid with ratio limit `x > 1`,
`t_j ≤ t_{j+1} / 2` for every large `j`: `L_{j+1} - L_j = (x_{j+1} - 1) L_j → ∞`. -/
lemma Grid.eventually_two_mul_t_le (g : Grid K) {x : ℝ} (hx : 1 < x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) :
    ∀ᶠ j in atTop, 2 * (g.t j : ℝ) ≤ g.t (j + 1) := by
  have h1 : Tendsto (fun j ↦ (g.ratio (j + 1) - 1) * g.logEnd j) atTop atTop :=
    Tendsto.pos_mul_atTop (sub_pos.mpr hx)
      ((hg.comp (tendsto_add_atTop_nat 1)).sub_const 1) g.tendsto_logEnd_atTop
  filter_upwards [h1.eventually_ge_atTop (Real.log 2), eventually_ge_atTop 1] with j hj hj1
  rw [← g.exp_logEnd hj1, ← g.exp_logEnd (hj1.trans j.le_succ), g.logEnd_succ_eq hj1]
  calc 2 * Real.exp (g.logEnd j) = Real.exp (Real.log 2 + g.logEnd j) := by
        rw [Real.exp_add, Real.exp_log two_pos]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- [INC-P012, Lemma `lem:bsp-grid`] Let `ε ∈ (0, 1)`, `x ∈ (1, ∞)`, a grid with ratio limit `x`,
and `r = (1 + x)/2 > 1`. There is `ℓ_0 ≥ 3` such that every `j ≥ ℓ_0` satisfies (G1)
`B_j ≥ 2K(K + U_j)`; (G2) `B_j ≥ K + U_{j+1}`; (G3) `r ≤ x_j ≤ 2x`; (G4)
`h_{j-1} ≥ (1 + ε/8) log t_{j+1}`; (G5) `log(t_j/2) ≥ (1 - ε/20) log t_j` and
`(log(t_j/2))^{3/4} ≥ (log t_j)^{3/4}/2`; (G6) `⌈(log t_j)^{3/4}⌉ ≤ U_j`; (G7)
`B_j (log t_j)^{-1/2} ≥ h_j`; and `log t_{j'} ≥ r^{j'-j} log t_j` for all `j' ≥ j ≥ ℓ_0`. -/
theorem bsp_grid_ranks {K : ℕ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Incognita.BatchedBandits.Grid K) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) {r : ℝ} (hr : r = (1 + x) / 2) :
    1 < r ∧ ∃ ℓ₀ : ℕ, 3 ≤ ℓ₀ ∧ ∀ j, ℓ₀ ≤ j →
      2 * K * (K + g.netSize 2 j) ≤ (g.t j : ℝ) - g.t (j - 1) ∧
      (K + g.netSize 2 (j + 1) : ℝ) ≤ (g.t j : ℝ) - g.t (j - 1) ∧
      (r ≤ g.ratio j ∧ g.ratio j ≤ 2 * x) ∧
      (1 + ε / 8) * Real.log (g.t (j + 1)) ≤ Incognita.BatchedBandits.BSP.threshold ε g (j - 1) ∧
      ((1 - ε / 20) * Real.log (g.t j) ≤ Real.log ((g.t j : ℝ) / 2) ∧
        1 / 2 * Real.log (g.t j) ^ (3 / 4 : ℝ) ≤ Real.log ((g.t j : ℝ) / 2) ^ (3 / 4 : ℝ)) ∧
      ⌈Real.log (g.t j) ^ (3 / 4 : ℝ)⌉₊ ≤ g.netSize 2 j ∧
      Incognita.BatchedBandits.BSP.threshold ε g j ≤
        ((g.t j : ℝ) - g.t (j - 1)) * Real.log (g.t j) ^ (-(1 / 2 : ℝ)) ∧
      ∀ j', j ≤ j' → r ^ (j' - j) * Real.log (g.t j) ≤ Real.log (g.t j') := by
  obtain ⟨hε0, hε1⟩ := hε
  have hr1 : 1 < r := by linarith
  refine ⟨hr1, ?_⟩
  have hsub (m : ℕ) : Tendsto (fun j ↦ g.ratio (j - m)) atTop (𝓝 x) :=
    hg.comp (tendsto_sub_atTop_nat m)
  have hadd : Tendsto (fun j ↦ g.ratio (j + 1)) atTop (𝓝 x) := hg.comp (tendsto_add_atTop_nat 1)
  -- the conditions on the ratios
  have hR1 : ∀ᶠ j in atTop, r ≤ g.ratio j :=
    (hg.eventually_const_lt (by linarith)).mono fun _ ↦ le_of_lt
  have hR2 : ∀ᶠ j in atTop, g.ratio j ≤ 2 * x :=
    (hg.eventually_lt_const (by linarith)).mono fun _ ↦ le_of_lt
  have hR4 : ∀ᶠ j in atTop, (1 + ε / 8) * (g.ratio (j + 1) * g.ratio j) ≤
      (1 + ε / 4) * g.ratio (j - 2) ^ 2 := by
    have hlim : (1 + ε / 8) * (x * x) < (1 + ε / 4) * x ^ 2 := by
      nlinarith [mul_pos hε0 (pow_pos (zero_lt_one.trans hx) 2)]
    exact (((hadd.mul hg).const_mul _).eventually_lt (((hsub 2).pow 2).const_mul _) hlim).mono
      fun _ ↦ le_of_lt
  have hhalf : ∀ᶠ j in atTop, 2 * (g.t (j - 1) : ℝ) ≤ g.t (j - 1 + 1) :=
    (tendsto_sub_atTop_nat 1).eventually (Grid.eventually_two_mul_t_le g hx hg)
  have hexp : ∀ᶠ y : ℝ in atTop,
      (4 * K * (K + 1) + 2 * (K + 1) + 16 * x ^ 2) * (y ^ 2 + 1) ≤ Real.exp y := by
    simpa using eventually_mul_rpow_add_one_le_exp
      (4 * K * (K + 1) + 2 * (K + 1) + 16 * x ^ 2) 2 one_pos
  have hlog := g.tendsto_logEnd_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hR1.and (hR2.and (hR4.and (hhalf.and
    ((hlog.eventually hexp).and
    ((hlog.eventually_ge_atTop (max 2 (20 * Real.log 2 / ε))).and
    ((g.eventually_mul_logEnd_le_netSize hg one_lt_two zero_le_two).and
    ((tendsto_sub_atTop_nat 1).eventually hR2))))))))
  refine ⟨max N 3, le_max_right _ _, fun j hj ↦ ?_⟩
  have hj3 : 3 ≤ j := (le_max_right _ _).trans hj
  obtain ⟨h1, h2, h4, h5, h6, h7, h8, h9⟩ := hN j ((le_max_left _ _).trans hj)
  have hgrow : ∀ j', j ≤ j' → r ^ (j' - j) * Real.log (g.t j) ≤ Real.log (g.t j') := by
    intro j' hj'
    induction j', hj' using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have h := (hN (i + 1) (by omega)).1
      have h' := g.logEnd_succ_eq (j := i) (by omega)
      have h0 : 0 ≤ Real.log (g.t i) := Real.log_natCast_nonneg _
      have h0' : 0 ≤ g.ratio (i + 1) := by linarith
      unfold Grid.logEnd at h'
      rw [h', Nat.succ_sub hi, pow_succ']
      calc r * r ^ (i - j) * Real.log (g.t j) = r * (r ^ (i - j) * Real.log (g.t j)) := by ring
        _ ≤ g.ratio (i + 1) * Real.log (g.t i) := by gcongr
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h5 h9 ⊢
  set l := g.logEnd (i + 1) with hl
  have hlt : Real.log (g.t (i + 1)) = l := rfl
  have ht : (g.t (i + 1) : ℝ) = Real.exp l := (g.exp_logEnd (by omega)).symm
  have hl2 : 2 ≤ l := (le_max_left _ _).trans h7
  have hl3 : 20 * Real.log 2 ≤ l * ε := (div_le_iff₀ hε0).mp ((le_max_right _ _).trans h7)
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hprev : g.logEnd i ≤ l := g.logEnd_monotone i.le_succ
  have hprev0 : 0 ≤ g.logEnd i := g.logEnd_nonneg i
  have hB : Real.exp l / 2 ≤ (g.t (i + 1) : ℝ) - g.t i := by rw [← ht]; linarith
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  have hU : (g.netSize 2 (i + 1) : ℝ) ≤ l ^ 2 + 1 := by
    have h := g.netSize_succ_le 2 (ℓ := i) (by omega)
    rw [Real.rpow_two] at h
    nlinarith
  have hU' : (g.netSize 2 (i + 1 + 1) : ℝ) ≤ l ^ 2 + 1 := by
    simpa [Real.rpow_two] using g.netSize_succ_le 2 (ℓ := i + 1) (by omega)
  have hl0 : 0 < l := by linarith
  have hlh : Real.log ((g.t (i + 1) : ℝ) / 2) = l - Real.log 2 := by
    rw [Real.log_div (g.t_pos (by omega)).ne' two_ne_zero, hlt]
  rw [hlt, hlh]
  refine ⟨?_, ?_, ⟨h1, h2⟩, ?_, ⟨by linarith, ?_⟩, ?_, ?_, hgrow⟩
  · -- (G1)
    have h : 2 * K * (K + (g.netSize 2 (i + 1) : ℝ)) ≤ 2 * K * ((K + 1) * (l ^ 2 + 1)) := by
      gcongr
      nlinarith [mul_nonneg hK (sq_nonneg l)]
    have : 0 ≤ x ^ 2 * (l ^ 2 + 1) := by positivity
    have : 0 ≤ (K + 1) * (l ^ 2 + 1) := by positivity
    linarith
  · -- (G2)
    have h : K + (g.netSize 2 (i + 1 + 1) : ℝ) ≤ (K + 1) * (l ^ 2 + 1) := by
      nlinarith [mul_nonneg hK (sq_nonneg l)]
    have : 0 ≤ x ^ 2 * (l ^ 2 + 1) := by positivity
    have : 0 ≤ K * ((K + 1) * (l ^ 2 + 1)) := by positivity
    linarith
  · -- (G4)
    have e1 : Real.log (g.t (i + 1 + 1)) =
        g.ratio (i + 1 + 1) * (g.ratio (i + 1) * g.logEnd i) := by
      rw [← g.logEnd_succ_eq (by omega), ← g.logEnd_succ_eq (by omega), Grid.logEnd]
    rw [e1, BSP.threshold, show i - 1 = i + 1 - 2 by omega]
    have h := mul_le_mul_of_nonneg_right h4 hprev0
    change _ ≤ _ * g.logEnd i
    linarith
  · -- (G5), the power
    calc 1 / 2 * l ^ (3 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 / 4 : ℝ) * l ^ (3 / 4 : ℝ) := by
          gcongr
          exact Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num)
      _ = (1 / 2 * l) ^ (3 / 4 : ℝ) := (Real.mul_rpow (by norm_num) hl0.le).symm
      _ ≤ (l - Real.log 2) ^ (3 / 4 : ℝ) := by
          gcongr
          linarith
  · -- (G6)
    have h : l ^ (3 / 4 : ℝ) ≤ l := Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
    rw [Nat.ceil_le]
    linarith
  · -- (G7)
    have h : l⁻¹ ≤ l ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h9' : g.ratio i ^ 2 ≤ 4 * x ^ 2 := by
      have := pow_le_pow_left₀ (zero_le_one.trans (g.one_le_ratio i)) h9 2
      linarith
    have h10 : BSP.threshold ε g (i + 1) ≤ 8 * x ^ 2 * l := by
      rw [BSP.threshold, hlt, Nat.add_sub_cancel]
      refine mul_le_mul_of_nonneg_right ?_ hl0.le
      nlinarith [sq_nonneg (g.ratio i)]
    have h11 : 8 * x ^ 2 * l ≤ Real.exp l / 2 * l⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hl0]
      have : 0 ≤ (4 * K * (K + 1) + 2 * (K + 1) : ℝ) * (l ^ 2 + 1) := by positivity
      nlinarith [sq_nonneg x]
    refine h10.trans (h11.trans ?_)
    exact mul_le_mul hB h (inv_nonneg.mpr hl0.le) ((by positivity : 0 ≤ Real.exp l / 2).trans hB)

end Incognita.P012
