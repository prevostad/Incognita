/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Counting
public import Incognita.BatchedBandits.FEML
public import Incognita.BatchedBandits.Sums

/-! # P012, `lem:level` and `lem:sum`: the exploration level and the cost of the wrong batches

The deterministic lemmas on the grid used by the upper bound of `FEML` [INC-P012, Appendix "Proof of
Theorem `thm:upper`"]: the exploration level `lev(t)` is non-decreasing, equals
`max_{2 ≤ i ≤ ℓ} x_i log t_i` at the batch ends (`explorationLevel_t_eq`), grows by at most
`2 x̄ / u` per round (`explorationLevel_succ_le`, Step 4 of `lem:tracking`), is asymptotically at
most `x log t_ℓ` (`explorationLevel_limsup_le`), and the cost of the wrong batches is summable
(`summable_wrong_batches`).
-/

@[expose] public section

open Filter Topology Incognita.BatchedBandits

namespace Incognita.P012

variable {K : ℕ} (g : Grid K)

/-- Each term of the maximum defining the exploration level is at most the level. -/
lemma le_explorationLevel {u t : ℕ} (hu : g.t 1 < u) (hut : u ≤ t) :
    Real.log u ^ 2 / Real.log (g.t (g.batchOf (u - 1) - 1)) ≤ g.explorationLevel t :=
  le_ciSup (f := fun u : Finset.Ioc (g.t 1) t ↦
    Real.log (u : ℕ) ^ 2 / Real.log (g.t (g.batchOf ((u : ℕ) - 1) - 1)))
    (Set.finite_range _).bddAbove ⟨u, Finset.mem_Ioc.2 ⟨hu, hut⟩⟩

lemma explorationLevel_nonneg (t : ℕ) : 0 ≤ g.explorationLevel t :=
  Real.iSup_nonneg fun _ ↦ div_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)

/-- The exploration level is at most every nonnegative bound of its terms. -/
lemma explorationLevel_le {t : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ u : ℕ, g.t 1 < u → u ≤ t →
    Real.log u ^ 2 / Real.log (g.t (g.batchOf (u - 1) - 1)) ≤ B) : g.explorationLevel t ≤ B :=
  Real.iSup_le (fun u ↦ h u (Finset.mem_Ioc.1 u.property).1
    (Finset.mem_Ioc.1 u.property).2) hB

/-- The exploration level is a running maximum, hence non-decreasing. -/
lemma explorationLevel_mono : Monotone g.explorationLevel := fun _ t hst ↦
  explorationLevel_le g (explorationLevel_nonneg g t) fun _ hu hus ↦
    le_explorationLevel g hu (hus.trans hst)

/-- `(log t_i)² / log t_(i-1) = x_i log t_i` for `i ≥ 2`. -/
lemma log_sq_div_eq_ratio_mul {i : ℕ} (hi : 2 ≤ i) :
    Real.log (g.t i) ^ 2 / Real.log (g.t (i - 1)) = g.ratio i * Real.log (g.t i) := by
  rw [g.ratio_of_two_le hi]
  unfold Grid.logEnd
  ring

/-- `x_i log t_i ≤ lev(t_ℓ)` for `2 ≤ i ≤ ℓ`: the last round of batch `i`. -/
lemma ratio_mul_log_le_explorationLevel {i ℓ : ℕ} (hi : 2 ≤ i) (hiℓ : i ≤ ℓ) :
    g.ratio i * Real.log (g.t i) ≤ g.explorationLevel (g.t ℓ) := by
  have h1 : g.t (i - 1) < g.t i := g.strictMono (by omega)
  have hb : g.batchOf (g.t i - 1) = (i - 1) + 1 :=
    g.batchOf_eq_iff.2 ⟨by omega, by rw [Nat.sub_add_cancel (by omega)]; omega⟩
  have := le_explorationLevel g (g.strictMono (show 1 < i by omega)) (g.strictMono.monotone hiℓ)
  rwa [hb, Nat.add_sub_cancel, log_sq_div_eq_ratio_mul g hi] at this

/-- [INC-P012, Lemma `lem:level`, first claim] For every grid and every `ℓ ≥ 2`,
`lev(t_ℓ) = max_{2 ≤ i ≤ ℓ} x_i log t_i ≥ x_ℓ log t_ℓ`. -/
theorem explorationLevel_t_eq {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    g.explorationLevel (g.t ℓ) = (Finset.Icc 2 ℓ).sup' (Finset.nonempty_Icc.mpr hℓ)
        (fun i ↦ g.ratio i * Real.log (g.t i)) ∧
      g.ratio ℓ * Real.log (g.t ℓ) ≤ g.explorationLevel (g.t ℓ) := by
  refine ⟨le_antisymm ?_ ?_, ratio_mul_log_le_explorationLevel g hℓ le_rfl⟩
  · have hle : ∀ i, 2 ≤ i → i ≤ ℓ → g.ratio i * Real.log (g.t i) ≤ (Finset.Icc 2 ℓ).sup'
        (Finset.nonempty_Icc.mpr hℓ) (fun i ↦ g.ratio i * Real.log (g.t i)) := fun i h1 h2 ↦
      Finset.le_sup' (fun i ↦ g.ratio i * Real.log (g.t i)) (Finset.mem_Icc.2 ⟨h1, h2⟩)
    refine explorationLevel_le g ((mul_nonneg (zero_le_one.trans (g.one_le_ratio ℓ))
      (Real.log_natCast_nonneg _)).trans (hle ℓ hℓ le_rfl)) fun u hu huℓ ↦ ?_
    have h1 := g.t_batchOf_sub_one_le (u - 1)
    have h2 := g.lt_t_batchOf (u - 1)
    have hi2 : 2 ≤ g.batchOf (u - 1) := by
      by_contra h
      have := g.strictMono.monotone (show g.batchOf (u - 1) ≤ 1 by omega)
      omega
    have hiℓ : g.batchOf (u - 1) ≤ ℓ := by
      by_contra h
      have := g.strictMono.monotone (show ℓ ≤ g.batchOf (u - 1) - 1 by omega)
      omega
    refine le_trans ?_ (hle _ hi2 hiℓ)
    rw [← log_sq_div_eq_ratio_mul g hi2]
    have hu0 : (1 : ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
    have := Real.log_nonneg hu0
    gcongr
    omega
  · exact Finset.sup'_le _ _ fun i hi ↦
      ratio_mul_log_le_explorationLevel g (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2

/-- [INC-P012, proof of Lemma `lem:tracking`, Step 4] If the ratios are at most `x̄`, the
exploration level grows by at most `2 x̄ / u` from the round `u > t_1` to the next. -/
lemma explorationLevel_succ_le {xb : ℝ} (hxb : ∀ j, g.ratio j ≤ xb) {u : ℕ} (hu : g.t 1 < u) :
    g.explorationLevel (u + 1) ≤ g.explorationLevel u + 2 * xb / u := by
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have hxb0 : 0 ≤ xb := zero_le_one.trans ((g.one_le_ratio 0).trans (hxb 0))
  have hlev := explorationLevel_nonneg g u
  refine explorationLevel_le g (by positivity) fun v hv hvu ↦ ?_
  rcases Nat.lt_or_ge v (u + 1) with h | h
  · exact (le_explorationLevel g hv (by omega)).trans (le_add_of_nonneg_right (by positivity))
  obtain rfl : v = u + 1 := by omega
  rw [Nat.add_sub_cancel]
  obtain ⟨j, hj⟩ : ∃ j, g.batchOf u = j + 1 :=
    ⟨g.batchOf u - 1, by have := g.one_le_batchOf u; omega⟩
  obtain ⟨h1, h2⟩ := g.batchOf_eq_iff.1 hj
  have hj1 : 1 ≤ j := by
    by_contra h0
    obtain rfl : j = 0 := by omega
    simp only [zero_add] at h2
    omega
  rw [hj, Nat.add_sub_cancel]
  have hL := g.logEnd_pos hj1
  have hL' := g.logEnd_succ_eq hj1
  unfold Grid.logEnd at hL hL'
  -- the level at `u` is at least `(log u)² / log t_j`
  have hφ : Real.log u ^ 2 / Real.log (g.t j) ≤ g.explorationLevel u := by
    rcases h1.lt_or_eq with h1' | h1'
    · have hb : g.batchOf (u - 1) = j + 1 := g.batchOf_eq_iff.2 ⟨by omega, by omega⟩
      simpa [hb] using le_explorationLevel g hu le_rfl
    · have hj2 : 2 ≤ j := by
        by_contra h0
        obtain rfl : j = 1 := by omega
        omega
      have h3 := ratio_mul_log_le_explorationLevel g hj2 le_rfl
      rw [← h1', sq, mul_div_assoc, div_self hL.ne', mul_one]
      nlinarith [g.one_le_ratio j]
  have hlog0 : 0 ≤ Real.log u := Real.log_natCast_nonneg _
  have hlog1 : Real.log (u + 1) ≤ g.ratio (j + 1) * Real.log (g.t j) := by
    rw [← hL']
    exact Real.log_le_log (by positivity) (by exact_mod_cast h2)
  have hlog2 : Real.log u ≤ Real.log (u + 1) := Real.log_le_log hu0 (by linarith)
  have hstep : Real.log (u + 1) - Real.log u ≤ 1 / u := by
    rw [← Real.log_div (by positivity) hu0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have hkey : (Real.log (u + 1) ^ 2 - Real.log u ^ 2) / Real.log (g.t j) ≤ 2 * xb / u := by
    rw [div_le_iff₀ hL]
    calc Real.log (u + 1) ^ 2 - Real.log u ^ 2
        = (Real.log (u + 1) - Real.log u) * (Real.log (u + 1) + Real.log u) := by ring
      _ ≤ 1 / u * (2 * (xb * Real.log (g.t j))) := by
          refine mul_le_mul hstep ?_ (by linarith) (by positivity)
          nlinarith [hxb (j + 1)]
      _ = 2 * xb / u * Real.log (g.t j) := by ring
  rw [sub_div] at hkey
  push_cast
  linarith

/-- If the grid has ratio limit `x`, then `lev(t_ℓ) / log t_ℓ → x`: P000's lemma on running maxima
for the upper bound, and the term `x_ℓ log t_ℓ` for the lower bound. -/
lemma tendsto_explorationLevel_div {x : ℝ} (hx : 1 ≤ x) (hg : Tendsto g.ratio atTop (𝓝 x)) :
    Tendsto (fun ℓ ↦ g.explorationLevel (g.t ℓ) / Real.log (g.t ℓ)) atTop (𝓝 x) := by
  have hlim := tendsto_iSup_Icc_div_of_tendsto (a := fun k ↦ g.ratio k * g.logEnd k)
    (zero_le_one.trans hx) (hg.congr' (eventually_atTop.2 ⟨1, fun k hk ↦ by
      simp only
      rw [mul_div_assoc, div_self (g.logEnd_pos hk).ne', mul_one]⟩))
    g.logEnd_monotone g.tendsto_logEnd_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    have hL : 0 < Real.log (g.t ℓ) := g.logEnd_pos (ℓ := ℓ) (by omega)
    rw [le_div_iff₀ hL]
    exact (explorationLevel_t_eq g hℓ).2
  · filter_upwards [eventually_ge_atTop 2] with ℓ hℓ
    refine div_le_div_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    rw [(explorationLevel_t_eq g hℓ).1]
    exact Finset.sup'_le _ _ fun i hi ↦
      le_ciSup (f := fun k : Finset.Icc 1 ℓ ↦ g.ratio k * g.logEnd k) (Set.finite_range _).bddAbove
        ⟨i, Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 hi).1; omega, (Finset.mem_Icc.1 hi).2⟩⟩

/-- [INC-P012, Lemma `lem:level`, second claim] If the grid has ratio limit `x ∈ [1, ∞)`, then
`limsup_ℓ lev(t_ℓ) / log t_ℓ ≤ x`. -/
theorem explorationLevel_limsup_le {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal (g.explorationLevel (g.t ℓ) / Real.log (g.t ℓ)))
      Filter.atTop ≤ ENNReal.ofReal x :=
  ((ENNReal.continuous_ofReal.tendsto x).comp
    (tendsto_explorationLevel_div g hx hg)).limsup_eq.le

/-- [INC-P012, Lemma `lem:sum`] If the grid has ratio limit `x ∈ [1, ∞)` and `ε > 0`, then
`∑_{j ≥ 1} B_{j+1} t_j^{-(1 + ε) x_j} < ∞`: for large `j` the term is at most
`B_{j+1} t_{j+1}^{-(1 + ε/2)}`, and P000's `Grid.sum_mul_rpow_le` bounds the sum of these. -/
theorem summable_wrong_batches {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) {x : ℝ} (hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) {ε : ℝ} (hε : 0 < ε) :
    Summable fun j : ℕ ↦ ((g.t (j + 2) : ℝ) - g.t (j + 1)) *
      (g.t (j + 1) : ℝ) ^ (-((1 + ε) * g.ratio (j + 1))) := by
  have hB : ∀ j, 0 ≤ (g.t (j + 2) : ℝ) - g.t (j + 1) := fun j ↦
    sub_nonneg.2 (g.t_le_t (by omega))
  have hsum : Summable fun j : ℕ ↦ ((g.t (j + 2) : ℝ) - g.t (j + 1)) *
      (g.t (j + 2) : ℝ) ^ (-(1 + ε / 2)) := by
    refine summable_of_sum_range_le (c := (g.t 1 : ℝ) ^ (-(ε / 2)) / (ε / 2))
      (fun j ↦ mul_nonneg (hB j) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) fun n ↦ ?_
    have := g.sum_mul_rpow_le (half_pos hε) (n + 2)
    rw [Finset.sum_Ico_eq_sum_range] at this
    simpa [add_comm 2, Nat.add_sub_assoc] using this
  have hev : ∀ᶠ j in atTop, (1 + ε / 2) * g.ratio (j + 2) < (1 + ε) * g.ratio (j + 1) :=
    ((hg.comp (tendsto_add_atTop_nat 2)).const_mul _).eventually_lt
      ((hg.comp (tendsto_add_atTop_nat 1)).const_mul _) (by nlinarith)
  refine Summable.of_norm_bounded_eventually_nat hsum ?_
  filter_upwards [hev] with j hj
  rw [Real.norm_of_nonneg (mul_nonneg (hB j) (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
  refine mul_le_mul_of_nonneg_left ?_ (hB j)
  have hL := g.logEnd_pos (ℓ := j + 1) (by omega)
  rw [Real.rpow_def_of_pos (g.t_pos (by omega)), Real.rpow_def_of_pos (g.t_pos (by omega)),
    Real.exp_le_exp]
  have h2 := g.logEnd_succ_eq (j := j + 1) (by omega)
  unfold Grid.logEnd at hL h2
  rw [show j + 2 = j + 1 + 1 by ring, h2]
  have := mul_lt_mul_of_pos_right hj hL
  rw [show j + 2 = j + 1 + 1 by ring] at this
  linarith

end Incognita.P012
