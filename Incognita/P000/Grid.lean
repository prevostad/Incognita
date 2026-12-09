/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.Grid
public import Incognita.BatchedBandits.HY.HighBatches
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # P000: the grid lemmas of the upper bounds

Proofs of the frozen statements of [INC-P000] that involve the grid only, with exactly the frozen
types, from the general forms of `Incognita.BatchedBandits.Counting`, `HY.Grid` and
`HY.HighBatches`:

* `log_t_le_of_growth` (Lemma `lem:growth`), from `Grid.log_t_le_of_growth`;
* `sum_batch_pi_le` (Lemma `lem:sumC`), from `Grid.sum_sub_mul_rpow_neg_le` (sums over
  `Finset.Ico 2 (L + 1)`);
* `levels_tendsto` (Lemma `lem:H`): the limit at the batch ends is
  `Grid.tendsto_iSup_ratio_sq_mul_logEnd_div`; the limit over all rounds follows by squeezing,
  since `L_j < log t ≤ L_(j+1)` for `t ∈ (t_j, t_(j+1)]`;
* `activated_sparse` (Lemma `lem:sparse`): the count from `Grid.card_activated_le` (every finite
  subset of the set has at most `k + 1` elements), the sum from `Grid.sum_activated_le` applied to
  the partial sums `ℓ < n`, in `ℝ≥0∞`.
-/

@[expose] public section

open Filter
open scoped Topology ENNReal

namespace Incognita.P000

/-- [INC-P000, Lemma `lem:growth`] Let `k₀ ≥ 1` and `β₀ ≥ 0` with `x_j ≤ 1 + β₀` for every
`j > k₀`, let `S` be a finite set of batches, `n ≥ k₀`, and `W' ≥ ∑_{k₀ < j ≤ n, j ∉ S} B_j`.
If `h'` batches of `(k₀, n]` belong to `S`, then
`log t_n ≤ (1 + β₀)^h' (log (t_(k₀) + W') + h' log 2)`.
From `Incognita.BatchedBandits.Grid.log_t_le_of_growth`. -/
theorem log_t_le_of_growth {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) {k₀ n : ℕ} (hk₀ : 1 ≤ k₀) (hkn : k₀ ≤ n)
    {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (hx : ∀ j : ℕ, k₀ < j → g.ratio j ≤ 1 + β₀) (S : Finset ℕ)
    {W' : ℝ} (hW' : ∑ j ∈ (Finset.Ioc k₀ n).filter (· ∉ S), ((g.t j : ℝ) - g.t (j - 1)) ≤ W')
    {h' : ℕ} (hh' : ((Finset.Ioc k₀ n).filter (· ∈ S)).card = h') :
    Real.log (g.t n) ≤ (1 + β₀) ^ h' * (Real.log (g.t k₀ + W') + h' * Real.log 2) := by
  subst hh'
  exact g.log_t_le_of_growth hk₀ hkn hβ₀ hx S hW'

/-- [INC-P000, Lemma `lem:sumC`] For `ε > 0`, `η₀ > 0`, `C₀ ≥ 0`, with
`u_j = (1 + η₀) log t_j / (2ε²)` and `π_j = (2K / (1 - e^(-2ε²)) + 2 C₀ (1 + u_j⁴)) t_j^(-(1+η₀))`,
every partial sum has `∑_{j=2}^L B_j π_j ≤ C_π(ε)`. From
`Incognita.BatchedBandits.Grid.sum_sub_mul_rpow_neg_le` (sums over `Finset.Ico 2 (L + 1)`). -/
theorem sum_batch_pi_le {K : ℕ} (g : Incognita.BatchedBandits.Grid K)
    {ε η C0 : ℝ} (hε : 0 < ε) (hη : 0 < η) (hC0 : 0 ≤ C0) (L : ℕ) :
    ∑ j ∈ Finset.Icc 2 L, ((g.t j : ℝ) - g.t (j - 1)) *
        ((2 * K / (1 - Real.exp (-(2 * ε ^ 2))) +
          2 * C0 * (1 + ((1 + η) * g.logEnd j / (2 * ε ^ 2)) ^ 4)) * (g.t j : ℝ) ^ (-(1 + η))) ≤
      (2 * K * (1 + 1 / (2 * ε ^ 2)) + 2 * C0) * (1 + 2 / η) +
        2 * C0 * ((1 + η) / (2 * ε ^ 2)) ^ 4 * (8 / (Real.exp 1 * η)) ^ 4 * (1 + 2 / η) := by
  have h := g.sum_sub_mul_rpow_neg_le (K := (K : ℝ)) (Nat.cast_nonneg K) hC0 hε hη (L + 1)
  rw [Finset.Ico_add_one_right_eq_Icc] at h
  rw [mul_assoc (2 * C0 * _)]
  exact h

/-- **The levels over all rounds** [INC-P000, Lemma `lem:H`, second limit]. On a grid with
`x_ℓ → x ≥ 1`, the level `H(t) = max(H_j, x_j² log t)` of a round `t ∈ (t_j, t_(j+1)]` (`j ≥ 1`)
satisfies `H(t) / log t → x²`: it lies between `x_j²` and `max(H_j / L_j, x_j²)`, as
`L_j < log t`, and `j → ∞` as `t → ∞`. Here `j = g.batchOf (t - 1) - 1`. -/
lemma tendsto_level_div_log {K : ℕ} (g : Incognita.BatchedBandits.Grid K) {x : ℝ}
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    Filter.Tendsto (fun t : ℕ ↦
        (if t ≤ g.t 1 then 0 else
          max (⨆ k : Finset.Icc 1 (g.batchOf (t - 1) - 1),
              g.ratio ((k : ℕ) - 1) ^ 2 * g.logEnd k)
            (g.ratio (g.batchOf (t - 1) - 1) ^ 2 * Real.log t)) / Real.log t)
      Filter.atTop (nhds (x ^ 2)) := by
  set H : ℕ → ℝ := fun j ↦ ⨆ k : Finset.Icc 1 j, g.ratio ((k : ℕ) - 1) ^ 2 * g.logEnd k
    with hH
  set b : ℕ → ℕ := fun t ↦ g.batchOf (t - 1) - 1 with hb
  -- the batch index of the round `t` tends to infinity
  have hbt : Tendsto b atTop atTop := by
    refine tendsto_atTop.2 fun j ↦ eventually_atTop.2 ⟨g.t (j + 1) + 1, fun t ht ↦ ?_⟩
    have h1 := g.lt_t_batchOf (t - 1)
    by_contra hlt
    have : g.batchOf (t - 1) ≤ j + 1 := by simp only [hb] at hlt; omega
    have := g.strictMono.monotone this
    omega
  -- for `t > t_1`: `L_b < log t`, with `b ≥ 1`
  have hround : ∀ t, g.t 1 < t → 1 ≤ b t ∧ g.logEnd (b t) < Real.log t := by
    intro t ht
    have h1 := g.t_batchOf_sub_one_le (t - 1)
    have h2 := g.lt_t_batchOf (t - 1)
    have hb1 : 1 ≤ b t := by
      by_contra h
      have : g.batchOf (t - 1) ≤ 1 := by simp only [hb] at h; omega
      have := g.strictMono.monotone this
      omega
    refine ⟨hb1, ?_⟩
    have hlt : g.t (b t) < t := by simp only [hb]; omega
    exact Real.log_lt_log (g.t_pos hb1) (by exact_mod_cast hlt)
  have hr : Tendsto (fun t ↦ g.ratio (b t) ^ 2) atTop (𝓝 (x ^ 2)) :=
    (hg.comp hbt).pow 2
  have hHb : Tendsto (fun t ↦ H (b t) / g.logEnd (b t)) atTop (𝓝 (x ^ 2)) :=
    (g.tendsto_iSup_ratio_sq_mul_logEnd_div hg).comp hbt
  have hup : Tendsto (fun t ↦ max (H (b t) / g.logEnd (b t)) (g.ratio (b t) ^ 2)) atTop
      (𝓝 (x ^ 2)) := by
    simpa using hHb.max hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hr hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (g.t 1)] with t ht
    obtain ⟨hb1, hlog⟩ := hround t ht
    have hL := g.logEnd_pos hb1
    have hlogt : 0 < Real.log t := hL.trans hlog
    simp only [show ¬ t ≤ g.t 1 by omega, ite_false]
    rw [le_div_iff₀ hlogt]
    exact le_max_right _ _
  · filter_upwards [eventually_gt_atTop (g.t 1)] with t ht
    obtain ⟨hb1, hlog⟩ := hround t ht
    have hL := g.logEnd_pos hb1
    have hlogt : 0 < Real.log t := hL.trans hlog
    simp only [show ¬ t ≤ g.t 1 by omega, ite_false]
    rw [← max_div_div_right hlogt.le, mul_div_assoc, div_self hlogt.ne', mul_one]
    refine max_le_max ?_ le_rfl
    -- `H_b ≥ 0`, so dividing by the larger `log t` makes it smaller
    have hH0 : 0 ≤ H (b t) := by
      have : Nonempty (Finset.Icc 1 (b t)) := ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hb1⟩⟩⟩
      refine le_ciSup_of_le (Set.finite_range _).bddAbove ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hb1⟩⟩ ?_
      exact mul_nonneg (sq_nonneg _) (g.logEnd_nonneg 1)
    exact div_le_div_of_nonneg_left hH0 hL hlog.le

/-- [INC-P000, Lemma `lem:H`] If the grid is convergent with limit `x ∈ [1, ∞)`, then
`H_j / log t_j → x²` as `j → ∞`
(`Incognita.BatchedBandits.Grid.tendsto_iSup_ratio_sq_mul_logEnd_div`) and
`H(t) / log t → x²` as `t → ∞` (`tendsto_level_div_log`). The hypothesis
`x ≥ 1` is not used. -/
theorem levels_tendsto {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) {x : ℝ} (_hx : 1 ≤ x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    Filter.Tendsto (fun j : ℕ ↦
        (⨆ k : Finset.Icc 1 j, g.ratio ((k : ℕ) - 1) ^ 2 * g.logEnd k) / g.logEnd j)
      Filter.atTop (nhds (x ^ 2)) ∧
    Filter.Tendsto (fun t : ℕ ↦
        (if t ≤ g.t 1 then 0 else
          max (⨆ k : Finset.Icc 1 (g.batchOf (t - 1) - 1),
              g.ratio ((k : ℕ) - 1) ^ 2 * g.logEnd k)
            (g.ratio (g.batchOf (t - 1) - 1) ^ 2 * Real.log t)) / Real.log t)
      Filter.atTop (nhds (x ^ 2)) :=
  ⟨g.tendsto_iSup_ratio_sq_mul_logEnd_div hg, tendsto_level_div_log g hg⟩

/-- [INC-P000, Lemma `lem:sparse`, the count] With the default `ϑ`, for every `k`, the set of the
batches `ℓ ≥ 1` whose next batch is activated, with `t_ℓ ≥ e^e` and `L_ℓ ∈ [2^k, 2^(k+1))`, has at
most `k + 1` elements (so it is finite): each of its finite subsets does
(`Incognita.BatchedBandits.Grid.card_activated_le`). -/
lemma encard_activated_le {K : ℕ} (g : Incognita.BatchedBandits.Grid K) (k : ℕ) :
    {ℓ : ℕ | 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1) ∧
        Real.exp (Real.exp 1) ≤ (g.t ℓ : ℝ) ∧ (2 : ℝ) ^ k ≤ g.logEnd ℓ ∧
        g.logEnd ℓ < 2 ^ (k + 1)}.encard ≤ k + 1 := by
  set A := {ℓ : ℕ | 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1) ∧
        Real.exp (Real.exp 1) ≤ (g.t ℓ : ℝ) ∧ (2 : ℝ) ^ k ≤ g.logEnd ℓ ∧
        g.logEnd ℓ < 2 ^ (k + 1)} with hA
  have hfin : ∀ T : Finset ℕ, (T : Set ℕ) ⊆ A → T.card ≤ k + 1 := fun T hT ↦
    g.card_activated_le T fun ℓ hℓ ↦ (hT hℓ).2
  by_cases hAf : A.Finite
  · rw [hAf.encard_eq_coe_toFinset_card]
    exact_mod_cast hfin _ (by simp)
  · obtain ⟨T, hT, hc⟩ := Set.Infinite.exists_subset_card_eq hAf (k + 2)
    have := hfin T hT
    omega

/-- [INC-P000, Lemma `lem:sparse`, the sum] With the default `ϑ` and `f ≥ 0` on `[1, ∞)`,
`∑_{ℓ ∈ Act, t_ℓ ≥ e^e} f(L_ℓ) ≤ ∑_{k ≥ 1} (k + 1) sup_{[2^k, 2^(k+1))} f`, in `ℝ≥0∞`. If a
supremum is infinite, the right side is `⊤`; otherwise each finite partial sum on the left is
bounded by `Incognita.BatchedBandits.Grid.sum_activated_le`, with `f` replaced by `0` below `2`
(`L_ℓ ≥ e > 2`) and the bounds `M_k` the suprema. -/
lemma tsum_activated_le {K : ℕ} (g : Incognita.BatchedBandits.Grid K) (f : ℝ → ℝ)
    (hf : ∀ y : ℝ, 1 ≤ y → 0 ≤ f y) :
    ∑' ℓ : {ℓ : ℕ // 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1) ∧
        Real.exp (Real.exp 1) ≤ (g.t ℓ : ℝ)}, ENNReal.ofReal (f (g.logEnd ℓ)) ≤
      ∑' k : {k : ℕ // 1 ≤ k}, ((k : ENNReal) + 1) *
        ⨆ y ∈ Set.Ico ((2 : ℝ) ^ (k : ℕ)) (2 ^ ((k : ℕ) + 1)), ENNReal.ofReal (f y) := by
  set Mx : ℕ → ℝ≥0∞ := fun k ↦ ⨆ y ∈ Set.Ico ((2 : ℝ) ^ k) (2 ^ (k + 1)), ENNReal.ofReal (f y)
    with hMx
  change _ ≤ ∑' k : {k : ℕ // 1 ≤ k}, ((k : ℝ≥0∞) + 1) * Mx k
  -- an infinite supremum makes the right side infinite
  by_cases htop : ∃ k, 1 ≤ k ∧ Mx k = ⊤
  · obtain ⟨k, hk, hMk⟩ := htop
    refine le_top.trans (le_of_eq_of_le ?_ (le_tsum _ (⟨k, hk⟩ : {k : ℕ // 1 ≤ k})))
    simp only [hMk]
    exact (ENNReal.mul_top (by positivity)).symm
  push Not at htop
  -- `f` replaced by `0` below `2`, and the real bounds `M_k`
  set f' : ℝ → ℝ := fun y ↦ if y < 2 then 0 else f y with hf'
  set M : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (Mx k).toReal with hM
  have hf'0 : ∀ y, 1 ≤ y → 0 ≤ f' y := fun y hy ↦ by
    simp only [hf']
    split_ifs
    exacts [le_rfl, hf y hy]
  have hfM : ∀ k, ∀ y, (2 : ℝ) ^ k ≤ y → y < 2 ^ (k + 1) → f' y ≤ M k := by
    intro k y h1 h2
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [zero_add, pow_one] at h2
      simp [hf', hM, h2]
    · have hy2 : (2 : ℝ) ≤ y := (le_self_pow₀ (by norm_num) hk.ne').trans h1
      simp only [hf', hM, not_lt.mpr hy2, hk.ne', ite_false]
      rw [← ENNReal.toReal_ofReal (hf y (by linarith))]
      exact ENNReal.toReal_mono (htop k hk) (le_iSup₂_of_le y ⟨h1, h2⟩ le_rfl)
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  set S : Finset ℕ := s.map (Function.Embedding.subtype _) with hS
  have hmem : ∀ ℓ ∈ S, 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1) ∧
      Real.exp (Real.exp 1) ≤ (g.t ℓ : ℝ) := by
    intro ℓ hℓ
    obtain ⟨ℓ', -, rfl⟩ := Finset.mem_map.mp hℓ
    exact ℓ'.property
  -- `L_ℓ ≥ e > 2` on `S`
  have hL2 : ∀ ℓ ∈ S, 2 ≤ g.logEnd ℓ := by
    intro ℓ hℓ
    have := g.exp_one_le_logEnd (hmem ℓ hℓ).2.2
    have := Real.exp_one_gt_d9
    linarith
  -- a block bound `κ` for `S`
  obtain ⟨κ, hκ⟩ := pow_unbounded_of_one_lt (g.logEnd (S.sup id)) (by norm_num : (1 : ℝ) < 2)
  have hSκ : ∀ ℓ ∈ S, g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1) ∧
      Real.exp (Real.exp 1) ≤ (g.t ℓ : ℝ) ∧ g.logEnd ℓ < 2 ^ κ := fun ℓ hℓ ↦
    ⟨(hmem ℓ hℓ).2.1, (hmem ℓ hℓ).2.2,
      (g.logEnd_monotone (Finset.le_sup (f := id) hℓ)).trans_lt hκ⟩
  have hsum := g.sum_activated_le S hSκ hf'0 hfM
  have hM0 : ∀ k, 0 ≤ M k := fun k ↦ by
    simp only [hM]
    split_ifs
    exacts [le_rfl, ENNReal.toReal_nonneg]
  calc ∑ ℓ ∈ s, ENNReal.ofReal (f (g.logEnd ℓ))
      = ∑ ℓ ∈ S, ENNReal.ofReal (f' (g.logEnd ℓ)) := by
        rw [hS, Finset.sum_map]
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        have := hL2 ℓ (Finset.mem_map_of_mem _ hℓ)
        simp [hf', not_lt.mpr this]
    _ = ENNReal.ofReal (∑ ℓ ∈ S, f' (g.logEnd ℓ)) :=
        (ENNReal.ofReal_sum_of_nonneg fun ℓ hℓ ↦ hf'0 _ (by linarith [hL2 ℓ hℓ])).symm
    _ ≤ ENNReal.ofReal (∑ k ∈ Finset.Ico 1 κ, ((k : ℝ) + 1) * M k) :=
        ENNReal.ofReal_le_ofReal hsum
    _ = ∑ k ∈ Finset.Ico 1 κ, ENNReal.ofReal (((k : ℝ) + 1) * M k) :=
        ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (by positivity) (hM0 k)
    _ = ∑ k ∈ Finset.Ico 1 κ, ((k : ℝ≥0∞) + 1) * Mx k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
        simp only [hM, hk1, ite_false]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (htop k (by omega)),
          ← Nat.cast_add_one, ENNReal.ofReal_natCast]
        push_cast
        rfl
    _ = ∑ k ∈ (Finset.Ico 1 κ).subtype (1 ≤ ·), ((k : ℝ≥0∞) + 1) * Mx k := by
        rw [Finset.sum_subtype_eq_sum_filter (fun k : ℕ ↦ ((k : ℝ≥0∞) + 1) * Mx k),
          Finset.filter_true_of_mem]
        exact fun k hk ↦ (Finset.mem_Ico.mp hk).1
    _ ≤ ∑' k : {k : ℕ // 1 ≤ k}, ((k : ℝ≥0∞) + 1) * Mx k := sum_le_tsum _

/-- [INC-P000, Lemma `lem:sparse`] With the default activation exponents `ϑ` of HY, for every
`k ≥ 1`, at most `k + 1` batches `ℓ ∈ Act` have `t_ℓ ≥ e^e` and `log t_ℓ ∈ [2^k, 2^(k+1))`
(`encard_activated_le`); hence, for `f ≥ 0` on `[1, ∞)`,
`∑_{ℓ ∈ Act, t_ℓ ≥ e^e} f(log t_ℓ) ≤ ∑_{k ≥ 1} (k + 1) sup_{[2^k, 2^(k+1))} f`
(`tsum_activated_le`). -/
theorem activated_sparse {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) :
    (∀ k : ℕ, 1 ≤ k →
      {ℓ : ℕ | 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1) ∧
          Real.exp (Real.exp 1) ≤ (g.t ℓ : ℝ) ∧ (2 : ℝ) ^ k ≤ g.logEnd ℓ ∧
          g.logEnd ℓ < 2 ^ (k + 1)}.encard ≤ k + 1) ∧
      ∀ f : ℝ → ℝ, (∀ y : ℝ, 1 ≤ y → 0 ≤ f y) →
        ∑' ℓ : {ℓ : ℕ // 1 ≤ ℓ ∧ g.imedEnd g.hyTheta ℓ < g.t (ℓ + 1) ∧
            Real.exp (Real.exp 1) ≤ (g.t ℓ : ℝ)}, ENNReal.ofReal (f (g.logEnd ℓ)) ≤
          ∑' k : {k : ℕ // 1 ≤ k}, ((k : ENNReal) + 1) *
            ⨆ y ∈ Set.Ico ((2 : ℝ) ^ (k : ℕ)) (2 ^ ((k : ℕ) + 1)), ENNReal.ofReal (f y) :=
  ⟨fun k _ ↦ encard_activated_le g k, fun f hf ↦ tsum_activated_le g f hf⟩

end Incognita.P000
