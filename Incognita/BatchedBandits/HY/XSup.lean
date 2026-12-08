/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY.Constants
public import Incognita.BatchedBandits.HY.Decomposition
public import Incognita.BatchedBandits.HY.LostBatches
public import Incognita.BatchedBandits.HY.XSup.BlockNet

/-! # Upper bound for HY when `x > 1`

[INC-P000, Proposition `prop:dyA`]: on a grid with `x_ℓ → x > 1`, for every `w₀ ≥ 0`, `β ≥ 2`,
every instance `ν ∈ 𝒫` and every sub-optimal arm `a`, HY with the default parameters satisfies
`limsup_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ ≤ x² / 𝒦_inf(ν_a, m⋆)` (written in the order form
`∀ c > x² / 𝒦_inf(ν_a, m⋆), ∀ᶠ ℓ, E_ν[N_a(t_ℓ)] / log t_ℓ < c` expected by
`UpperBoundAssembly`).

* `Grid.tendsto_hyOmega`: Step 0 of `prop:dyA`, the default dyadic margins `ω^dy_ℓ` tend to `0`.
* `hy_eventually_div_logEnd_lt_of_one_lt`: Steps 1–3 and 7 of `prop:dyA`, combining the pointwise
  decomposition (`hyAlg_ae_pullCount_le_max_add`), the uniform net block bound
  (`exists_hy_net_block_sum_le`), the failure-batch bound
  (`sum_batch_mul_measure_not_accurate_and_not_rejected_le`), and Lemma `lem:H`
  (`Grid.tendsto_iSup_ratio_sq_mul_logEnd_div`).
-/

@[expose] public section

open Learning Finset MeasureTheory ProbabilityTheory LMLExplore.Bandits Filter Real

open scoped ENNReal Topology

namespace Incognita.BatchedBandits

/-! ### Step 0 and deterministic helpers -/

/-- [INC-P000, proof of Proposition `prop:dyA`, Step 0] The default dyadic margins tend to `0`:
`ω^dy_ℓ = 2^(-⌊(1/4) log₂ max(L_ℓ, 1)⌋) → 0`. -/
lemma Grid.tendsto_hyOmega {K : ℕ} (g : Grid K) : Tendsto g.hyOmega atTop (𝓝 0) := by
  have hL : Tendsto (fun ℓ ↦ max (g.logEnd ℓ) 1) atTop atTop :=
    tendsto_atTop_mono (fun ℓ ↦ le_max_left _ _) g.tendsto_logEnd_atTop
  have hlog : Tendsto (fun ℓ ↦ (1 / 4 : ℝ) * Real.logb 2 (max (g.logEnd ℓ) 1)) atTop atTop := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Tendsto (fun ℓ ↦ Real.log (max (g.logEnd ℓ) 1) / Real.log 2) atTop atTop :=
      (Real.tendsto_log_atTop.comp hL).atTop_div_const hlog2
    exact h1.const_mul_atTop (by norm_num)
  have hfl : Tendsto (fun ℓ ↦ ⌊(1 / 4 : ℝ) * Real.logb 2 (max (g.logEnd ℓ) 1)⌋₊) atTop atTop :=
    tendsto_atTop.mpr fun N ↦ (tendsto_atTop.mp hlog N).mono fun _ h ↦ Nat.le_floor h
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).comp hfl

/-- Pointwise layer-cake bound across blocks of constant `k`: for monotone `k : ℕ → ℕ`, monotone
nonnegative `v : ℕ → ℝ`, and predicates `E : ℕ → Prop`, every `i ∈ [i₀, j)` has
`if E i then v i else 0` bounded by the block layer-cake indicator sum over `m ∈ [k i₀, k j]`. -/
private lemma le_block_sum_indicator {k : ℕ → ℕ} (hk : Monotone k) {v : ℕ → ℝ} (hv : Monotone v)
    (hv0 : ∀ i, 0 ≤ v i) (E : ℕ → Prop) [DecidablePred E] {i₀ j i : ℕ}
    (hi : i ∈ Finset.Ico i₀ j) :
    (if E i then v i else 0) ≤
      ∑ m ∈ Finset.Icc (k i₀) (k j),
        if hS : ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty then
          let α := ((Finset.Ico i₀ j).filter fun l ↦ k l = m).min' hS
          let α' := ((Finset.Ico i₀ j).filter fun l ↦ k l = m).max' hS
          v α * (if ∃ i' ∈ Finset.Icc α α', E i' then 1 else 0) +
            ∑ l ∈ Finset.Ioc α α', (v l - v (l - 1)) *
              (if ∃ i' ∈ Finset.Icc l α', E i' then 1 else 0)
        else 0 := by
  have hterm_nn : ∀ m, 0 ≤ if hS : ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty then
      let α := ((Finset.Ico i₀ j).filter fun l ↦ k l = m).min' hS
      let α' := ((Finset.Ico i₀ j).filter fun l ↦ k l = m).max' hS
      v α * (if ∃ i' ∈ Finset.Icc α α', E i' then 1 else 0) +
        ∑ l ∈ Finset.Ioc α α', (v l - v (l - 1)) *
          (if ∃ i' ∈ Finset.Icc l α', E i' then 1 else 0)
      else 0 := fun m ↦ by
    split_ifs
    · refine add_nonneg (mul_nonneg (hv0 _) (by split_ifs <;> norm_num))
        (Finset.sum_nonneg fun l _ ↦ mul_nonneg (sub_nonneg.mpr (hv (Nat.sub_le l 1)))
          (by split_ifs <;> norm_num))
    · exact le_rfl
  split_ifs with hEi
  swap
  · exact Finset.sum_nonneg fun m _ ↦ hterm_nn m
  set m := k i
  have hi' := Finset.mem_Ico.mp hi
  have hm_mem : m ∈ Finset.Icc (k i₀) (k j) :=
    Finset.mem_Icc.mpr ⟨hk hi'.1, hk hi'.2.le⟩
  refine le_trans ?_ (Finset.single_le_sum (fun m' _ ↦ hterm_nn m') hm_mem)
  have hS : ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  rw [dite_eq_left hS]
  set S := (Finset.Ico i₀ j).filter fun l ↦ k l = m
  set α := S.min' hS
  set α' := S.max' hS
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hi, rfl⟩
  have hαi : α ≤ i := S.min'_le i hiS
  have hiα' : i ≤ α' := S.le_max' i hiS
  dsimp only
  rw [ite_eq_left ⟨i, Finset.mem_Icc.mpr ⟨hαi, hiα'⟩, hEi⟩, mul_one]
  have htel : v i - v α = ∑ l ∈ Finset.Ioc α i, (v l - v (l - 1)) :=
    (sum_Ioc_sub_pred hαi).symm
  have hsum : ∑ l ∈ Finset.Ioc α i, (v l - v (l - 1)) ≤
      ∑ l ∈ Finset.Ioc α α', (v l - v (l - 1)) *
        (if ∃ i' ∈ Finset.Icc l α', E i' then 1 else 0) := by
    calc ∑ l ∈ Finset.Ioc α i, (v l - v (l - 1))
        = ∑ l ∈ Finset.Ioc α i, (v l - v (l - 1)) *
            (if ∃ i' ∈ Finset.Icc l α', E i' then 1 else 0) :=
          Finset.sum_congr rfl fun l hl ↦ by
            have hl' := Finset.mem_Ioc.mp hl
            rw [ite_eq_left ⟨i, Finset.mem_Icc.mpr ⟨hl'.2, hiα'⟩, hEi⟩, mul_one]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hiα')
          fun l _ _ ↦ mul_nonneg (sub_nonneg.mpr (hv (Nat.sub_le l 1)))
            (by split_ifs <;> norm_num)
  linarith

/-- Replacing a set `S` by `toMeasurable P S` yields an integrable indicator of integral
`c * (P S).toReal`, without requiring `MeasurableSet S`. -/
private lemma integral_indicator_toMeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : Set Ω) (c : ℝ) :
    Integrable ((toMeasurable P S).indicator fun _ ↦ c) P ∧
      ∫ ω, (toMeasurable P S).indicator (fun _ ↦ c) ω ∂P = c * (P S).toReal := by
  refine ⟨(integrable_const c).indicator (measurableSet_toMeasurable P S), ?_⟩
  rw [integral_indicator_const _ (measurableSet_toMeasurable P S), smul_eq_mul, mul_comm,
    Measure.real, measure_toMeasurable]

open scoped Classical in
/-- Measurable block layer-cake envelope for arbitrary sets `E : ℕ → Set Ω`: nonnegative,
integrable, dominates `if ω ∈ E i then v i else 0` for all `i ∈ [i₀, j)`, and its expectation
equals the block layer-cake sum of `exists_hy_net_block_sum_le`. -/
private lemma exists_measurable_block_envelope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ → ℕ} (hk : Monotone k) {v : ℕ → ℝ} (hv : Monotone v)
    (hv0 : ∀ i, 0 ≤ v i) (E : ℕ → Set Ω) (i₀ j : ℕ) :
    ∃ blkM : Ω → ℝ, Integrable blkM P ∧ (∀ ω, 0 ≤ blkM ω) ∧
      (∀ ω, ∀ i ∈ Finset.Ico i₀ j, (if ω ∈ E i then v i else 0) ≤ blkM ω) ∧
      ∫ ω, blkM ω ∂P = ∑ m ∈ Finset.Icc (k i₀) (k j),
        if hS : ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty then
          let α := ((Finset.Ico i₀ j).filter fun l ↦ k l = m).min' hS
          let α' := ((Finset.Ico i₀ j).filter fun l ↦ k l = m).max' hS
          v α * (P {ω | ∃ i' ∈ Finset.Icc α α', ω ∈ E i'}).toReal +
            ∑ l ∈ Finset.Ioc α α', (v l - v (l - 1)) *
              (P {ω | ∃ i' ∈ Finset.Icc l α', ω ∈ E i'}).toReal
        else 0 := by
  let term (m : ℕ) (ω : Ω) : ℝ :=
    if hS : ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty then
      let α := ((Finset.Ico i₀ j).filter fun l ↦ k l = m).min' hS
      let α' := ((Finset.Ico i₀ j).filter fun l ↦ k l = m).max' hS
      (toMeasurable P {ω | ∃ i' ∈ Finset.Icc α α', ω ∈ E i'}).indicator (fun _ ↦ v α) ω +
        ∑ l ∈ Finset.Ioc α α',
          (toMeasurable P {ω | ∃ i' ∈ Finset.Icc l α', ω ∈ E i'}).indicator
            (fun _ ↦ v l - v (l - 1)) ω
    else 0
  have hint : ∀ m ∈ Finset.Icc (k i₀) (k j), Integrable (term m) P := fun m _ ↦ by
    dsimp only [term]
    by_cases hS : ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty
    · simp only [dite_eq_left hS]
      exact (integral_indicator_toMeasurable _ _).1.add
        (integrable_finsetSum _ fun _ _ ↦ (integral_indicator_toMeasurable _ _).1)
    · simp only [dite_eq_right hS]; exact integrable_const 0
  refine ⟨fun ω ↦ ∑ m ∈ Finset.Icc (k i₀) (k j), term m ω, integrable_finsetSum _ hint,
    fun ω ↦ Finset.sum_nonneg fun m _ ↦ ?_, fun ω i hi ↦ ?_, ?_⟩
  · dsimp only [term]
    by_cases hS : ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty
    · simp only [dite_eq_left hS]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ hv0 _) _)
        (Finset.sum_nonneg fun l _ ↦ Set.indicator_nonneg
          (fun _ _ ↦ sub_nonneg.mpr (hv (Nat.sub_le l 1))) _)
    · simp only [dite_eq_right hS, le_rfl]
  · refine (le_block_sum_indicator hk hv hv0 (fun l ↦ ω ∈ E l) hi).trans
      (Finset.sum_le_sum fun m _ ↦ ?_)
    dsimp only [term]
    by_cases hS : ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty
    · simp only [dite_eq_left hS]
      refine add_le_add ?_ (Finset.sum_le_sum fun l _ ↦ ?_)
      · split_ifs with h
        · rw [mul_one, Set.indicator_of_mem (subset_toMeasurable P _ h)]
        · rw [mul_zero]; exact Set.indicator_nonneg (fun _ _ ↦ hv0 _) _
      · split_ifs with h
        · rw [mul_one, Set.indicator_of_mem (subset_toMeasurable P _ h)]
        · rw [mul_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ sub_nonneg.mpr (hv (Nat.sub_le l 1))) _
    · simp only [dite_eq_right hS, le_rfl]
  · rw [integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [term]
    by_cases hS : ((Finset.Ico i₀ j).filter fun l ↦ k l = m).Nonempty
    · simp only [dite_eq_left hS]
      rw [integral_add (integral_indicator_toMeasurable _ _).1
          (integrable_finsetSum _ fun _ _ ↦ (integral_indicator_toMeasurable _ _).1),
        (integral_indicator_toMeasurable _ _).2,
        integral_finsetSum _ fun _ _ ↦ (integral_indicator_toMeasurable _ _).1]
      exact congrArg (_ + ·)
        (Finset.sum_congr rfl fun _ _ ↦ (integral_indicator_toMeasurable _ _).2)
    · simp only [dite_eq_right hS, integral_zero]

/-- For `β ≥ 2` and `ε > 0`, `2 xp³ y - ε² y^β` is bounded above on `[0, ∞)`. -/
private lemma exists_sub_rpow_le {β xp ε : ℝ} (hβ : 2 ≤ β) (hε : 0 < ε) :
    ∃ S : ℝ, ∀ y : ℝ, 0 ≤ y → 2 * xp ^ 3 * y - ε ^ 2 * y ^ β ≤ S := by
  refine ⟨max (2 * |xp| ^ 3) (xp ^ 6 / ε ^ 2), fun y hy ↦ ?_⟩
  rcases le_or_gt y 1 with hy1 | hy1
  · refine le_trans ?_ (le_max_left _ _)
    have h1 : xp ^ 3 ≤ |xp| ^ 3 := by
      have : |xp ^ 3| = |xp| ^ 3 := abs_pow xp 3
      linarith [le_abs_self (xp ^ 3)]
    have h2 : 0 ≤ ε ^ 2 * y ^ β := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hy _)
    have h3 : 2 * xp ^ 3 * y ≤ 2 * |xp| ^ 3 * y :=
      mul_le_mul_of_nonneg_right (by linarith) hy
    have h4 : 2 * |xp| ^ 3 * y ≤ 2 * |xp| ^ 3 * 1 :=
      mul_le_mul_of_nonneg_left hy1 (by positivity)
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    have hpow : y ^ (2 : ℝ) ≤ y ^ β := Real.rpow_le_rpow_of_exponent_le hy1.le hβ
    rw [Real.rpow_two] at hpow
    have hsq : 0 ≤ (ε * y - xp ^ 3 / ε) ^ 2 := sq_nonneg _
    have hid : (ε * y - xp ^ 3 / ε) ^ 2 = ε ^ 2 * y ^ 2 - 2 * xp ^ 3 * y + xp ^ 6 / ε ^ 2 := by
      field_simp; ring
    have : ε ^ 2 * y ^ 2 ≤ ε ^ 2 * y ^ β := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
    linarith

/-- [INC-P000, proof of Proposition `prop:dyA`, Step 3, plan bound] If `ω_i ≤ ξ`,
`1 / D_i ≤ 1 / Δ + 3 c⋆ ε_i / Δ²` (`ε_i ≤ Δ ω_i / (16 c⋆)`), and `0 ≤ v ≤ H`, then
`(1 + ω_i) v / D_i ≤ (1 + ξ)(1 + ξ/4) H / Δ`. -/
private lemma plan_le_phi_mul {Δ cs ωi εi Di ξ v H : ℝ}
    (hΔ : 0 < Δ) (hcs : 0 < cs) (hω0 : 0 ≤ ωi) (hωξ : ωi ≤ ξ) (hDi : 0 < Di)
    (hε : εi ≤ Δ / (16 * cs) * ωi) (hDinv : 1 / Di ≤ 1 / Δ + 3 * cs * εi / Δ ^ 2)
    (hv0 : 0 ≤ v) (hvH : v ≤ H) :
    (1 + ωi) * v / Di ≤ (1 + ξ) * (1 + ξ / 4) * H / Δ := by
  have hinv : 1 / Di ≤ (1 + ξ / 4) / Δ := by
    have h1 : 3 * cs * εi / Δ ^ 2 ≤ 3 / 16 * ωi / Δ := by
      have h2 := mul_le_mul_of_nonneg_left hε (show 0 ≤ 3 * cs / Δ ^ 2 by positivity)
      have heq : 3 * cs / Δ ^ 2 * (Δ / (16 * cs) * ωi) = 3 / 16 * ωi / Δ := by
        field_simp [hcs.ne', hΔ.ne']
      have heq2 : 3 * cs / Δ ^ 2 * εi = 3 * cs * εi / Δ ^ 2 := by ring
      linarith
    have h2 : 3 / 16 * ωi / Δ ≤ ξ / 4 / Δ :=
      div_le_div_of_nonneg_right (by linarith) hΔ.le
    linarith [show (1 + ξ / 4) / Δ = 1 / Δ + ξ / 4 / Δ by ring]
  have hmul : (1 + ωi) * (1 / Di) ≤ (1 + ξ) * (1 + ξ / 4) / Δ := by
    calc (1 + ωi) * (1 / Di) ≤ (1 + ξ) * ((1 + ξ / 4) / Δ) :=
          mul_le_mul (by linarith) hinv (by positivity) (by linarith)
      _ = (1 + ξ) * (1 + ξ / 4) / Δ := by ring
  calc (1 + ωi) * v / Di
      = (1 + ωi) * (1 / Di) * v := by ring
    _ ≤ ((1 + ξ) * (1 + ξ / 4) / Δ) * H :=
        mul_le_mul hmul hvH hv0 (div_nonneg (mul_nonneg (by linarith) (by linarith)) hΔ.le)
    _ = _ := by ring

/-! ### Steps 1–3 and 7 of Proposition `prop:dyA` -/

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype α] [DecidableEq α] in
/-- [INC-P000, proof of Proposition `prop:dyA`, Step 1] Constants `a'`, `θc`, `m₂`, `εb`, `η`
satisfying Lemma `lem:constA`(a)–(c) for an instance `ν ∈ 𝒫` and a sub-optimal arm `a`. -/
private lemma exists_hy_xsup_constants [Finite α] [Nonempty α] {ν : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) {a : α} (ha : 0 < Bandits.gap ν a) :
    let ms := ⨆ b, ∫ y, id y ∂(ν b)
    let Δ := (dInf unitLaws (ν a) ms).toReal
    let cs := (2 - ms) / (1 - ms)
    ∃ (a' : α) (θc : α → ℝ) (m₂ εb η : ℝ),
      (∫ y, id y ∂(ν a')) = ms ∧ 0 < Δ ∧ 0 < cs ∧
      0 ≤ m₂ ∧ 0 < εb ∧ 0 < η ∧
      (∀ c, (∫ y, id y ∂(ν c)) < ms → (∫ y, id y ∂(ν c)) ≤ m₂) ∧
      2 * εb ≤ 1 - ms ∧ 2 * εb ≤ ms ∧
      m₂ + εb < ms - 2 * εb ∧
      (∀ c, (∫ y, id y ∂(ν c)) < ms → (∫ y, id y ∂(ν c)) + εb < ms - 3 * εb) ∧
      2 * η * (m₂ + εb) ≤ ms - (m₂ + εb) ∧
      (∀ c, (∫ y, id y ∂(ν c)) < ms → 0 ≤ θc c) ∧
      (∀ c, (∫ y, id y ∂(ν c)) < ms → ∀ ε, 0 < ε → ε ≤ εb →
        Real.exp (2 * η * Real.log (1 / (1 - (ms + ε)))) *
          ∫ y, Real.exp (θc c * (y - (ms - 3 * ε))) ∂(ν c) ≤ 1) ∧
      (∀ c, (∫ y, id y ∂(ν c)) < ms → ∀ ε, 0 < ε → ε ≤ εb →
        Real.exp (2 * η * Real.log (1 / (1 - (ms + ε)))) *
          ∫ y, (1 - y) * Real.exp (θc c * (y - (ms - 3 * ε))) ∂(ν c) ≤ 1 - (ms + ε)) := by
  classical
  have := Fintype.ofFinite α
  intro ms Δ cs
  have hma_lt : (∫ y, id y ∂(ν a)) < ms := sub_pos.mp ha
  have hma0 : 0 ≤ ∫ y, id y ∂(ν a) := (integral_id_mem_Icc_of_mem_unitLaws (hν.1 a)).1
  have hms0 : 0 < ms := lt_of_le_of_lt hma0 hma_lt
  have hms1 : ms < 1 := hν.2
  have hcs0 : 0 < cs := div_pos (by linarith) (by linarith)
  obtain ⟨hΔpos, hΔlow, -, hΔfin⟩ := Incognita.P006.kinf_bounds_of_gap_pos hν ha
  have hΔ0 : 0 < Δ := ENNReal.toReal_pos (hΔpos.trans_le hΔlow).ne' hΔfin
  obtain ⟨a', -, ha'_max⟩ :=
    Finset.exists_max_image Finset.univ (fun b ↦ ∫ y, id y ∂(ν b)) Finset.univ_nonempty
  have ha' : (∫ y, id y ∂(ν a')) = ms :=
    le_antisymm (le_ciSup (Finite.bddAbove_range (fun b ↦ ∫ y, id y ∂(ν b))) a')
      (ciSup_le fun b ↦ ha'_max b (Finset.mem_univ b))
  set sub := Finset.univ.filter fun c ↦ (∫ y, id y ∂(ν c)) < ms
  have hsub_ne : sub.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hma_lt⟩⟩
  set m₂ := sub.sup' hsub_ne fun c ↦ ∫ y, id y ∂(ν c)
  have hm₂_le : ∀ c, (∫ y, id y ∂(ν c)) < ms → (∫ y, id y ∂(ν c)) ≤ m₂ := fun c hc ↦
    Finset.le_sup' (f := fun c ↦ ∫ y, id y ∂(ν c)) (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)
  have hm₂_lt : m₂ < ms := (Finset.sup'_lt_iff _).mpr fun c hc ↦ (Finset.mem_filter.mp hc).2
  have hm₂0 : 0 ≤ m₂ := hma0.trans (hm₂_le a hma_lt)
  obtain ⟨θc, cθ, εθ, hcθ0, hεθ0, htilts⟩ := exists_tilt_moment_le_forall hν
  set εb := min (min ((ms - m₂) / 5) ((1 - ms) / 2)) (min (ms / 2) εθ)
  have hεb0 : 0 < εb := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) hεθ0)
  have hεb_gap : εb ≤ (ms - m₂) / 5 := (min_le_left _ _).trans (min_le_left _ _)
  have hεb_1 : εb ≤ (1 - ms) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεb_ms : εb ≤ ms / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεb_θ : εb ≤ εθ := (min_le_right _ _).trans (min_le_right _ _)
  set κ₀ := Real.log (1 / (1 - (ms + εb)))
  have hκ₀0 : 0 < κ₀ := Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  set η := min ((ms - (m₂ + εb)) / (2 * (m₂ + εb) + 1)) (cθ / (2 * κ₀))
  have hη0 : 0 < η := lt_min (div_pos (by linarith) (by linarith)) (div_pos hcθ0 (by positivity))
  have hη_r : 2 * η * (m₂ + εb) ≤ ms - (m₂ + εb) := by
    have h1 : η * (2 * (m₂ + εb) + 1) ≤ ms - (m₂ + εb) :=
      (le_div_iff₀ (by linarith)).mp (min_le_left _ _)
    nlinarith
  have hη_κ : 2 * η * κ₀ ≤ cθ := by
    have h1 : η * (2 * κ₀) ≤ cθ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  have hκ_le : ∀ ε, 0 < ε → ε ≤ εb → Real.log (1 / (1 - (ms + ε))) ≤ κ₀ := fun ε _ hε ↦
    Real.log_le_log (one_div_pos.mpr (by linarith))
      (one_div_le_one_div_of_le (by linarith) (by linarith))
  refine ⟨a', θc, m₂, εb, η, ha', hΔ0, hcs0, hm₂0, hεb0, hη0, hm₂_le, by linarith, by linarith,
    by linarith, fun c hc ↦ by linarith [hm₂_le c hc], hη_r, fun c hc ↦ (htilts c hc).1.le,
    fun c hc ε hε0 hεle ↦ ((htilts c hc).2 ε (hεle.trans hεb_θ) (ms + ε) η le_rfl hη0.le
      (by nlinarith [hκ_le ε hε0 hεle])).1,
    fun c hc ε hε0 hεle ↦ ((htilts c hc).2 ε (hεle.trans hεb_θ) (ms + ε) η le_rfl hη0.le
      (by nlinarith [hκ_le ε hε0 hεle])).2⟩

omit [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- [INC-P000, proof of Proposition `prop:dyA`, Step 2] Existence of a uniform rank `i₀ ≥ 1`
from which every batch satisfies (R1)–(R3), (T1)–(T4), `L_ℓ ≥ 1`, and `ω^dy_(ℓ+3) ≤ ξ`. -/
private lemma exists_hy_xsup_rank (g : Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x)
    (hg : Tendsto g.ratio atTop (𝓝 x)) (w₀ β : ℝ) {θ γ : ℕ → ℝ}
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1)
    (hθ₀ : Tendsto θ atTop (𝓝 0)) (hγ₀ : Tendsto γ atTop (𝓝 0))
    {ms Δ εb c₁ η ξ : ℝ}
    (hβ : 2 ≤ β) (hms0 : 0 < ms) (hms1 : ms + εb < 1) (hΔ0 : 0 < Δ)
    (hεb0 : 0 < εb) (hc₁0 : 0 < c₁) (hη0 : 0 < η) (hξ0 : 0 < ξ) :
    let xp := 2 * x
    let κ₀ := Real.log (1 / (1 - (ms + εb)))
    let z : ℕ → ℝ := fun ℓ ↦
      (1 - γ (ℓ + 2)) * g.ratio (ℓ + 1) ^ 2 * g.logEnd (ℓ + 2) - w₀ * κ₀
    let εs : ℕ → ℝ := fun ℓ ↦ min εb (c₁ * g.hyOmega (ℓ + 3))
    ∃ i₀ : ℕ, 1 ≤ i₀ ∧
      (∀ j, i₀ ≤ j → 2 ≤ g.imedEnd θ j ∧
        (2 * (Fintype.card α - 1 : ℕ) * g.netSize β (j + 1) : ℝ) ≤
          g.imedEnd θ j * Real.log (g.imedEnd θ j) ∧
        Fintype.card α * (g.netSize β (j + 1) + Fintype.card α) ≤
          g.t (j + 1) - g.imedEnd θ j) ∧
      (∀ j, i₀ ≤ j → g.ratio j ≤ xp) ∧
      (∀ j, i₀ ≤ j → 1 ≤ g.logEnd j) ∧
      (∀ j, i₀ ≤ j → 1 ≤ Real.log (1 / (1 - ms)) * g.logEnd j ^ (β - 1)) ∧
      (∀ j, i₀ ≤ j → 2 * xp ^ 3 ≤ (7 / 8 * Δ) * g.logEnd j ^ (β - 1)) ∧
      (∀ ℓ, i₀ ≤ ℓ → 2 * w₀ ≤ εs ℓ * g.netSize β (ℓ + 3)) ∧
      (∀ ℓ, i₀ ≤ ℓ → w₀ * κ₀ ≤ εs ℓ * (g.logEnd (ℓ + 1) / κ₀)) ∧
      (∀ ℓ, i₀ ≤ ℓ → Fintype.card α + 1 + 8 * xp ^ 2 * g.logEnd (ℓ + 4) / εb ^ 2 ≤
        g.netSize β (ℓ + 4)) ∧
      (∀ ℓ, i₀ ≤ ℓ → (1 + η) * g.logEnd (ℓ + 4) ≤ (1 + 2 * η) * z ℓ) ∧
      (∀ ℓ, i₀ ≤ ℓ → g.hyOmega (ℓ + 3) ≤ ξ) := by
  intro xp κ₀ z εs
  set c₂ := min εb c₁
  have hc₂0 : 0 < c₂ := lt_min hεb0 hc₁0
  have hxp0 : 0 < xp := by positivity
  have hκms0 : 0 < Real.log (1 / (1 - ms)) :=
    Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  have hκ₀0 : 0 < κ₀ := Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
  have hR2 := g.eventually_two_le_imedEnd_and_le_t_sub_imedEnd_of_tendsto hx hg
    ((eventually_ge_atTop 1).mono fun ℓ hℓ ↦ (hθ ℓ hℓ).1.le) hθ₀ β (Fintype.card α)
  have hR1 := g.eventually_ratio_le hg (show x < xp by linarith)
  have hL1 := g.tendsto_logEnd_atTop.eventually_ge_atTop (1 : ℝ)
  have hT1 := g.eventually_le_mul_logEnd_rpow (β := β) (by linarith) hκms0 1
  have hT2 := g.eventually_le_mul_logEnd_rpow (β := β) (by linarith)
    (by positivity : 0 < 7 / 8 * Δ) (2 * xp ^ 3)
  have hT4 : ∀ᶠ ℓ in atTop, Fintype.card α + 1 + 8 * xp ^ 2 * g.logEnd (ℓ + 4) / εb ^ 2 ≤
      g.netSize β (ℓ + 4) := by
    have h := (tendsto_add_atTop_nat 3).eventually
      (g.eventually_add_mul_logEnd_le_netSize hg (β := β) (by linarith)
        (by positivity : 0 ≤ 8 * xp ^ 2 / εb ^ 2) (Fintype.card α))
    exact h.mono fun ℓ hℓ ↦ by convert hℓ using 1; ring
  have hR3 : ∀ᶠ ℓ in atTop, (1 + η) * g.logEnd (ℓ + 4) ≤ (1 + 2 * η) * z ℓ := by
    have h := (tendsto_add_atTop_nat 2).eventually
      (g.eventually_threshold_ge (by linarith) hg hγ₀ hη0 (w₀ * κ₀))
    exact h.mono fun ℓ hℓ ↦ by simpa [z] using hℓ
  have hωξ : ∀ᶠ ℓ in atTop, g.hyOmega (ℓ + 3) ≤ ξ :=
    (tendsto_add_atTop_nat 3).eventually ((tendsto_order.1 g.tendsto_hyOmega).2 ξ hξ0 |>.mono
      fun _ h ↦ h.le)
  have hL34 : ∀ᶠ ℓ in atTop, w₀ * κ₀ * (xp ^ 2 * κ₀ / c₂) ≤ g.logEnd (ℓ + 3) ^ (3 / 4 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      (g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 3))).eventually_ge_atTop _
  have hLw : ∀ᶠ ℓ in atTop, 2 * w₀ * (xp ^ 2 / c₂) ≤ g.logEnd (ℓ + 3) :=
    (g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 3)).eventually_ge_atTop _
  have hall := (((((((((eventually_ge_atTop 1).and hR2).and hR1).and hL1).and hT1).and hT2).and
    hT4).and hR3).and hωξ).and (hL34.and hLw)
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp hall
  have hxp_all : ∀ j, i₀ ≤ j → g.ratio j ≤ xp := fun j hj ↦ (hi₀ j hj).1.1.1.1.1.1.1.2
  have hL1_all : ∀ j, i₀ ≤ j → 1 ≤ g.logEnd j := fun j hj ↦ (hi₀ j hj).1.1.1.1.1.1.2
  have hi₀1 : 1 ≤ i₀ := (hi₀ i₀ le_rfl).1.1.1.1.1.1.1.1.1
  have hεs_lo : ∀ ℓ, i₀ ≤ ℓ → c₂ * g.logEnd (ℓ + 3) ^ (-(1 / 4 : ℝ)) ≤ εs ℓ := fun ℓ hℓ ↦ by
    have hL3 : 1 ≤ g.logEnd (ℓ + 3) := hL1_all (ℓ + 3) (by omega)
    have h1 : c₂ * g.hyOmega (ℓ + 3) ≤ εs ℓ := le_min
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) (g.hyOmega_mem _).1.le).trans
        (mul_le_of_le_one_right hεb0.le (g.hyOmega_mem _).2))
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (g.hyOmega_mem _).1.le)
    have h2 := g.rpow_neg_quarter_le_hyOmega (ℓ + 3)
    rw [max_eq_left hL3] at h2
    exact (mul_le_mul_of_nonneg_left h2 hc₂0.le).trans h1
  refine ⟨i₀, hi₀1, fun j hj ↦ (hi₀ j hj).1.1.1.1.1.1.1.1.2, hxp_all, hL1_all,
    fun j hj ↦ (hi₀ j hj).1.1.1.1.1.2, fun j hj ↦ (hi₀ j hj).1.1.1.1.2, fun ℓ hℓ ↦ ?_,
    fun ℓ hℓ ↦ ?_, fun ℓ hℓ ↦ (hi₀ ℓ hℓ).1.1.1.2, fun ℓ hℓ ↦ (hi₀ ℓ hℓ).1.1.2,
    fun ℓ hℓ ↦ (hi₀ ℓ hℓ).1.2⟩
  · have hL3 : 1 ≤ g.logEnd (ℓ + 3) := hL1_all (ℓ + 3) (by omega)
    have hL2 : 1 ≤ g.logEnd (ℓ + 2) := hL1_all (ℓ + 2) (by omega)
    have hxp1 : g.logEnd (ℓ + 3) ≤ xp * g.logEnd (ℓ + 2) := by
      simpa using g.logEnd_add_le_pow_mul (by omega : 1 ≤ ℓ + 2) hxp0.le
        (fun j hj ↦ hxp_all j (by omega)) 1
    have hU : (g.logEnd (ℓ + 3) / xp) ^ 2 ≤ g.netSize β (ℓ + 3) := by
      have h1 : g.logEnd (ℓ + 3) / xp ≤ g.logEnd (ℓ + 2) := by rw [div_le_iff₀ hxp0]; linarith
      calc (g.logEnd (ℓ + 3) / xp) ^ 2 ≤ g.logEnd (ℓ + 2) ^ (2 : ℕ) :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = g.logEnd (ℓ + 2) ^ (2 : ℝ) := (Real.rpow_two _).symm
        _ ≤ g.logEnd (ℓ + 2) ^ β := Real.rpow_le_rpow_of_exponent_le hL2 hβ
        _ ≤ g.netSize β (ℓ + 3) := by rw [g.netSize_succ β (by omega)]; exact Nat.le_ceil _
    have hpow : g.logEnd (ℓ + 3) ≤ g.logEnd (ℓ + 3) ^ (-(1 / 4 : ℝ)) * g.logEnd (ℓ + 3) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add (by linarith)]
      calc g.logEnd (ℓ + 3) = g.logEnd (ℓ + 3) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL3 (by norm_num)
    have hlw := (hi₀ ℓ hℓ).2.2
    have h2 : 2 * w₀ ≤ c₂ / xp ^ 2 * g.logEnd (ℓ + 3) := by
      have := mul_le_mul_of_nonneg_left hlw (show 0 ≤ c₂ / xp ^ 2 by positivity)
      have heq : c₂ / xp ^ 2 * (2 * w₀ * (xp ^ 2 / c₂)) = 2 * w₀ := by field_simp
      linarith
    calc 2 * w₀ ≤ c₂ / xp ^ 2 * g.logEnd (ℓ + 3) := h2
      _ ≤ c₂ / xp ^ 2 * (g.logEnd (ℓ + 3) ^ (-(1 / 4 : ℝ)) * g.logEnd (ℓ + 3) ^ 2) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (c₂ * g.logEnd (ℓ + 3) ^ (-(1 / 4 : ℝ))) * (g.logEnd (ℓ + 3) / xp) ^ 2 := by ring
      _ ≤ εs ℓ * g.netSize β (ℓ + 3) := mul_le_mul (hεs_lo ℓ hℓ) hU (by positivity)
          (lt_min hεb0 (mul_pos hc₁0 (g.hyOmega_mem _).1)).le
  · have hL3 : 1 ≤ g.logEnd (ℓ + 3) := hL1_all (ℓ + 3) (by omega)
    have hxp2 : g.logEnd (ℓ + 3) ≤ xp ^ 2 * g.logEnd (ℓ + 1) := by
      simpa using g.logEnd_add_le_pow_mul (by omega : 1 ≤ ℓ + 1) hxp0.le
        (fun j hj ↦ hxp_all j (by omega)) 2
    have hlo : g.logEnd (ℓ + 3) / (xp ^ 2 * κ₀) ≤ g.logEnd (ℓ + 1) / κ₀ := by
      rw [div_le_div_iff₀ (by positivity) hκ₀0]; nlinarith
    have hpow : g.logEnd (ℓ + 3) ^ (3 / 4 : ℝ) =
        g.logEnd (ℓ + 3) ^ (-(1 / 4 : ℝ)) * g.logEnd (ℓ + 3) := by
      conv_rhs => rhs; rw [← Real.rpow_one (g.logEnd (ℓ + 3))]
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hl34 := (hi₀ ℓ hℓ).2.1
    have h2 : w₀ * κ₀ ≤ c₂ / (xp ^ 2 * κ₀) * g.logEnd (ℓ + 3) ^ (3 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hl34 (show 0 ≤ c₂ / (xp ^ 2 * κ₀) by positivity)
      have heq : c₂ / (xp ^ 2 * κ₀) * (w₀ * κ₀ * (xp ^ 2 * κ₀ / c₂)) = w₀ * κ₀ := by field_simp
      linarith
    calc w₀ * κ₀ ≤ c₂ / (xp ^ 2 * κ₀) * g.logEnd (ℓ + 3) ^ (3 / 4 : ℝ) := h2
      _ = (c₂ * g.logEnd (ℓ + 3) ^ (-(1 / 4 : ℝ))) * (g.logEnd (ℓ + 3) / (xp ^ 2 * κ₀)) := by
          rw [hpow]; ring
      _ ≤ εs ℓ * (g.logEnd (ℓ + 1) / κ₀) := mul_le_mul (hεs_lo ℓ hℓ) hlo (by positivity)
          (lt_min hεb0 (mul_pos hc₁0 (g.hyOmega_mem _).1)).le

open scoped Classical in
/-- [INC-P000, proof of Proposition `prop:dyA`, Step 3 (expectation), over all rounds] Combining
the pointwise decomposition (`hyAlg_ae_pullCount_le_max_add`), the uniform net block bound
(`exists_hy_net_block_sum_le`), and the failure-batch bound
(`sum_batch_mul_measure_not_accurate_and_not_rejected_le`) yields a constant `K₀` independent of
the horizon `j` and round `t` such that for every `j ≥ i₀` and every `t ∈ [t_(j+3), t_(j+4)]`,
`E_ν[N_a(t)] ≤ K₀ + φ max(H_(j+3), x_(j+3)² log t) / Δ`, for HY with the dyadic margins and any
`θ_ℓ → 0`, `γ_ℓ → 0` in their ranges. -/
lemma hyAlg_exists_integral_pullCount_le_of_one_lt [Nonempty α]
    (g : Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x) (hg : Tendsto g.ratio atTop (𝓝 x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β) {θ γ : ℕ → ℝ}
    (hθ : ∀ ℓ, 1 ≤ ℓ → θ ℓ ∈ Set.Ioc (0 : ℝ) 1) (hγ : ∀ ℓ, 1 ≤ ℓ → γ ℓ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hθ₀ : Tendsto θ atTop (𝓝 0)) (hγ₀ : Tendsto γ atTop (𝓝 0))
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a) {ξ : ℝ} (hξ : 0 < ξ) :
    let ms := ⨆ b, ∫ y, id y ∂(ν b)
    let Δ := (dInf unitLaws (ν a) ms).toReal
    let φ := (1 + ξ) * (1 + ξ / 4)
    ∃ (i₀ : ℕ) (K₀ : ℝ), 1 ≤ i₀ ∧ ∀ j, i₀ ≤ j → ∀ t, g.t (j + 3) ≤ t → t ≤ g.t (j + 4) →
      ∫ ω, (pullCount IT.action a t ω : ℝ)
        ∂(trajMeasure (hyAlg w₀ β g.hyOmega θ γ g : Algorithm Unit α ℝ)
          (Environment.bandit ν)) ≤
        K₀ + φ * max (⨆ r : Finset.Icc 1 (j + 3), g.ratio ((r : ℕ) - 1) ^ 2 * g.logEnd r)
          (g.ratio (j + 3) ^ 2 * Real.log t) / Δ := by
  intro ms Δ φ
  set P := trajMeasure (hyAlg w₀ β g.hyOmega θ γ g : Algorithm Unit α ℝ) (Environment.bandit ν)
  set cs := (2 - ms) / (1 - ms)
  obtain ⟨a', θc, m₂, εb, η, ha', hΔ0, hcs0, hm₂0, hεb0, hη0, hm₂_le, h2εb1, h2εbms, hm₂εb,
    hsubεb, hηr, hθ0, hΦ, hΨ⟩ := exists_hy_xsup_constants hν ha
  change 0 < Δ at hΔ0; change 0 < cs at hcs0; change 2 * εb ≤ 1 - ms at h2εb1
  change 2 * εb ≤ ms at h2εbms; change m₂ + εb < ms - 2 * εb at hm₂εb
  set c₁ := Δ / (16 * cs)
  have hc₁0 : 0 < c₁ := by positivity
  set xp := 2 * x
  have hxp0 : 0 < xp := by positivity
  have hma_lt : (∫ y, id y ∂(ν a)) < ms := sub_pos.mp ha
  have hK : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr
    ⟨a, a', fun h ↦ hma_lt.ne (by rw [h]; exact ha')⟩
  have hms0 : 0 < ms := lt_of_le_of_lt (integral_id_mem_Icc_of_mem_unitLaws (hν.1 a)).1 hma_lt
  set κ₀ := Real.log (1 / (1 - (ms + εb)))
  set z : ℕ → ℝ := fun ℓ ↦
    (1 - γ (ℓ + 2)) * g.ratio (ℓ + 1) ^ 2 * g.logEnd (ℓ + 2) - w₀ * κ₀
  set εs : ℕ → ℝ := fun ℓ ↦ min εb (c₁ * g.hyOmega (ℓ + 3))
  set u : ℕ → ℝ := fun ℓ ↦ g.logEnd (ℓ + 1) / Real.log (1 / (1 - (ms + εs ℓ)))
  set k : ℕ → ℕ := fun i ↦ ⌊(1 / 4 : ℝ) * Real.logb 2 (max (g.logEnd (i + 3)) 1)⌋₊
  obtain ⟨i₀, hi₀1, hR2, hR1, hL1, hT1, hT2, hT3a, hT3b, hT4, hR3, hωξ⟩ :=
    exists_hy_xsup_rank g hx hg w₀ β hθ hθ₀ hγ₀ hβ hms0 (by linarith) hΔ0 hεb0 hc₁0 hη0 hξ
  have hxp_pow : ∀ ℓ, i₀ ≤ ℓ → ∀ r d, ℓ ≤ r → g.logEnd (r + d) ≤ xp ^ d * g.logEnd r :=
    fun ℓ hℓ r d hr ↦ g.logEnd_add_le_pow_mul (by omega) hxp0.le (fun j hj ↦ hR1 j (by omega)) d
  have hz_pos : ∀ ℓ, i₀ ≤ ℓ → 0 < z ℓ := fun ℓ hℓ ↦ by
    have h1 := hR3 ℓ hℓ
    have h2 : 0 < (1 + η) * g.logEnd (ℓ + 4) := mul_pos (by linarith) (g.logEnd_pos (by omega))
    nlinarith
  obtain ⟨Rblk, -, hRblk⟩ := exists_hy_net_block_sum_le
    (alg := (hyAlg w₀ β g.hyOmega θ γ g : Algorithm Unit α ℝ)) hν g hβ hεb0 hc₁0 hη0 hxp0 z a' a
    θc ha' (by linarith) hm₂0 h2εbms hηr hθ0 hΦ hΨ hi₀1 hL1
    (fun ℓ hℓ ↦ hxp_pow ℓ hℓ ℓ 3 le_rfl) (fun ℓ hℓ ↦ hxp_pow ℓ hℓ (ℓ + 1) 2 (by omega)) hz_pos hR3
  obtain ⟨Sfail, hSfail⟩ := exists_sub_rpow_le (xp := xp) hβ hεb0
  set Rfail := 4 * (Fintype.card α : ℝ) / (1 - Real.exp (-(2 * εb ^ 2))) / 2 * Real.exp Sfail +
    (1 + (Fintype.card α : ℝ)) * ((4 + 2 * κ₀) * Real.exp (2 * (1 + 2 * η))) *
      (2 / η * Real.exp (η / 2) * (2 * (4 * β) / (Real.exp 1 * η)) ^ (4 * β))
  refine ⟨i₀, (g.t (i₀ + 3) : ℝ) + Fintype.card α + 2 * Rblk + Rfail, hi₀1, fun j hj t ht1 ht2 ↦ ?_⟩
  set E : ℕ → Set (ℕ → Round Unit α ℝ) := fun i ↦ {ω | ¬ (
    (∀ r, i + 1 ≤ r → r ≤ i + 3 → ∀ c, g.netSize β r ≤ 2 * pullCount IT.action c (g.t r) ω →
      |HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t r) ω) (g.t r) c -
        ∫ y, id y ∂(ν c)| ≤ εs i) ∧
    ¬ (2 * pullCount IT.action a' (g.t (i + 3)) ω < g.netSize β (i + 3) ∧
      ENNReal.ofReal (z i) ≤ (pullCount IT.action a' (g.t (i + 2)) ω : ℝ≥0∞) *
        HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (i + 2)) ω) (g.t (i + 2)) a'
          (m₂ + εs i)) ∧
    (∀ c, (∫ y, id y ∂(ν c)) < ms →
      ¬ (2 * pullCount IT.action c (g.t (i + 3)) ω < g.netSize β (i + 3) ∧
        ENNReal.ofReal (z i) ≤ (pullCount IT.action c (g.t (i + 2)) ω : ℝ≥0∞) *
          HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (i + 2)) ω) (g.t (i + 2)) c
            (ms + εs i) ∧
        ms - 3 * εs i ≤ HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t (i + 3)) ω)
          (g.t (i + 3)) c)) ∧
    ¬ (u i ≤ pullCount IT.action a (g.t (i + 3)) ω ∧
      HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (i + 3)) ω) (g.t (i + 3)) a
        (ms - 2 * εs i) < ENNReal.ofReal ((dInf unitLaws (ν a) (ms - 2 * εs i)).toReal - εs i)) ∧
    ¬ (u i ≤ pullCount IT.action a (g.t (i + 2)) ω ∧
      ENNReal.ofReal ((dInf unitLaws (ν a) (ms + εs i)).toReal + εs i) < HY.pseudoKinf 0
        (history IT.obs IT.action IT.feedback (g.t (i + 2)) ω) (g.t (i + 2)) a (ms + εs i)))}
  set F : ℕ → Set (ℕ → Round Unit α ℝ) := fun i ↦ {ω | ¬ (
    (∀ r, i + 2 ≤ r → r ≤ i + 3 → ∀ c, g.netSize β r ≤ 2 * pullCount IT.action c (g.t r) ω →
      |HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t r) ω) (g.t r) c -
        ∫ y, id y ∂(ν c)| ≤ εb) ∧
    ¬ (2 * pullCount IT.action a' (g.t (i + 3)) ω < g.netSize β (i + 3) ∧
      ENNReal.ofReal (z i) ≤ (pullCount IT.action a' (g.t (i + 2)) ω : ℝ≥0∞) *
        HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (i + 2)) ω) (g.t (i + 2)) a'
          (m₂ + εb)) ∧
    (∀ c, (∫ y, id y ∂(ν c)) < ms →
      ¬ (2 * pullCount IT.action c (g.t (i + 3)) ω < g.netSize β (i + 3) ∧
        ENNReal.ofReal (z i) ≤ (pullCount IT.action c (g.t (i + 2)) ω : ℝ≥0∞) *
          HY.pseudoKinf 0 (history IT.obs IT.action IT.feedback (g.t (i + 2)) ω) (g.t (i + 2)) c
            (ms + εb) ∧
        ms - 3 * εb ≤ HY.pseudoMean 0 (history IT.obs IT.action IT.feedback (g.t (i + 3)) ω)
          (g.t (i + 3)) c)))}
  set Hj := ⨆ r : Finset.Icc 1 (j + 3), g.ratio ((r : ℕ) - 1) ^ 2 * g.logEnd r
  set Ht := max Hj (g.ratio (j + 3) ^ 2 * Real.log t)
  set M := (Fintype.card α : ℝ) + φ * Ht / Δ
  have hk_mono : Monotone k := fun r s hrs ↦
    Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le (by norm_num)
      (lt_of_lt_of_le one_pos (le_max_right _ _))
      (max_le_max_right 1 (g.logEnd_monotone (by omega)))) (by norm_num))
  have hU_mono : Monotone fun l ↦ (g.netSize β (l + 4) : ℝ) := fun r s hrs ↦ by
    rw [Nat.cast_le, show r + 4 = r + 3 + 1 by omega, show s + 4 = s + 3 + 1 by omega,
      g.netSize_succ β (by omega), g.netSize_succ β (by omega)]
    exact Nat.ceil_le_ceil (Real.rpow_le_rpow (g.logEnd_nonneg _)
      (g.logEnd_monotone (by omega)) (by linarith))
  obtain ⟨blkM, hblk_int, hblk_nn, hblk_dom, hblk_eq⟩ :=
    exists_measurable_block_envelope (P := P) hk_mono hU_mono (fun _ ↦ Nat.cast_nonneg _) E i₀
      (j + 1)
  have hblk_le : ∫ ω, blkM ω ∂P ≤ Rblk := hblk_eq.le.trans (hRblk (j + 1) (by omega))
  let failTerm (i : ℕ) (ω : ℕ → Round Unit α ℝ) : ℝ :=
    (toMeasurable P (F i)).indicator (fun _ ↦ ((g.t (i + 4) : ℝ) - g.t (i + 3))) ω
  have hfailTerm_nn : ∀ i ω, 0 ≤ failTerm i ω := fun i ω ↦
    Set.indicator_nonneg (fun _ _ ↦ sub_nonneg.mpr
      (by exact_mod_cast g.strictMono.monotone (show i + 3 ≤ i + 4 by omega))) ω
  let failM (ω : ℕ → Round Unit α ℝ) : ℝ := ∑ i ∈ Finset.Ico i₀ (j + 1), failTerm i ω
  have hfail_int : Integrable failM P ∧ ∫ ω, failM ω ∂P ≤ Rfail := by
    have h1 : ∀ i ∈ Finset.Ico i₀ (j + 1), Integrable (failTerm i) P :=
      fun _ _ ↦ (integral_indicator_toMeasurable _ _).1
    refine ⟨integrable_finsetSum _ h1, ?_⟩
    rw [integral_finsetSum _ h1]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun _ _ ↦
      (integral_indicator_toMeasurable _ _).2)) ?_
    exact sum_batch_mul_measure_not_accurate_and_not_rejected_le hν g (by linarith) z a' θc hεb0
      hη0 ha' (by linarith) (by linarith) hηr hθ0 (fun c hc ↦ hΦ c hc εb hεb0 le_rfl)
      (fun c hc ↦ hΨ c hc εb hεb0 le_rfl) (fun ℓ hℓ ↦ hz_pos ℓ (Finset.mem_Ico.mp hℓ).1)
      (fun ℓ hℓ ↦ hR3 ℓ (Finset.mem_Ico.mp hℓ).1)
      (fun ℓ hℓ ↦ hxp_pow ℓ (Finset.mem_Ico.mp hℓ).1 (ℓ + 1) 3 (by omega)) hSfail
  have hae : ∀ᵐ ω ∂P, (pullCount IT.action a t ω : ℝ) ≤
      ((g.t (i₀ + 3) : ℝ) + M) + 2 * blkM ω + failM ω := by
    filter_upwards [hyAlg_ae_pullCount_le_max_add w₀ β hw₀ g.hyOmega θ γ g hK hν] with ω hdec
    have hstep_at : ∀ i, i₀ ≤ i → i ≤ j → ∀ s, g.t (i + 3) ≤ s → s ≤ g.t (i + 4) →
        g.ratio (i + 3) ^ 2 * Real.log s ≤ Ht →
        (pullCount IT.action a s ω : ℝ) ≤
          max (max (pullCount IT.action a (g.t (i + 3)) ω : ℝ) M) (2 * blkM ω) +
            failTerm i ω := by
      intro i hi1 hi2 s hs1 hs2 hsH
      have hεi0 : 0 < εs i := lt_min hεb0 (mul_pos hc₁0 (g.hyOmega_mem _).1)
      have hεi_le : εs i ≤ εb := min_le_left _ _
      have hεi_ω : εs i ≤ g.hyOmega (i + 3) * Δ / (16 * cs) := by
        calc εs i ≤ c₁ * g.hyOmega (i + 3) := min_le_right _ _
          _ = g.hyOmega (i + 3) * Δ / (16 * cs) := by ring
      obtain ⟨-, hD78, hDinv, -, hKp_le⟩ := dInf_shift_bounds_of_gap_pos hν ha
        (g.hyOmega_mem (i + 3)).1 (g.hyOmega_mem (i + 3)).2 hεi0 (by linarith) hεi_ω
      set Di := (dInf unitLaws (ν a) (ms - 2 * εs i)).toReal - εs i
      set Kpi := (dInf unitLaws (ν a) (ms + εs i)).toReal
      have hDi0 : 0 < Di := by linarith
      have hκi_ge : Real.log (1 / (1 - ms)) ≤ Real.log (1 / (1 - (ms + εs i))) :=
        Real.log_le_log (one_div_pos.mpr (by linarith))
          (one_div_le_one_div_of_le (by linarith) (by linarith))
      have hκi_le : Real.log (1 / (1 - (ms + εs i))) ≤ κ₀ :=
        Real.log_le_log (one_div_pos.mpr (by linarith))
          (one_div_le_one_div_of_le (by linarith) (by linarith))
      have hκi0 : 0 < Real.log (1 / (1 - (ms + εs i))) :=
        Real.log_pos (by rw [one_lt_div (by linarith)]; linarith)
      have hraw := hdec i (by omega) (fun r hr1 hr2 ↦ ⟨(hθ r (by omega)).1.le,
          (g.hyOmega_mem r).1.le, hR2 r (by omega)⟩) (hγ _ (by omega)).1.le
        (εs i) εb m₂ (z i) Di Kpi xp (u i) a' a hεi0 hεb0 hDi0 ENNReal.toReal_nonneg
        ha' hma_lt hm₂_le (by linarith) (by linarith) (fun c hc ↦ by linarith [hsubεb c hc])
        (hT3a i hi1) (by simp only [z]; nlinarith)
        ((hT1 (i + 1) (by omega)).trans (mul_le_mul_of_nonneg_right hκi_ge
          (Real.rpow_nonneg (g.logEnd_nonneg _) _)))
        ((hT1 (i + 2) (by omega)).trans (mul_le_mul_of_nonneg_right hκi_ge
          (Real.rpow_nonneg (g.logEnd_nonneg _) _)))
        le_rfl ((mul_le_mul_of_nonneg_left hκi_le hw₀).trans ((hT3b i hi1).trans
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (g.logEnd_nonneg _) hκi0 hκi_le)
            hεi0.le)))
        (hKp_le.trans (mul_le_mul_of_nonneg_right
          (by linarith [g.hyOmega_anti (by omega : 1 ≤ i + 2) (by omega : i + 2 ≤ i + 3)]) hDi0.le))
        ((hT2 (i + 2) (by omega)).trans (mul_le_mul_of_nonneg_right hD78
          (Real.rpow_nonneg (g.logEnd_nonneg _) _)))
        (hR1 (i + 2) (by omega)) (hR1 (i + 3) (by omega))
        (by linarith) hm₂εb hsubεb
        ((hT3a i hi1).trans (mul_le_mul_of_nonneg_right hεi_le (Nat.cast_nonneg _)))
        (by simp only [z]; linarith) (hT4 i hi1) s hs1 hs2
      have hplan : (Fintype.card α : ℝ) + (1 + g.hyOmega (i + 3)) * g.ratio (i + 3) ^ 2 *
          Real.log s / Di ≤ M := by
        have := plan_le_phi_mul hΔ0 hcs0 (g.hyOmega_mem (i + 3)).1.le (hωξ i hi1) hDi0
          (min_le_right _ _) hDinv (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg s)) hsH
        have heq : (1 + g.hyOmega (i + 3)) * g.ratio (i + 3) ^ 2 * Real.log s / Di =
            (1 + g.hyOmega (i + 3)) * (g.ratio (i + 3) ^ 2 * Real.log s) / Di := by ring
        linarith
      have hnet : (if ω ∉ E i then (0 : ℝ) else 2 * (g.netSize β (i + 4) : ℝ)) ≤ 2 * blkM ω := by
        have hind := hblk_dom ω i (Finset.mem_Ico.mpr ⟨hi1, by omega⟩)
        by_cases hEi : ω ∈ E i
        · rw [ite_eq_right (not_not.mpr hEi)]; rw [ite_eq_left hEi] at hind; linarith
        · rw [ite_eq_left hEi]; linarith [hblk_nn ω]
      have hfail : (if ω ∉ F i then (0 : ℝ) else ((s - g.t (i + 3) : ℕ) : ℝ)) ≤
          failTerm i ω := by
        have hsub_le : ((s - g.t (i + 3) : ℕ) : ℝ) ≤ (g.t (i + 4) : ℝ) - g.t (i + 3) := by
          rw [Nat.cast_sub hs1]
          exact sub_le_sub_right (by exact_mod_cast hs2) _
        by_cases hFi : ω ∈ F i
        · rw [ite_eq_right (not_not.mpr hFi)]
          simpa [failTerm, Set.indicator_of_mem (subset_toMeasurable P _ hFi)] using hsub_le
        · rw [ite_eq_left hFi]
          exact hfailTerm_nn i ω
      refine hraw.trans (add_le_add (max_le_max (max_le_max le_rfl hplan) ?_) ?_)
      · simpa only [E, Set.mem_ofPred_eq, not_not] using hnet
      · simpa only [F, Set.mem_ofPred_eq, not_not] using hfail
    have hstep : ∀ i, i₀ ≤ i → i < j →
        (pullCount IT.action a (g.t (i + 4)) ω : ℝ) ≤
          max (max (pullCount IT.action a (g.t (i + 3)) ω : ℝ) M) (2 * blkM ω) +
            failTerm i ω := fun i hi1 hi2 ↦
      hstep_at i hi1 hi2.le (g.t (i + 4)) (g.strictMono.monotone (by omega)) le_rfl
        ((le_ciSup (f := fun r : Finset.Icc 1 (j + 3) ↦ g.ratio ((r : ℕ) - 1) ^ 2 * g.logEnd r)
          (Finite.bddAbove_range _) ⟨i + 4, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).trans
          (le_max_left _ _))
    have hit := le_max_add_sum_of_step (N := fun i ↦ (pullCount IT.action a (g.t (i + 3)) ω : ℝ))
      (S := fun i ↦ failTerm i ω)
      (M := M) (Y := 2 * blkM ω) (i₀ := i₀) (j := j)
      (fun i ↦ hfailTerm_nn i ω) hstep j hj le_rfl
    have hlast := hstep_at j hj le_rfl t ht1 ht2 (le_max_right _ _)
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.Ico i₀ j, failTerm i ω :=
      Finset.sum_nonneg fun i _ ↦ hfailTerm_nn i ω
    have hcomb : (pullCount IT.action a t ω : ℝ) ≤
        max (max (pullCount IT.action a (g.t (i₀ + 3)) ω : ℝ) M) (2 * blkM ω) + failM ω := by
      have hfail_eq : failM ω = (∑ i ∈ Finset.Ico i₀ j, failTerm i ω) + failTerm j ω :=
        Finset.sum_Ico_succ_top hj _
      rw [hfail_eq]
      have h1 : max (max (pullCount IT.action a (g.t (j + 3)) ω : ℝ) M) (2 * blkM ω) ≤
          max (max (pullCount IT.action a (g.t (i₀ + 3)) ω : ℝ) M) (2 * blkM ω) +
            ∑ i ∈ Finset.Ico i₀ j, failTerm i ω :=
        max_le (max_le hit (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
          (le_add_of_nonneg_right hsum_nn)))
          (le_trans (le_max_right _ _) (le_add_of_nonneg_right hsum_nn))
      linarith
    have hNi₀ : (pullCount IT.action a (g.t (i₀ + 3)) ω : ℝ) ≤ g.t (i₀ + 3) := by
      exact_mod_cast pullCount_le a (g.t (i₀ + 3)) ω
    have hHj0 : 0 ≤ Hj := le_trans (mul_nonneg (sq_nonneg _) (g.logEnd_nonneg _))
      (le_ciSup (f := fun r : Finset.Icc 1 (j + 3) ↦ g.ratio ((r : ℕ) - 1) ^ 2 * g.logEnd r)
        (Finite.bddAbove_range _) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)
    have hHt0 : 0 ≤ Ht := hHj0.trans (le_max_left _ _)
    have hM0 : 0 ≤ M := add_nonneg (Nat.cast_nonneg _) (by positivity)
    have hmax : max (max (pullCount IT.action a (g.t (i₀ + 3)) ω : ℝ) M) (2 * blkM ω) ≤
        ((g.t (i₀ + 3) : ℝ) + M) + 2 * blkM ω := by
      refine max_le (max_le ?_ ?_) ?_ <;> linarith [hblk_nn ω]
    exact hcomb.trans (add_le_add hmax le_rfl)
  have h12 : Integrable (fun ω ↦ ((g.t (i₀ + 3) : ℝ) + M) + 2 * blkM ω) P :=
    (integrable_const _).add (hblk_int.const_mul 2)
  have hint := integral_mono_ae (integrable_pullCount IT.measurable_action a t)
    (h12.add hfail_int.1) hae
  dsimp only [Pi.add_apply] at hint
  have hrhs_eq : ∫ ω, (((g.t (i₀ + 3) : ℝ) + M) + 2 * blkM ω + failM ω) ∂P =
      ((g.t (i₀ + 3) : ℝ) + M) + 2 * (∫ ω, blkM ω ∂P) + ∫ ω, failM ω ∂P := by
    rw [integral_add h12 hfail_int.1, integral_add (integrable_const _) (hblk_int.const_mul 2),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  linarith [hfail_int.2]

/-- [INC-P000, Proposition `prop:dyA`, at the batch ends] On a grid with `x_ℓ → x > 1`, for every
`w₀ ≥ 0`, `β ≥ 2`, every instance `ν ∈ 𝒫` and every sub-optimal arm `a`, HY with the default
parameters satisfies `limsup_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ ≤ x² / 𝒦_inf(ν_a, m⋆)`. The hypothesis
`2 ≤ Fintype.card α` is not needed separately, as it follows from `0 < Bandits.gap ν a`. -/
lemma hy_eventually_div_logEnd_lt_of_one_lt [Nonempty α]
    (g : Grid (Fintype.card α)) {x : ℝ} (hx : 1 < x) (hg : Tendsto g.ratio atTop (𝓝 x))
    {w₀ β : ℝ} (hw₀ : 0 ≤ w₀) (hβ : 2 ≤ β)
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < Bandits.gap ν a)
    {c : ℝ} (hc : x ^ 2 / (dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal < c) :
    ∀ᶠ ℓ in atTop, (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
      ∂(trajMeasure (hy w₀ β g : Algorithm Unit α ℝ) (Environment.bandit ν))) /
        Real.log (g.t ℓ) < c := by
  set ms := ⨆ b, ∫ y, id y ∂(ν b)
  set Δ := (dInf unitLaws (ν a) ms).toReal
  obtain ⟨hΔpos, hΔlow, -, hΔfin⟩ := Incognita.P006.kinf_bounds_of_gap_pos hν ha
  have hΔ0 : 0 < Δ := ENNReal.toReal_pos (hΔpos.trans_le hΔlow).ne' hΔfin
  set q := c * Δ / x ^ 2
  have hq1 : 1 < q := by
    rw [one_lt_div (by positivity)]
    have := (div_lt_iff₀ hΔ0).mp hc
    linarith
  set ξ := min 1 ((q - 1) / 3)
  have hξ0 : 0 < ξ := lt_min one_pos (by linarith)
  have hξ1 : ξ ≤ 1 := min_le_left _ _
  have hξq : ξ ≤ (q - 1) / 3 := min_le_right _ _
  set φ := (1 + ξ) * (1 + ξ / 4)
  have hφ_lt : φ * x ^ 2 / Δ < c := by
    have hφq : φ < q := by dsimp only [φ]; nlinarith
    rw [div_lt_iff₀ hΔ0]
    have := (lt_div_iff₀ (show 0 < x ^ 2 by positivity)).mp hφq
    linarith
  obtain ⟨i₀, K₀, hi₀1, hbd⟩ :=
    hyAlg_exists_integral_pullCount_le_of_one_lt g hx hg hw₀ hβ
      (fun ℓ _ ↦ g.hyTheta_mem ℓ) (fun ℓ _ ↦ g.hyGamma_mem ℓ) g.tendsto_hyTheta g.tendsto_hyGamma
      hν ha hξ0
  have hmax_tend : Tendsto (fun n ↦
      max ((⨆ r : Finset.Icc 1 n, g.ratio ((r : ℕ) - 1) ^ 2 * g.logEnd r) / g.logEnd n)
        (g.ratio n ^ 2)) atTop (𝓝 (x ^ 2)) := by
    simpa using (g.tendsto_iSup_ratio_sq_mul_logEnd_div hg).max (hg.pow 2)
  have htend : Tendsto (fun n ↦ K₀ / g.logEnd n +
      φ / Δ * max ((⨆ r : Finset.Icc 1 n, g.ratio ((r : ℕ) - 1) ^ 2 * g.logEnd r) / g.logEnd n)
        (g.ratio n ^ 2)) atTop (𝓝 (0 + φ / Δ * x ^ 2)) :=
    (tendsto_const_nhds.div_atTop g.tendsto_logEnd_atTop).add (hmax_tend.const_mul (φ / Δ))
  rw [zero_add, div_mul_eq_mul_div] at htend
  filter_upwards [eventually_ge_atTop (i₀ + 3), (tendsto_order.1 htend).2 c hφ_lt] with n hn hlt
  have hlog : 0 < g.logEnd n := g.logEnd_pos (by omega)
  have hbdn := hbd (n - 3) (by omega) (g.t n) (by rw [Nat.sub_add_cancel (by omega)])
    (g.strictMono.monotone (by omega))
  rw [Nat.sub_add_cancel (by omega)] at hbdn
  have hdiv_max : max (⨆ r : Finset.Icc 1 n, g.ratio ((r : ℕ) - 1) ^ 2 * g.logEnd r)
      (g.ratio n ^ 2 * g.logEnd n) / g.logEnd n =
      max ((⨆ r : Finset.Icc 1 n, g.ratio ((r : ℕ) - 1) ^ 2 * g.logEnd r) / g.logEnd n)
        (g.ratio n ^ 2) := by
    rw [← max_div_div_right hlog.le, mul_div_cancel_right₀ _ hlog.ne']
  calc (∫ ω, (pullCount IT.action a (g.t n) ω : ℝ)
        ∂(trajMeasure (hy w₀ β g : Algorithm Unit α ℝ) (Environment.bandit ν))) / Real.log (g.t n)
      ≤ (K₀ + φ * max (⨆ r : Finset.Icc 1 n, g.ratio ((r : ℕ) - 1) ^ 2 * g.logEnd r)
          (g.ratio n ^ 2 * g.logEnd n) / Δ) / g.logEnd n := div_le_div_of_nonneg_right hbdn hlog.le
    _ = K₀ / g.logEnd n + φ / Δ *
          (max (⨆ r : Finset.Icc 1 n, g.ratio ((r : ℕ) - 1) ^ 2 * g.logEnd r)
            (g.ratio n ^ 2 * g.logEnd n) / g.logEnd n) := by ring
    _ = K₀ / g.logEnd n + φ / Δ *
          max ((⨆ r : Finset.Icc 1 n, g.ratio ((r : ℕ) - 1) ^ 2 * g.logEnd r) / g.logEnd n)
            (g.ratio n ^ 2) := by rw [hdiv_max]
    _ < c := hlt

end Incognita.BatchedBandits
