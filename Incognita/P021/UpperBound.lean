/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P021.RobustRun

/-! # P021, thm:main (ii) and (iii): the upper bounds

[INC-P021, Theorem `thm:main`(ii) and (iii)] (paper `P021-price-of-unknown-drift`), from the
inequality `exists_pulls_le`.

## Main statements

* `transfer_robust`: Robust-Transfer belongs to the class of its profile (Step 1).
* `upper_bound`: the bound in probability (Step 4).
* `upper_bound_mean`: the bound in expectation (Step 5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Bandits Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal Topology

namespace Incognita.P021

/-! ### Tools -/

/-- A positive number of `[0, ∞]` is at least some positive real. -/
lemma exists_pos_ofReal_le {e : ℝ≥0∞} (he : 0 < e) : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ e := by
  obtain ⟨δ, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he
  exact ⟨δ, by exact_mod_cast h1, by rw [ENNReal.ofReal_coe_nnreal]; exact h2.le⟩

/-- The probability that a finite variable exceeds `δ log T` tends to `0`. -/
lemma tendsto_measure_mul_log_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {G : Ω → ℝ≥0∞} (hG : Measurable G) (hfin : ∀ᵐ ω ∂P, G ω < ∞) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun T : ℕ ↦ P {ω | ENNReal.ofReal (δ * Real.log T) < G ω}) atTop (𝓝 0) := by
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
    (As := fun T : ℕ ↦ {ω | ENNReal.ofReal (δ * Real.log T) < G ω}) MeasurableSet.empty
    (fun T ↦ measurableSet_lt measurable_const hG) ?_
  · simpa using h
  filter_upwards [hfin] with ω hω
  have h1 : Tendsto (fun T : ℕ ↦ δ * Real.log T) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hδ
  filter_upwards [h1.eventually_ge_atTop (G ω).toReal] with T hT
  simpa using ENNReal.le_ofReal_iff_toReal_le hω.ne (ENNReal.toReal_nonneg.trans hT) |>.2 hT

/-- From `n ≤ x L + y` with `x ≤ d + z` to `(n/L - d)_+ ≤ z + y/L`. -/
lemma ofReal_div_sub_le {n : ℕ} {L x d z : ℝ} {y : ℝ≥0∞} (hL : 0 < L) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxd : x ≤ d + z) (h : (n : ℝ≥0∞) ≤ ENNReal.ofReal (x * L) + y) :
    ENNReal.ofReal (n / L - d) ≤ ENNReal.ofReal z + y / ENNReal.ofReal L := by
  rcases eq_or_ne y ∞ with rfl | hy
  · simp [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
  have hy0 : 0 ≤ y.toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hy, ← ENNReal.ofReal_add (by positivity) hy0,
    ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [← ENNReal.ofReal_toReal hy, ← ENNReal.ofReal_div_of_pos hL,
    ← ENNReal.ofReal_add hz (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (n : ℝ) / L ≤ x + y.toReal / L := by
    rw [div_le_iff₀ hL, add_mul, div_mul_cancel₀ _ hL.ne']
    exact h
  linarith

section Tools

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {M : ℕ}
  {β : α → (Fin M → ℝ) → ℝ} {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ} {a : α}
  {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}

omit [Fintype α] [MeasurableSingletonClass α] in
/-- `D_a(N'_a(T)/log T)` is a measurable function of the data. -/
lemma measurable_robustConstant_ratio (β : α → (Fin M → ℝ) → ℝ) (ν : Kernel α ℝ)
    (ν' : Kernel (α × Fin M) ℝ) (a : α) (T : ℕ) :
    Measurable fun x : Source (α × Fin M) × (Fin T → α × ℝ) ↦
      robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T) :=
  (measurable_of_countable fun n : Fin M → ℕ ↦
    robustConstant β ν ν' a fun i ↦ n i / Real.log T).comp
    (Measurable.of_eval fun i ↦
      (measurable_pi_apply (a, i)).comp (measurable_fst.comp measurable_fst))

omit [Fintype α] [MeasurableSingletonClass α] in
/-- [INC-P021, proof of Theorem `thm:main`(ii), Step 2] Under ass:regular, outside an event of
probability at most `δ`, the sizes of the sources where the profile may jump are at most
`B log T`. -/
lemma exists_tight_level [IsMarkovKernel ν] [IsMarkovKernel ν'] (hρ : ∀ T, Measurable (ρ T))
    (π : ℕ → PriorDataAlgorithm (Source (α × Fin M)) α) (hreg : IsTightOrNoJump β ν ν' ρ a) {δ : ℝ}
    (hδ : 0 < δ) : ∃ (J : Finset (Fin M)) (B : ℝ), 0 < B ∧
      (∀ i ∈ J, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)) ∧
      ∀ T : ℕ, 2 ≤ T → sourceGame ν' ρ ν π T
        {x | ¬ ∀ i ∉ J, (sourceCount (a, i) x.1 : ℝ) / Real.log T ≤ B} ≤ ENNReal.ofReal δ := by
  classical
  have hB : ∀ i, ∃ B : ℝ, ¬ NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0) →
      ∀ T : ℕ, 2 ≤ T → sourceGame ν' ρ ν π T
        {x | B < sourceCount (a, i) x.1 / Real.log T} ≤ ENNReal.ofReal (δ / (M + 1)) := fun i ↦ by
    by_cases hi : NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)
    · exact ⟨0, fun h ↦ absurd hi h⟩
    · obtain ⟨B, -, hB⟩ := P016.exists_level_of_hasTightRatio_stack (ν := ν) hρ π
        ((hreg i).resolve_right hi) (show 0 < δ / (M + 1) by positivity)
      exact ⟨B, fun _ ↦ hB⟩
  choose B hB using hB
  refine ⟨Finset.univ.filter fun i ↦ NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0),
    1 + ∑ i, |B i|, by positivity, fun i hi ↦ (Finset.mem_filter.1 hi).2, fun T hT ↦ ?_⟩
  have hsub : {x : Source (α × Fin M) × (Fin T → α × ℝ) | ¬ ∀ i ∉ Finset.univ.filter fun i ↦
      NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0),
        (sourceCount (a, i) x.1 : ℝ) / Real.log T ≤ 1 + ∑ i, |B i|} ⊆
      ⋃ i ∈ Finset.univ.filter fun i ↦
        ¬ NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0),
          {x | B i < sourceCount (a, i) x.1 / Real.log T} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨i, hi, hx⟩ := hx
    refine Set.mem_biUnion (x := i) (by simpa using hi) (lt_of_le_of_lt ?_ hx)
    have := Finset.single_le_sum (f := fun i ↦ |B i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith [le_abs_self (B i)]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun i hi ↦ hB i (Finset.mem_filter.1 hi).2 T hT).trans
      ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_)))
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc',
    div_le_iff₀ (by positivity)]
  linarith

/-- [INC-P021, proof of Theorem `thm:main`(ii), Step 1] The expected number of pulls of a suboptimal
arm is `O(T^b + log T)`, so at most `δ T^c` for every `c > b` and all large `T`. -/
lemma eventually_integral_onlineCount_le (hK : 2 ≤ Fintype.card α) (hM : 1 ≤ M)
    (hβ : IsRobustnessProfile β) (hρ : ∀ T, Measurable (ρ T))
    {π : PriorDataAlgorithm (Source (α × Fin M)) α} (hπ : IsRobustTransfer β π)
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {j : α} (hj : (ν j)[id] = bestMean ν)
    (hβj : β j (meanDrift ν ν' j) < 1) (ha : (ν a)[id] < bestMean ν) {c δ : ℝ}
    (hc : β j (meanDrift ν ν' j) < c) (hδ : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, ∫ x, (onlineCount a x.2 : ℝ) ∂(sourceGame ν' ρ ν (fun _ ↦ π) T) ≤
      δ * (T : ℝ) ^ c := by
  have := hνν'.1.1
  have := hνν'.2.1.1
  have hne : Nonempty α := ⟨a⟩
  obtain ⟨f, hfm, hf, hgame⟩ := exists_rule_of_isRobustTransfer hβ hπ
  obtain ⟨-, Y, D, hD, -, -, -, hY, hN⟩ := exists_pulls_le hK hM hβ hνν' hj hβj ha (J := ∅)
    (by simp) one_pos one_pos (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))
    hfm hf hρ
  obtain ⟨b, hb⟩ : ∃ b, b = β j (meanDrift ν ν' j) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hb ▸ (hβ.mem_Icc j _ (meanDrift_mem_Icc hνν'.1 hνν'.2.1 j)).1
  rw [← hb] at hc hY
  obtain ⟨A, hA⟩ : ∃ A, A = 2 / (dInf unitLaws (ν a) (bestMean ν)).toReal := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  rw [← hA] at hN
  have hlog : ∀ᶠ T : ℕ in atTop, A * Real.log T ≤ δ / 2 * (T : ℝ) ^ c := by
    have h := ((isLittleO_log_rpow_atTop (hb0.trans_lt hc)).comp_tendsto
      tendsto_natCast_atTop_atTop).def (c := δ / (2 * (A + 1))) (by positivity)
    filter_upwards [h] with T hT
    have h1 := (le_abs_self _).trans hT
    simp only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) c)] at h1
    calc A * Real.log T ≤ A * (δ / (2 * (A + 1)) * (T : ℝ) ^ c) :=
          mul_le_mul_of_nonneg_left h1 hA0
      _ = A / (A + 1) * (δ / 2 * (T : ℝ) ^ c) := by field_simp
      _ ≤ 1 * (δ / 2 * (T : ℝ) ^ c) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
      _ = _ := one_mul _
  have hpow : ∀ᶠ T : ℕ in atTop, D * (T : ℝ) ^ (-(c - b)) ≤ δ / 2 := by
    have h := ((tendsto_rpow_neg_atTop (sub_pos.2 hc)).comp
      tendsto_natCast_atTop_atTop).const_mul D
    rw [mul_zero] at h
    exact h.eventually_le_const (half_pos hδ)
  filter_upwards [hlog, hpow, eventually_gt_atTop (Fintype.card α)] with T h1 h2 hT
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have h3 : D * (T : ℝ) ^ b ≤ δ / 2 * (T : ℝ) ^ c := by
    have h4 : (T : ℝ) ^ b = (T : ℝ) ^ (-(c - b)) * (T : ℝ) ^ c := by
      rw [← Real.rpow_add hT0]
      congr 1
      ring
    rw [h4, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hL : 0 ≤ Real.log T := Real.log_natCast_nonneg T
  have hNm : Measurable fun x : Source (α × Fin M) × (Fin T → α × ℝ) ↦ (onlineCount a x.2 : ℝ) :=
    measurable_from_top.comp ((measurable_onlineCount a).comp measurable_snd)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
    hNm.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  simp only [ENNReal.ofReal_natCast]
  rw [sourceGame_eq_map_stack hfm (fun P _ T ↦ hgame P ν T) hρ]
  refine (lintegral_map_le _ (measurable_stack_data hfm (hρ T) T).aemeasurable).trans ?_
  refine (lintegral_mono_ae (hN.mono fun ω hω ↦ (hω T hT).1)).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  refine (add_le_add le_rfl (hY T (by omega))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Tools

/-! ### The theorem -/

/-- [INC-P021, Theorem `thm:main`(ii), membership of the class] Robust-Transfer with the profile `β`
belongs to `𝒞(β, N')`, for every source strategy: at every instance with a single best arm `k`, its
regret exponent is at most `β_k(δ_k)`. -/
theorem transfer_robust {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : ∀ T, Measurable (ρ T)) {π : PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ : IsRobustTransfer β π) :
    IsRobustUnder β ρ fun _ ↦ π := by
  intro ν ν' hνν' k hk
  have hν := hνν'.1
  have hν' := hνν'.2.1
  have hne : Nonempty α := ⟨k⟩
  have hbest : (ν k)[id] = bestMean ν := le_antisymm (P008.integral_id_le_bestMean ν k)
    (ciSup_le fun i ↦ by
      rcases eq_or_ne i k with rfl | hi
      exacts [le_rfl, (hk i hi).le])
  rcases lt_or_ge (β k (meanDrift ν ν' k)) 1 with hb1 | hb1
  swap
  · exact (regretExponent_mem_Icc hν hν').2.trans hb1
  have hb0 := (hβ.mem_Icc k _ (meanDrift_mem_Icc hν hν' k)).1
  refine (regretExponent_le_iff hν hν' hb0).2 fun c hc ↦ ?_
  have hcard : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
  have hall : ∀ i, ∀ᶠ T : ℕ in atTop, Bandits.gap ν i *
      ∫ x, (onlineCount i x.2 : ℝ) ∂(sourceGame ν' ρ ν (fun _ ↦ π) T) ≤
        (Fintype.card α : ℝ)⁻¹ * (T : ℝ) ^ c := fun i ↦ by
    have hgap := Relations.gap_eq_bestMean_sub ν i
    rcases eq_or_ne i k with rfl | hi
    · exact .of_forall fun T ↦ by rw [hgap, hbest, sub_self, zero_mul]; positivity
    · filter_upwards [eventually_integral_onlineCount_le hK hM hβ hρ hπ hνν' hbest hb1
        (hbest ▸ hk i hi) hc (inv_pos.2 hcard)] with T hT
      refine (mul_le_of_le_one_left (integral_nonneg fun _ ↦ Nat.cast_nonneg _) ?_).trans hT
      rw [hgap]
      linarith [hνν'.2.2, (mean_mem_Icc hν i).1]
  filter_upwards [eventually_all.2 hall] with T hT
  rw [sourceRegret_eq_sum hν hν']
  refine (Finset.sum_le_sum fun i _ ↦ hT i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ hcard.ne']

/-- [INC-P021, Theorem `thm:main`(ii), the bound] **Upper bound in probability**: if the profile
asks for a sublinear regret at the drift of a best arm, then, with probability tending to `1`,
Robust-Transfer pulls a suboptimal arm `a` at most `(D_a(N'_a(T)/log T) + ε) log T` times. -/
theorem upper_bound {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : ∀ T, Measurable (ρ T)) {π : PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ : IsRobustTransfer β π) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {j : α} (hj : (ν j)[id] = bestMean ν)
    (hβj : β j (meanDrift ν ν' j) < 1) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hreg : IsTightOrNoJump β ν ν' ρ a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ sourceGame ν' ρ ν (fun _ ↦ π) T
      {x | (robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T) + ε) *
        Real.log T < (onlineCount a x.2 : ℝ)}) atTop (𝓝 0) := by
  have := hνν'.1.1
  have := hνν'.2.1.1
  have hne : Nonempty α := ⟨a⟩
  obtain ⟨f, hfm, hf, hgame⟩ := exists_rule_of_isRobustTransfer hβ hπ
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨δ, hδ, hδe⟩ := exists_pos_ofReal_le (ENNReal.half_pos he.ne')
  obtain ⟨J, B, hB, hJ, hbad⟩ := exists_tight_level hρ (fun _ ↦ π) hreg hδ
  obtain ⟨G, Y, -, -, hGm, hGfin, hYG, -, hN⟩ := exists_pulls_le hK hM hβ hνν' hj hβj ha hJ
    (half_pos hε) hB (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) hfm hf hρ
  filter_upwards [(tendsto_measure_mul_log_lt hGm hGfin (half_pos hε)).eventually_le_const
    (ENNReal.half_pos he.ne'), eventually_gt_atTop (Fintype.card α)] with T hT hTK
  have hL : 0 ≤ Real.log T := Real.log_natCast_nonneg T
  have hbadT := hbad T (by omega)
  have hE : MeasurableSet {x : Source (α × Fin M) × (Fin T → α × ℝ) |
      (robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T) + ε) *
        Real.log T < (onlineCount a x.2 : ℝ)} :=
    measurableSet_lt (((measurable_robustConstant_ratio β ν ν' a T).add_const _).mul_const _)
      (measurable_from_top.comp ((measurable_onlineCount a).comp measurable_snd))
  have hφ := measurable_stack_data hfm (hρ T) T
  rw [sourceGame_eq_map_stack hfm (fun P _ T ↦ hgame P ν T) hρ] at hbadT ⊢
  rw [Measure.map_apply hφ hE]
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans ((add_le_add
    (((Measure.le_map_apply hφ.aemeasurable _).trans hbadT).trans hδe) hT).trans_eq
      (ENNReal.add_halves e)))
  filter_upwards [hYG, hN] with ω h1 h2 hω
  by_contra hnot
  obtain ⟨h3, h4⟩ := not_or.1 hnot
  have h5 := (h2 T hTK).2 (not_not.1 h3)
  have hD := (robustConstant_mem_Icc hνν' ha hβ (c := fun i ↦ ρ T ω.1 (a, i) / Real.log T)
    fun i ↦ div_nonneg (Nat.cast_nonneg _) hL).1
  have h6 := h5.trans (add_le_add le_rfl ((h1 T).trans (not_lt.1 h4)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
  have h7 : (robustConstant β ν ν' a (fun i ↦ ρ T ω.1 (a, i) / Real.log T) + ε) * Real.log T <
    (onlineCount a (priorStackHist f T (sourceData (ρ T) ω.1, ω.2)) : ℝ) := hω
  linarith

/-- [INC-P021, Theorem `thm:main`(iii)] **Upper bound in expectation**: if the profile asks for a
consistent learner at the drift of a best arm, the mean excess of `N_a(T)/log T` over
`D_a(N'_a(T)/log T)` tends to `0` for Robust-Transfer. -/
theorem upper_bound_mean {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : ∀ T, Measurable (ρ T)) {π : PriorDataAlgorithm (Source (α × Fin M)) α}
    (hπ : IsRobustTransfer β π) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {j : α} (hj : (ν j)[id] = bestMean ν)
    (hβj : β j (meanDrift ν ν' j) = 0) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hreg : IsTightOrNoJump β ν ν' ρ a) :
    Tendsto (fun T : ℕ ↦ ∫⁻ x, ENNReal.ofReal (onlineCount a x.2 / Real.log T -
      robustConstant β ν ν' a (fun i ↦ sourceCount (a, i) x.1 / Real.log T))
        ∂(sourceGame ν' ρ ν (fun _ ↦ π) T)) atTop (𝓝 0) := by
  have := hνν'.1.1
  have := hνν'.2.1.1
  have hne : Nonempty α := ⟨a⟩
  obtain ⟨f, hfm, hf, hgame⟩ := exists_rule_of_isRobustTransfer hβ hπ
  obtain ⟨A, hA⟩ : ∃ A, A = 2 / (dInf unitLaws (ν a) (bestMean ν)).toReal := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]; exact div_pos two_pos (toReal_dInf_bestMean_pos hνν'.1 hνν'.2.2 ha)
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨δ, hδ, hδe⟩ := exists_pos_ofReal_le
    (show 0 < e / 3 from ENNReal.div_pos he.ne' ENNReal.ofNat_ne_top)
  obtain ⟨J, B, hB, hJ, hbad⟩ := exists_tight_level hρ (fun _ ↦ π) hreg (div_pos hδ hA0)
  obtain ⟨-, Y, D, hD, -, -, -, hY, hN⟩ := exists_pulls_le hK hM hβ hνν' hj
    (hβj ▸ one_pos) ha hJ hδ hB
    (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) hfm hf hρ
  rw [← hA] at hN
  have hlim : Tendsto (fun T : ℕ ↦ D / Real.log T) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop D
  filter_upwards [hlim.eventually_le_const hδ, eventually_gt_atTop (Fintype.card α)] with T hT hTK
  have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hbadT := hbad T (by omega)
  have hYT := hY T (by omega)
  rw [hβj, Real.rpow_zero, mul_one] at hYT
  have hφ := measurable_stack_data hfm (hρ T) T
  rw [sourceGame_eq_map_stack hfm (fun P _ T ↦ hgame P ν T) hρ] at hbadT ⊢
  refine (lintegral_map_le _ hφ.aemeasurable).trans ?_
  obtain ⟨bad, hbaddef⟩ : ∃ bad : Set (Source (α × Fin M) × (Fin T → α × ℝ)),
    bad = {x | ¬ ∀ i ∉ J, (sourceCount (a, i) x.1 : ℝ) / Real.log T ≤ B} := ⟨_, rfl⟩
  rw [← hbaddef] at hbadT
  have hbadm : MeasurableSet bad := by
    rw [hbaddef]
    have h : ∀ i, Measurable fun x : Source (α × Fin M) × (Fin T → α × ℝ) ↦
        (sourceCount (a, i) x.1 : ℝ) / Real.log T := fun i ↦ (measurable_from_top.comp
      ((measurable_pi_apply (a, i)).comp (measurable_fst.comp measurable_fst))).div_const _
    have h' : MeasurableSet {x : Source (α × Fin M) × (Fin T → α × ℝ) |
        ∀ i ∉ J, (sourceCount (a, i) x.1 : ℝ) / Real.log T ≤ B} := by
      simp only [Set.ofPred_forall]
      exact .iInter fun i ↦ .iInter fun _ ↦ measurableSet_le (h i) measurable_const
    exact h'.compl
  obtain ⟨S, hS⟩ : ∃ S : Set (SourceSpace (α × Fin M) × (ℕ → unitInterval) × (α → ℕ → ℝ)),
    S = (fun ω ↦ (sourceData (ρ T) ω.1, priorStackHist f T (sourceData (ρ T) ω.1, ω.2))) ⁻¹' bad :=
      ⟨_, rfl⟩
  refine (lintegral_mono_ae (g := fun ω ↦ ENNReal.ofReal δ +
    S.indicator (fun _ ↦ ENNReal.ofReal A) ω + Y T ω / ENNReal.ofReal (Real.log T)) ?_).trans ?_
  · filter_upwards [hN] with ω h2
    have hD := (robustConstant_mem_Icc hνν' ha hβ (c := fun i ↦ ρ T ω.1 (a, i) / Real.log T)
      fun i ↦ div_nonneg (Nat.cast_nonneg _) hL.le).1
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      refine (ofReal_div_sub_le hL hA0.le hA0.le ?_ (h2 T hTK).1).trans
        (add_le_add le_add_self le_rfl)
      exact le_add_of_nonneg_left hD
    · rw [Set.indicator_of_notMem hω, add_zero]
      rw [hS, hbaddef] at hω
      exact ofReal_div_sub_le hL (add_nonneg hD hδ.le) hδ.le le_rfl ((h2 T hTK).2 (not_not.1 hω))
  · have hSm : MeasurableSet S := hS ▸ hφ hbadm
    have hm : Measurable fun ω ↦ ENNReal.ofReal δ + S.indicator (fun _ ↦ ENNReal.ofReal A) ω :=
      (measurable_const.indicator hSm).const_add _
    rw [lintegral_add_left hm, lintegral_add_left measurable_const,
      lintegral_const, measure_univ, mul_one, ← ENNReal.add_thirds e]
    refine add_le_add (add_le_add hδe (le_trans ?_ hδe)) (le_trans ?_ hδe)
    · refine (lintegral_indicator_const_le _ _).trans ?_
      rw [hS, ← Measure.map_apply hφ hbadm]
      refine (mul_le_mul_right hbadT _).trans_eq ?_
      rw [← ENNReal.ofReal_mul hA0.le, mul_div_cancel₀ _ hA0.ne']
    · simp only [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hL).ne'),
        ← div_eq_mul_inv]
      refine (ENNReal.div_le_div_right hYT _).trans ?_
      rw [← ENNReal.ofReal_div_of_pos hL]
      exact ENNReal.ofReal_le_ofReal hT

end Incognita.P021
