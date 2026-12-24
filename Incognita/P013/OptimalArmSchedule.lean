/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.OptimalArmRound
public import Incognita.TransferBandits.LawTransferRate

/-! # P013: the optimal arm with a grid schedule

`optimal_arm_schedule` [INC-P013, Lemma `lem:opt-sched`]: without bonus, on a grid schedule
`M_t = o(log log t)`, `E 𝒜_T ≤ M_T C₁(M_T) + C₁(M_T) C₂(M_T) (1 + log log T)` and
`E 𝒜_T = o(log T)`.

The proof is that of the paper. One round is `exists_sourceCost` (Steps 1, 2 and 4); the rounds with
a large source cost are counted grid by grid (`sum_ite_explorationRate_le`, Step 3); the bound is
`o(log T)` because `C₁(m)` and `C₁(m) C₂(m)` are at most `e^{(m+1) A}`
(`tendsto_scheduleBound_div_log`, Step 5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

/-- [INC-P002, Lemma `lem:delta`] with an extended real cost: at most `e^Λ` rounds `t ≥ 1` have
`δ_t ≤ Λ`. -/
lemma sum_ite_explorationRate_le {K : ℕ} (hK : 1 ≤ K) (T : ℕ) (Λ : ℝ≥0∞) :
    ∑ t ∈ Ico K T, (if ENNReal.ofReal (explorationRate t) ≤ Λ then 1 else 0 : ℝ≥0∞) ≤
      EReal.exp ((Λ : ℝ≥0∞) : EReal) := by
  rcases eq_or_ne Λ ∞ with rfl | hΛ
  · simp
  have hexp : EReal.exp ((Λ : ℝ≥0∞) : EReal) = ENNReal.ofReal (Real.exp Λ.toReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hΛ]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, EReal.exp_coe]
  rw [hexp, ← sum_filter, sum_const, nsmul_one, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (card_explorationRate_le Λ.toReal T))
  refine Nat.cast_le.2 (card_le_card fun t ht ↦ ?_)
  obtain ⟨ht, hle⟩ := mem_filter.1 ht
  obtain ⟨h1, h2⟩ := mem_Ico.1 ht
  exact mem_filter.2 ⟨mem_Icc.2 ⟨hK.trans h1, h2.le⟩, (ENNReal.ofReal_le_iff_le_toReal hΛ).1 hle⟩

/-- [INC-P013, proof of Lemma `lem:opt-sched`, Step 5] For `0 < q, r ≤ 1` and `M_T = o(log log T)`,
the bound `M_T C₁(M_T) + C₁(M_T) C₂(M_T) (1 + log log T)`, with `C₁(m) = q^{-(m+1)}` and
`C₂(m) = r^{-(m+1)} - 1`, is `o(log T)`. -/
lemma tendsto_scheduleBound_div_log {M : ℕ → ℕ}
    (hM : Tendsto (fun t : ℕ ↦ (M t : ℝ) / Real.log (Real.log t)) atTop (𝓝 0)) {q r : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) :
    Tendsto (fun T : ℕ ↦ (M T * (1 / q ^ (M T + 1)) + 1 / q ^ (M T + 1) *
      (1 / r ^ (M T + 1) - 1) * (1 + Real.log (Real.log T))) / Real.log T) atTop (𝓝 0) := by
  set A := Real.log (1 / (q * r)) with hA
  have hqr : 1 ≤ 1 / (q * r) :=
    one_le_one_div (mul_pos hq hr) ((mul_le_of_le_one_left hr.le hq1).trans hr1)
  have hA0 : 0 ≤ A := Real.log_nonneg hqr
  have hll := tendsto_log_log_natCast
  -- eventually `(A + 1) (M_T + 1) ≤ (log log T) / 2`
  have hev : ∀ᶠ T : ℕ in atTop, (A + 1) * ((M T : ℝ) + 1) ≤ Real.log (Real.log T) / 2 := by
    have h := (hM.add (tendsto_inv_atTop_zero.comp hll)).const_mul (A + 1)
    rw [add_zero, mul_zero] at h
    filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
      hll.eventually_gt_atTop 0] with T hT hT0
    simp only [Function.comp_apply] at hT
    rw [← one_div, ← add_div, mul_div_assoc', div_le_iff₀ hT0] at hT
    linarith
  have hlim : Tendsto (fun T : ℕ ↦ (2 + Real.log (Real.log T)) *
      Real.exp (-(Real.log (Real.log T) / 2))) atTop (𝓝 0) := by
    have hx : Tendsto (fun x : ℝ ↦ (2 + 2 * x) * Real.exp (-x)) atTop (𝓝 0) := by
      have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul 2).add
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2)
      rw [mul_zero, add_zero] at h
      exact h.congr fun x ↦ by ring
    refine (hx.comp (hll.atTop_div_const two_pos)).congr fun T ↦ ?_
    simp only [Function.comp_apply]
    ring
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hll.eventually_gt_atTop 0,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0] with T h1 h2
    have h3 : 1 ≤ 1 / r ^ (M T + 1) := one_le_one_div (by positivity) (pow_le_one₀ hr.le hr1)
    have h4 : 0 ≤ 1 / r ^ (M T + 1) - 1 := sub_nonneg.2 h3
    have h5 : 0 < Real.log (T : ℝ) := h2
    positivity
  · filter_upwards [hev, hll.eventually_gt_atTop 0,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 0]
      with T hT hl hlog
    have hlog' : 0 < Real.log (T : ℝ) := hlog
    set m := M T
    set l := Real.log (Real.log (T : ℝ))
    have h1q : 1 ≤ 1 / q ^ (m + 1) := one_le_one_div (by positivity) (pow_le_one₀ hq.le hq1)
    have h1r : 1 ≤ 1 / r ^ (m + 1) := one_le_one_div (by positivity) (pow_le_one₀ hr.le hr1)
    have hexpA : 1 / q ^ (m + 1) * (1 / r ^ (m + 1)) = Real.exp (((m : ℝ) + 1) * A) := by
      have h : ((m : ℝ) + 1) * A = ((m + 1 : ℕ) : ℝ) * A := by push_cast; ring
      rw [h, Real.exp_natCast_mul, hA, Real.exp_log (by positivity), one_div_pow, mul_pow,
        one_div_mul_one_div]
    have hm : (m : ℝ) ≤ Real.exp ((m : ℝ) + 1) := by linarith [Real.add_one_le_exp ((m : ℝ) + 1)]
    have hm1 : 1 ≤ Real.exp ((m : ℝ) + 1) := Real.one_le_exp (by positivity)
    have hB : Real.exp ((m : ℝ) + 1) * Real.exp (((m : ℝ) + 1) * A) ≤ Real.exp (l / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hE : 0 < Real.exp (((m : ℝ) + 1) * A) := Real.exp_pos _
    rw [div_le_iff₀ hlog']
    calc m * (1 / q ^ (m + 1)) + 1 / q ^ (m + 1) * (1 / r ^ (m + 1) - 1) * (1 + l)
        ≤ Real.exp ((m : ℝ) + 1) * Real.exp (((m : ℝ) + 1) * A) +
          Real.exp ((m : ℝ) + 1) * Real.exp (((m : ℝ) + 1) * A) * (1 + l) := by
          refine add_le_add (mul_le_mul hm ?_ (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_right ?_ (by positivity))
          · exact hexpA ▸ le_mul_of_one_le_right (by positivity) h1r
          · rw [mul_sub, mul_one, hexpA]
            nlinarith
      _ = Real.exp ((m : ℝ) + 1) * Real.exp (((m : ℝ) + 1) * A) * (2 + l) := by ring
      _ ≤ Real.exp (l / 2) * (2 + l) := by gcongr
      _ = (2 + l) * Real.exp (-(l / 2)) * Real.log T := by
          have h : Real.log (T : ℝ) = Real.exp (l / 2) * Real.exp (l / 2) := by
            rw [← Real.exp_add, add_halves, Real.exp_log hlog']
          rw [h, Real.exp_neg]
          field_simp

/-- [INC-P013, Lemma `lem:opt-sched`] With a grid schedule, the expected number `E 𝒜_T` of rounds at
which the index of the optimal arm is below `μ⋆ - ε` is at most
`M_T C₁(M_T) + C₁(M_T) C₂(M_T) (1 + log log T)`, and is `o(log T)`. `K ≥ 2`, `L > 0` and the
suboptimal arm `a` are not used (`nolint unusedArguments`: the signature is fixed by the frozen
statement). -/
@[nolint unusedArguments]
theorem optimal_arm_schedule {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (_hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ}
    (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : unitIpm 𝓕 (ν i) (ν' i) < L i)
    {M : ℕ → ℕ} (hM : IsGridSchedule M) {N' : ℕ → SourceSpace α → α → ℕ}
    (hN' : ∀ T, Measurable (N' T)) {a : α} (_ha : (ν a)[id] < bestMean ν) {ε : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (_hεa : ε < bestMean ν - (ν a)[id]) {η θ : ℝ}
    (hη : η = min 1 (L i - unitIpm 𝓕 (ν i) (ν' i))) (hθ : θ = min ε (η / 2)) {C₁ C₂ : ℕ → ℝ}
    (hC₁ : ∀ m, C₁ m = 1 / (1 - Real.exp (-(η ^ 3 / 4))) ^ (m + 1))
    (hC₂ : ∀ m, C₂ m = 1 / (1 - Real.exp (-(2 * θ ^ 3))) ^ (m + 1) - 1) :
    let A : ℕ → ℝ≥0∞ := fun T ↦
      ∫⁻ w, ∫⁻ x, (lowIndexCount 𝓕 L M explorationRate w i (bestMean ν - ε) x : ℝ≥0∞)
        ∂(gameMeasure ν' (N' T) ν (seededTransfer 𝓕 L M explorationRate w) T) ∂(seedMeasure α)
    (∀ T : ℕ, 3 ≤ T → A T ≤ ENNReal.ofReal
      (M T * C₁ (M T) + C₁ (M T) * C₂ (M T) * (1 + Real.log (Real.log T)))) ∧
    Tendsto (fun T : ℕ ↦ A T / ENNReal.ofReal (Real.log T)) atTop (𝓝 0) := by
  intro A
  obtain ⟨hνm, hνS⟩ := hν
  obtain ⟨hν'm, hν'S⟩ := hν'
  have hη0 : 0 < η := hη ▸ lt_min one_pos (sub_pos.2 hid)
  have hη1 : η ≤ 1 := hη ▸ min_le_left _ _
  have hd : unitIpm 𝓕 (ν i) (ν' i) ≤ L i - η := by
    have := hη.trans_le (min_le_right 1 (L i - unitIpm 𝓕 (ν i) (ν' i)))
    linarith
  have hθ0 : 0 < θ := hθ ▸ lt_min hε.1 (half_pos hη0)
  have hK1 : 1 ≤ Fintype.card α := Fintype.card_pos
  have hexp {b : ℝ} (hb : 0 < b) : 0 < 1 - Real.exp (-b) ∧ 1 - Real.exp (-b) ≤ 1 :=
    ⟨sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 hb)),
      sub_le_self _ (Real.exp_pos _).le⟩
  obtain ⟨hq, hq1⟩ := hexp (b := η ^ 3 / 4) (by positivity)
  obtain ⟨hr, hr1⟩ := hexp (b := 2 * θ ^ 3) (by positivity)
  -- `C₁` and `C₂` are nonnegative and nondecreasing
  have hmono {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
      1 / q ^ (m + 1) ≤ 1 / q ^ (n + 1) :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_of_le_one hq.le hq1 (Nat.add_le_add_right hmn 1))
  have hC₁0 (m : ℕ) : 0 ≤ C₁ m := by rw [hC₁]; positivity
  have hC₂0 (m : ℕ) : 0 ≤ C₂ m := by
    rw [hC₂]
    exact sub_nonneg.2 (one_le_one_div_one_sub_exp_pow m (b := 2 * θ ^ 3) (by positivity))
  have hC₁m {m n : ℕ} (hmn : m ≤ n) : C₁ m ≤ C₁ n := by
    rw [hC₁, hC₁]; exact hmono hq hq1 hmn
  have hC₂m {m n : ℕ} (hmn : m ≤ n) : C₂ m ≤ C₂ n := by
    rw [hC₂, hC₂]; exact sub_le_sub_right (hmono hr hr1 hmn) 1
  have hbound (T : ℕ) (hT : 3 ≤ T) : A T ≤ ENNReal.ofReal
      (M T * C₁ (M T) + C₁ (M T) * C₂ (M T) * (1 + Real.log (Real.log T))) := by
    obtain ⟨Λ, hΛm, hmom, hΛ⟩ := exists_sourceCost (M := M) (δ := explorationRate) (L := L) h𝓕
      (hνS i) (hν'S i) (hN' T) hε hη0 hη1 hd hθ
    simp only [← hC₁, ← hC₂] at hmom hΛ
    set P := (Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦
      (volume : Measure unitInterval)).prod (sourceMeasure ν')
    have hMT {t : ℕ} (ht : t ∈ Ico (Fintype.card α) T) : 1 ≤ M t ∧ M t ≤ M T := by
      obtain ⟨h1, h2⟩ := mem_Ico.1 ht
      exact ⟨hM.one_le t (hK1.trans h1),
        hM.monotoneOn (hK1.trans h1) ((hK1.trans h1).trans h2.le) h2.le⟩
    -- `J t m`: the source cost of the grid `m` reaches the rate of the round `t`
    set J : ℕ → ℕ → _ → ℝ≥0∞ := fun t m p ↦
      if ENNReal.ofReal (explorationRate t) ≤ Λ m p then 1 else 0 with hJ
    have hJm (t : ℕ) {m : ℕ} (hm : 1 ≤ m) : Measurable (J t m) :=
      Measurable.ite (measurableSet_le measurable_const (hΛm m hm)) measurable_const
        measurable_const
    -- Step 3: the rounds with a large source cost
    have hlarge : ∑ t ∈ Ico (Fintype.card α) T, ∫⁻ p, J t (M t) p ∂P ≤
        ENNReal.ofReal (M T * C₁ (M T)) := by
      calc ∑ t ∈ Ico (Fintype.card α) T, ∫⁻ p, J t (M t) p ∂P
          ≤ ∑ t ∈ Ico (Fintype.card α) T, ∑ m ∈ Icc 1 (M T), ∫⁻ p, J t m p ∂P :=
            sum_le_sum fun t ht ↦ single_le_sum (f := fun m ↦ ∫⁻ p, J t m p ∂P)
              (fun _ _ ↦ bot_le) (mem_Icc.2 (hMT ht))
        _ = ∑ m ∈ Icc 1 (M T), ∫⁻ p, ∑ t ∈ Ico (Fintype.card α) T, J t m p ∂P := by
            rw [sum_comm]
            exact sum_congr rfl fun m hm ↦
              (lintegral_finsetSum _ fun t _ ↦ hJm t (mem_Icc.1 hm).1).symm
        _ ≤ ∑ m ∈ Icc 1 (M T), ENNReal.ofReal (C₁ (M T)) := by
            refine sum_le_sum fun m hm ↦ ?_
            obtain ⟨hm1, hm2⟩ := mem_Icc.1 hm
            exact (lintegral_mono fun p ↦ sum_ite_explorationRate_le hK1 T (Λ m p)).trans
              ((hmom m hm1).trans (ENNReal.ofReal_le_ofReal (hC₁m hm2)))
        _ = ENNReal.ofReal (M T * C₁ (M T)) := by
            rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine (lintegral_lowIndexCount_le (hN' T) _ (f := fun t ↦ ∫⁻ p, J t (M t) p ∂P +
      ENNReal.ofReal (C₁ (M T) * C₂ (M T)) * ENNReal.ofReal (Real.exp (-explorationRate t)))
        fun t ht htK ↦ ?_).trans ?_
    · -- Step 4: one round
      have hm := hM.one_le t (hK1.trans htK)
      have hmT : M t ≤ M T := hM.monotoneOn (hK1.trans htK) ((hK1.trans htK).trans ht) ht
      rw [← hi]
      refine (hΛ T t ht hm).trans ?_
      rw [lintegral_add_left (hJm t hm), lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine add_le_add le_rfl ((mul_le_mul_left (hmom _ hm) _).trans ?_)
      rw [← ENNReal.ofReal_mul (hC₁0 _), ← ENNReal.ofReal_mul (mul_nonneg (hC₁0 _) (hC₂0 _))]
      refine ENNReal.ofReal_le_ofReal ?_
      calc C₁ (M t) * (Real.exp (-explorationRate t) * C₂ (M t))
          = C₁ (M t) * C₂ (M t) * Real.exp (-explorationRate t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul (hC₁m hmT) (hC₂m hmT) (hC₂0 _) (hC₁0 _)) (Real.exp_pos _).le
    · have hll : 0 ≤ 1 + Real.log (Real.log T) :=
        (sum_nonneg fun t _ ↦ (Real.exp_pos (-explorationRate t)).le).trans
          (sum_exp_neg_explorationRate_le hT)
      rw [sum_add_distrib, ← mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
        ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) (hC₁0 _))
          (mul_nonneg (mul_nonneg (hC₁0 _) (hC₂0 _)) hll),
        ENNReal.ofReal_mul (mul_nonneg (hC₁0 _) (hC₂0 _)) (q := 1 + Real.log (Real.log T))]
      refine add_le_add hlarge ?_
      gcongr
      exact (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left hK1)
        fun _ _ _ ↦ (Real.exp_pos _).le).trans (sum_exp_neg_explorationRate_le hT)
  refine ⟨hbound, ?_⟩
  have h := ENNReal.tendsto_ofReal (tendsto_scheduleBound_div_log hM.tendsto_div hq hq1 hr hr1)
  rw [ENNReal.ofReal_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 3] with T hT
  have hlog : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  rw [← hC₁, ← hC₂, ENNReal.ofReal_div_of_pos hlog]
  gcongr
  exact hbound T hT

end Incognita.P013
