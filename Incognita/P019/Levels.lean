/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Counting
public import Incognita.P014.InformedFit
public import Incognita.P019.DuelParams
public import Incognita.P019.LiftInfo

/-! # P019, `lem:levels`: the schedules whose decision ends are all the ends

* `isAdmissible_of_batch`: if the level is a function `f` of the batch, comparable to `log t_ℓ`, on
  a grid with long batches, (S1) and (S2) hold.
* `levels_three`, `levels_two_factor`, `levels_two_guard`: the frozen statements of [INC-P019, Lemma
  `lem:levels`(i), (ii), (vi)], for `Lift_3`, `Lift_2^{X,ε}` and `Lift_2^Ψ`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped Topology Finset

namespace Incognita.P019

/-- [INC-P019, proof of Lemma `lem:levels`, (S2)] If the level `j` is at most `C L`, the samples
`K V_j` are fewer than `L^{5/4}`, for `L` large: `V_j` is at most a multiple of `j^{17/16}`. -/
lemma eventually_mul_maxSamples_lt (K : ℕ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ C * L →
      (K : ℝ) * Lift.maxSamples β₀ j < L ^ (5 / 4 : ℝ) := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 16 by
    norm_num)).eventually_gt_atTop (K * (32 * Real.exp β₀ * C ^ (17 / 16 : ℝ)))] with L h0 h1 j hj
      hjL
  calc (K : ℝ) * Lift.maxSamples β₀ j
      ≤ K * (32 * Real.exp β₀ * (C * L) ^ (17 / 16 : ℝ)) := by
        gcongr
        refine (maxSamples_le hβ₀ hj).trans ?_
        gcongr
    _ = K * (32 * Real.exp β₀ * C ^ (17 / 16 : ℝ)) * L ^ (17 / 16 : ℝ) := by
        rw [Real.mul_rpow hC h0.le]
        ring
    _ < L ^ (3 / 16 : ℝ) * L ^ (17 / 16 : ℝ) := by gcongr
    _ = L ^ (5 / 4 : ℝ) := by
        rw [← Real.rpow_add h0]
        norm_num

variable {K : ℕ} {g : Grid K}

/-- If the ratios are at most `X` for large ranks, `log t_{ℓ+i} ≤ X^i log t_ℓ` for `ℓ` large. -/
lemma eventually_logEnd_add_le {X : ℝ} (hX : ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) (i : ℕ) :
    ∀ᶠ ℓ in atTop, g.logEnd (ℓ + i) ≤ X ^ i * g.logEnd ℓ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hX
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with ℓ h1 h2
  exact g.logEnd_add_le_pow_mul h2 ((zero_le_one.trans (g.one_le_ratio N)).trans (hN N le_rfl))
    (fun j hj ↦ hN j (by omega)) i

/-- [INC-P019, proof of Lemma `lem:levels`, (i), (ii), (vi)] Let every end be a decision end, and
let the level of batch `ℓ`, which is also that of the tests at `t_ℓ`, be `f ℓ`. If
`f (ℓ + 1) ≤ C log t_ℓ` and `log t_ℓ ≤ f ℓ` for `ℓ` large and the batches are long, (S1) and (S2)
hold; so (S3) is enough for the schedule to be admissible. -/
lemma isAdmissible_of_batch {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) {D : LiftSchedule} {f : ℕ → ℕ}
    (hs : D.stop = g.t) (hl : ∀ t, D.level t = f (g.batchOf (t - 1)))
    (hi : ∀ ℓ, 1 ≤ ℓ → D.testLevel ℓ = f ℓ) (h1 : ∀ ℓ, 1 ≤ ℓ → 1 ≤ f ℓ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᶠ ℓ in atTop, (f (ℓ + 1) : ℝ) ≤ C * g.logEnd ℓ)
    (hlow : ∀ᶠ ℓ in atTop, g.logEnd ℓ ≤ f ℓ) (hlong : g.HasLongBatches)
    (h3 : ∀ δ : ℝ, 0 < δ → ∀ᶠ ℓ in atTop, g.logEnd (ℓ + 2) ≤ (1 + δ * D.conf ℓ) * f ℓ) :
    D.IsAdmissible K β₀ := by
  refine ⟨?_, fun δ hδ ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.and (hlow.and
      (((tendsto_add_atTop_nat 1).eventually hlong).and
        ((g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 1)).eventually
          (eventually_mul_maxSamples_lt K hβ₀ hC)))))
    refine ⟨max 1 ⌈C⌉₊, max 1 N, le_max_left _ _, le_max_left _ _, fun k hk ↦ ?_⟩
    have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
    obtain ⟨a1, a2, a3, a4⟩ := hN k ((le_max_right _ _).trans hk)
    have hlev : D.level (D.stop (k + 1)) = f (k + 1) := by
      rw [hs, hl, g.batchOf_t_sub_one (by omega)]
    rw [hlev, hi k hk1, hi (k + 1) (by omega)]
    refine ⟨?_, ?_⟩
    · have h4 : (f (k + 1) : ℝ) ≤ (⌈C⌉₊ * f k : ℕ) := by
        push_cast
        exact a1.trans (mul_le_mul (Nat.le_ceil C) a2 (g.logEnd_nonneg k) (by positivity))
      exact (Nat.cast_le.1 h4).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
    · -- all the rounds of the batch `k + 1` have the level `f (k + 1)`
      have hall : {t ∈ Finset.Ioc (D.stop k) (D.stop (k + 1)) | f (k + 1) ≤ D.level t} =
          Finset.Ioc (g.t k) (g.t (k + 1)) := by
        rw [hs]
        refine Finset.filter_true_of_mem fun t h ↦ ?_
        obtain ⟨h5, h6⟩ := Finset.mem_Ioc.1 h
        rw [hl, g.batchOf_eq_iff.2 (⟨by omega, by omega⟩ : g.t k ≤ t - 1 ∧ t - 1 < g.t (k + 1))]
      have h5 := a4 (f (k + 1)) (h1 _ (by omega))
        (a1.trans (mul_le_mul_of_nonneg_left (g.logEnd_monotone k.le_succ) hC))
      have h6 : g.t k ≤ g.t (k + 1) := g.strictMono.monotone k.le_succ
      rw [hall, Nat.card_Ioc, ← Nat.cast_lt (α := ℝ), Nat.cast_sub h6, Nat.cast_mul]
      exact h5.trans_le a3
  · filter_upwards [h3 δ hδ, eventually_ge_atTop 1] with k h4 hk
    rw [hs, hi k hk]
    exact h4

/-! ### `Lift_3` -/

/-- **Lemma `lem:levels`(i)** [INC-P019]: the schedule of `Lift_3` is admissible, on the grids with
bounded ratios and long batches, and `Lift_3 ∈ 𝓜_3`. -/
@[nolint unusedArguments]
theorem levels_three {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) :
    InfoModel (3 : ℕ∞) (liftThree e box β₀) ∧
      ∀ g : Grid (Fintype.card α), (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) → g.HasLongBatches →
        (LiftSchedule.threeEnds g).IsSchedule g ∧
        (LiftSchedule.threeEnds g).IsAdmissible (Fintype.card α) β₀ ∧
        ∀ ℓ, 1 ≤ ℓ → (LiftSchedule.threeEnds g).level (g.t ℓ) = ⌈Real.log (g.t (ℓ + 2))⌉₊ := by
  refine ⟨infoModel_liftThree e box β₀, fun g ⟨X, hX⟩ hlong ↦
    ⟨LiftSchedule.isSchedule_threeEnds g, ?_, fun ℓ hℓ ↦ LiftSchedule.threeEnds_testLevel g hℓ⟩⟩
  have hX0 : 0 ≤ X := by
    obtain ⟨ℓ, hℓ⟩ := hX.exists
    exact (zero_le_one.trans (g.one_le_ratio ℓ)).trans hℓ
  refine isAdmissible_of_batch hβ₀ (f := fun ℓ ↦ ⌈g.logEnd (ℓ + 2)⌉₊) (C := X ^ 3 + 1) rfl
    (fun _ ↦ rfl) (fun _ hℓ ↦ LiftSchedule.threeEnds_testLevel g hℓ)
    (fun _ _ ↦ Nat.one_le_ceil_iff.2 (g.logEnd_pos (by omega))) (by positivity) ?_
    (Eventually.of_forall fun ℓ ↦ (g.logEnd_monotone (by omega)).trans (Nat.le_ceil _)) hlong
    fun δ _ ↦ Eventually.of_forall fun ℓ ↦ ?_
  · filter_upwards [eventually_logEnd_add_le hX 3,
      g.tendsto_logEnd_atTop.eventually_ge_atTop 1] with ℓ h1 h2
    have := Nat.ceil_lt_add_one (g.logEnd_nonneg (ℓ + 1 + 2))
    rw [show ℓ + 1 + 2 = ℓ + 3 by omega] at this ⊢
    linarith
  · simpa [LiftSchedule.threeEnds] using Nat.le_ceil (g.logEnd (ℓ + 2))

/-! ### `Lift_2^{X,ε}` -/

/-- **Lemma `lem:levels`(ii)** [INC-P019]: the schedule of `Lift_2^{X,ε}` is admissible on the grids
of the class `𝒢_X`, and `Lift_2^{X,ε} ∈ 𝓜_2`. -/
@[nolint unusedArguments]
theorem levels_two_factor {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    {X : ℝ} (hX : 1 ≤ X) {ε : ℝ} (hε : 0 < ε) :
    InfoModel (2 : ℕ∞) (liftTwoFactor e box β₀ X ε) ∧
      ∀ g ∈ longGridClass (Fintype.card α) X,
        (LiftSchedule.twoEnds g X ε).IsSchedule g ∧
        (LiftSchedule.twoEnds g X ε).IsAdmissible (Fintype.card α) β₀ ∧
        ∀ ℓ, 1 ≤ ℓ → (LiftSchedule.twoEnds g X ε).level (g.t ℓ) =
          ⌈(1 + ε) * X * Real.log (g.t (ℓ + 1))⌉₊ := by
  have hlev (g : Grid (Fintype.card α)) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
      (LiftSchedule.twoEnds g X ε).level (g.t ℓ) = ⌈(1 + ε) * X * Real.log (g.t (ℓ + 1))⌉₊ := by
    simp only [LiftSchedule.twoEnds, g.levelTwo_t _ hℓ]
  refine ⟨infoModel_liftTwoFactor e box β₀ hX hε.le, fun g hg ↦
    ⟨LiftSchedule.isSchedule_twoEnds g hX hε.le, ?_, hlev g⟩⟩
  have hY := P014.eventually_ratio_le_of_mem_gridClass (longGridClass_subset_gridClass _ X hg)
    (show X < (1 + ε) * X by nlinarith)
  set Y := (1 + ε) * X
  have hY1 : 1 ≤ Y := by nlinarith
  refine isAdmissible_of_batch hβ₀ (f := fun ℓ ↦ ⌈Y * g.logEnd (ℓ + 1)⌉₊) (C := Y * Y ^ 2 + 1) rfl
    (fun _ ↦ rfl) (fun ℓ hℓ ↦ hlev g ℓ hℓ)
    (fun _ _ ↦ Nat.one_le_ceil_iff.2 (mul_pos (by linarith) (g.logEnd_pos (by omega))))
    (by positivity) ?_ (Eventually.of_forall fun ℓ ↦ ?_) hg.1 fun δ _ ↦ ?_
  · filter_upwards [eventually_logEnd_add_le hY 2,
      g.tendsto_logEnd_atTop.eventually_ge_atTop 1] with ℓ h1 h2
    have h3 := Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans hY1) (g.logEnd_nonneg (ℓ + 2)))
    have h4 := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hY1)
    linarith
  · refine le_trans ?_ (Nat.le_ceil _)
    exact (g.logEnd_monotone ℓ.le_succ).trans (le_mul_of_one_le_left (g.logEnd_nonneg _) hY1)
  · filter_upwards [(tendsto_add_atTop_nat 2).eventually hY] with ℓ h1
    have h2 : g.logEnd (ℓ + 2) ≤ Y * g.logEnd (ℓ + 1) := by
      rw [show ℓ + 2 = ℓ + 1 + 1 from rfl, g.logEnd_succ_eq (by omega)]
      exact mul_le_mul_of_nonneg_right h1 (g.logEnd_nonneg _)
    simpa [LiftSchedule.twoEnds] using h2.trans (Nat.le_ceil _)

/-! ### `Lift_2^Ψ` -/

/-- [INC-P019, proof of Lemma `lem:levels`(vi)] On a grid with `x_ℓ → x`, the forecast
`i_ℓ = max_{n ≤ ℓ} ⌈(log t_{n+1})² / log t_n⌉` is equivalent to `x² log t_ℓ`. -/
lemma tendsto_forecastLevel_div {x : ℝ} (hg : Tendsto g.ratio atTop (𝓝 x)) :
    Tendsto (fun ℓ ↦ (LiftSchedule.forecastLevel g ℓ : ℝ) / g.logEnd ℓ) atTop (𝓝 (x ^ 2)) := by
  have h1 : Tendsto (fun n ↦ g.logEnd (n + 1) ^ 2 / g.logEnd n / g.logEnd n) atTop
      (𝓝 (x ^ 2)) := by
    refine ((hg.comp (tendsto_add_atTop_nat 1)).pow 2).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h2 := (g.logEnd_pos hn).ne'
    simp only [Function.comp_apply]
    rw [g.logEnd_succ_eq hn]
    field_simp
  have h2 : Tendsto (fun n ↦ (⌈g.logEnd (n + 1) ^ 2 / g.logEnd n⌉₊ : ℝ) / g.logEnd n) atTop
      (𝓝 (x ^ 2)) := by
    have h3 := h1.add (tendsto_inv_atTop_zero.comp g.tendsto_logEnd_atTop)
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h3 (fun n ↦ ?_) fun n ↦ ?_
    · exact div_le_div_of_nonneg_right (Nat.le_ceil _) (g.logEnd_nonneg n)
    · have h4 := (Nat.ceil_lt_add_one
        (div_nonneg (sq_nonneg (g.logEnd (n + 1))) (g.logEnd_nonneg n))).le
      refine (div_le_div_of_nonneg_right h4 (g.logEnd_nonneg n)).trans_eq ?_
      rw [add_div, one_div]
      rfl
  refine (tendsto_iSup_Icc_div_of_tendsto (sq_nonneg x) h2 g.logEnd_monotone
    g.tendsto_logEnd_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  congr 1
  have hne : (Finset.Icc 1 j).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hj⟩⟩
  have : Nonempty (Finset.Icc 1 j) := hne.to_subtype
  unfold LiftSchedule.forecastLevel
  refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
  · exact Nat.cast_le.2 (Finset.le_sup
      (f := fun n ↦ ⌈Real.log (g.t (n + 1)) ^ 2 / Real.log (g.t n)⌉₊) k.property)
  · obtain ⟨k, hk, hk'⟩ := Finset.exists_mem_eq_sup _ hne
      fun n ↦ ⌈Real.log (g.t (n + 1)) ^ 2 / Real.log (g.t n)⌉₊
    rw [hk']
    exact le_ciSup (f := fun k : Finset.Icc 1 j ↦
      (⌈g.logEnd (k + 1) ^ 2 / g.logEnd k⌉₊ : ℝ)) (Set.finite_range _).bddAbove ⟨k, hk⟩

/-- **Lemma `lem:levels`(vi)** [INC-P019]: the schedule of `Lift_2^Ψ` is admissible, on the grids
with `x_ℓ → x` and long batches, its confidences tend to `0`, and `Lift_2^Ψ ∈ 𝓜_2`. -/
@[nolint unusedArguments]
theorem levels_two_guard {F : Set (Measure ℝ)} (_hF : IsLawClass F)
    {Ψ : TwoSampleStatistic} (_hΨ : IsGuard F Ψ) {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) (box : Algorithm Unit (Fin 2) ℝ) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) :
    InfoModel (2 : ℕ∞) (liftTwoGuard e box β₀ Ψ) ∧
      ∀ x : ℝ, 1 ≤ x → ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (nhds x) →
        g.HasLongBatches →
          (LiftSchedule.forecast g).IsSchedule g ∧
          (LiftSchedule.forecast g).IsAdmissible (Fintype.card α) β₀ ∧
          Tendsto (LiftSchedule.forecast g).conf atTop (nhds 0) ∧
          Tendsto (fun ℓ ↦ ((LiftSchedule.forecast g).level (g.t ℓ) : ℝ) / Real.log (g.t ℓ)) atTop
            (nhds (x ^ 2)) := by
  refine ⟨infoModel_liftTwoGuard e box β₀ Ψ, fun x hx g hg hlong ↦ ?_⟩
  have hx0 : (0 : ℝ) < x ^ 2 := by positivity
  have hf := tendsto_forecastLevel_div hg
  have hsched := LiftSchedule.isSchedule_forecast g
  have hone (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 1 ≤ LiftSchedule.forecastLevel g ℓ :=
    hsched.one_le_testLevel ℓ hℓ
  have hconf : Tendsto (LiftSchedule.forecast g).conf atTop (𝓝 0) := by
    have h1 : Tendsto (fun ℓ ↦ g.logEnd (ℓ + 2) / LiftSchedule.forecastLevel g ℓ) atTop
        (𝓝 1) := by
      have h2 := (g.tendsto_log_t_add_two_div_log_t hg).div hf hx0.ne'
      rw [div_self hx0.ne'] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      exact div_div_div_cancel_right₀ (g.logEnd_pos hℓ).ne' _ _
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).min
      (((tendsto_const_nhds (x := (0 : ℝ))).max (h1.sub_const 1)).sqrt)
    rw [show min (1 : ℝ) √(max 0 (1 - 1)) = 0 by simp] at h3
    exact h3
  refine ⟨hsched, ?_, hconf, hf.congr' ?_⟩
  · refine isAdmissible_of_batch hβ₀ (f := LiftSchedule.forecastLevel g)
      (C := (x ^ 2 + 1) * (x + 1)) rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl) hone (by positivity) ?_ ?_
      hlong fun δ hδ ↦ ?_
    · filter_upwards [(tendsto_add_atTop_nat 1).eventually
        (hf.eventually_le_const (lt_add_one (x ^ 2))),
        (tendsto_add_atTop_nat 1).eventually (g.eventually_ratio_le hg (lt_add_one x)),
        eventually_ge_atTop 1] with ℓ h1 h2 h3
      rw [div_le_iff₀ (g.logEnd_pos (by omega))] at h1
      refine h1.trans ?_
      rw [g.logEnd_succ_eq h3, mul_assoc]
      have := g.logEnd_nonneg ℓ
      gcongr
    · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
      have h1 : ⌈g.logEnd (ℓ + 1) ^ 2 / g.logEnd ℓ⌉₊ ≤ LiftSchedule.forecastLevel g ℓ :=
        Finset.le_sup (f := fun n ↦ ⌈Real.log (g.t (n + 1)) ^ 2 / Real.log (g.t n)⌉₊)
          (Finset.mem_Icc.2 ⟨hℓ, le_rfl⟩)
      refine le_trans ?_ ((Nat.le_ceil _).trans (Nat.cast_le.2 h1))
      rw [le_div_iff₀ (g.logEnd_pos hℓ), ← sq]
      exact pow_le_pow_left₀ (g.logEnd_nonneg ℓ) (g.logEnd_monotone ℓ.le_succ) 2
    · filter_upwards [hconf.eventually_lt_const hδ, hconf.eventually_lt_const one_pos,
        eventually_ge_atTop 1] with ℓ h1 h2 hℓ
      have h3 : (0 : ℝ) < LiftSchedule.forecastLevel g ℓ := by exact_mod_cast hone ℓ hℓ
      have h4 := (hsched.conf_mem ℓ hℓ).1
      set φ := (LiftSchedule.forecast g).conf ℓ with hφ
      set v := max 0 (g.logEnd (ℓ + 2) / LiftSchedule.forecastLevel g ℓ - 1) with hv
      have h5 : φ = min 1 √v := rfl
      have h6 : φ = √v := h5.trans (min_eq_right (by
        by_contra! h7
        rw [h5, min_eq_left h7.le] at h2
        exact lt_irrefl _ h2))
      have h7 : v = φ ^ 2 := by rw [h6, Real.sq_sqrt (le_max_left _ _)]
      have h8 : g.logEnd (ℓ + 2) / LiftSchedule.forecastLevel g ℓ - 1 ≤ v := le_max_right _ _
      rw [← div_le_iff₀ h3]
      nlinarith
  · filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    simp only [LiftSchedule.forecast, g.batchOf_t_sub_one hℓ]
    rfl

end Incognita.P019
