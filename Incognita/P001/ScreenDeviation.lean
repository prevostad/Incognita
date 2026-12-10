/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ScreenCore
public import Incognita.ForLML.Probability.SubGaussianMaximal
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Layercake

/-! # P001, `lem:u-dev`: the maximal deviation of the screening

The proof of the frozen statement `Incognita.Statements.P001.screen_deviation`, as in the paper:
Step 1 covers `{D' > x}` by the maximal deviations of the partial sums on the blocks
`N 2^{-ℓ-1} < n ≤ N 2^{-ℓ}` (`excess_gt_subset`); Step 2 bounds each block by the maximal
inequality for independent sub-Gaussian sums (`Incognita.measure_exists_le_abs_sum_le_of_iIndepFun`,
the two-sided form of LMLExplore's `measure_exists_le_sum_le_of_iIndepFun`, Doob's inequality of
the paper being Ville's); then the series, its value at `x = 0`, and the expectation
by the layer-cake formula and the Gaussian integral.

## Main statements

* `Incognita.P001.screen_deviation` [INC-P001, Lemma `lem:u-dev`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real

open scoped ENNReal NNReal

namespace Incognita.P001

open Incognita.StochasticBandits

section Peeling

/-- The level `y_ℓ = σ_p √(N_ℓ A_ℓ) + N_ℓ x / 2` of the block `ℓ` in Step 1 of the proof of
[INC-P001, Lemma `lem:u-dev`], `N_ℓ = N 2^{-ℓ}`, `A_ℓ = A + 2ℓ log 2`, is at most
`n ρ_n + n x` for every `n` of the block, `2^ℓ n ≤ N < 2^{ℓ+1} n`. -/
lemma blockLevel_le {σp A x : ℝ} (hσp : 0 < σp) (hA : 0 < A) (hx : 0 ≤ x) {N n ℓ : ℕ}
    (hn : 0 < n) (hℓ : 2 ^ ℓ * n ≤ N) (hℓ' : N < 2 ^ (ℓ + 1) * n) :
    σp * √(N * (1 / 2 : ℝ) ^ ℓ * (A + 2 * ℓ * log 2)) + N * (1 / 2 : ℝ) ^ ℓ * x / 2 ≤
      n * ScreenCore.radius σp A N n + n * x := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h2ℓ : (0 : ℝ) < 2 ^ ℓ := by positivity
  have hℓr : (2 : ℝ) ^ ℓ * n ≤ N := by exact_mod_cast hℓ
  have hℓr' : (N : ℝ) < 2 ^ (ℓ + 1) * n := by exact_mod_cast hℓ'
  have hhalf : (1 / 2 : ℝ) ^ ℓ = (2 ^ ℓ)⁻¹ := by rw [one_div, inv_pow]
  -- `N_ℓ ≤ 2n` and `A_ℓ ≤ A + 2 log (N / n)`
  have hNl : N * (1 / 2 : ℝ) ^ ℓ ≤ 2 * n := by
    rw [hhalf, ← div_eq_mul_inv, div_le_iff₀ h2ℓ]
    rw [pow_succ] at hℓr'
    linarith
  have hlog : ℓ * log 2 ≤ log (N / n) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) ((le_div_iff₀ hn').2 hℓr)
  have hNl0 : 0 ≤ N * (1 / 2 : ℝ) ^ ℓ := by positivity
  have hAl0 : 0 ≤ A + 2 * ℓ * log 2 := by
    have : 0 ≤ (ℓ : ℝ) * log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
    linarith
  have key : √(N * (1 / 2 : ℝ) ^ ℓ * (A + 2 * ℓ * log 2)) ≤
      n * √(2 / n * (A + 2 * log (N / n))) := by
    rw [show (n : ℝ) * √(2 / n * (A + 2 * log (N / n))) =
        √((n : ℝ) ^ 2 * (2 / n * (A + 2 * log (N / n)))) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn'.le]]
    refine Real.sqrt_le_sqrt ?_
    rw [show (n : ℝ) ^ 2 * (2 / n * (A + 2 * log (N / n))) = 2 * n * (A + 2 * log (N / n)) by
      field_simp]
    exact mul_le_mul hNl (by linarith) hAl0 (by positivity)
  have h1 := mul_le_mul_of_nonneg_left key hσp.le
  have h2 : N * (1 / 2 : ℝ) ^ ℓ * x / 2 ≤ n * x := by nlinarith
  unfold ScreenCore.radius
  nlinarith

/-- Step 1 of the proof of [INC-P001, Lemma `lem:u-dev`]: for `x ≥ 0`, the event `{D' > x}` is
covered by the events that `|S_n - nμ| ≥ y_ℓ` for some `n ≤ N 2^{-ℓ}`, `ℓ ≥ 0`. -/
lemma excess_gt_subset {Ω : Type*} (X : ℕ → Ω → ℝ) {μ σp A x : ℝ} (hσp : 0 < σp) (hA : 0 < A)
    (hx : 0 ≤ x) (N : ℕ) :
    {ω | x < ScreenCore.excess σp A N μ (fun i ↦ X i ω)} ⊆
      ⋃ ℓ : ℕ, {ω | ∃ n ≤ N / 2 ^ ℓ,
        σp * √(N * (1 / 2 : ℝ) ^ ℓ * (A + 2 * ℓ * log 2)) + N * (1 / 2 : ℝ) ^ ℓ * x / 2 ≤
          |∑ k ∈ range n, (X k ω - μ)|} := by
  intro ω hω
  simp only [Set.mem_ofPred_eq, ScreenCore.excess] at hω
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Real.iSup_of_isEmpty] at hω
    linarith
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup hω
  set n := (i : ℕ) + 1 with hn_def
  have hn : 0 < n := Nat.succ_pos _
  have hnN : n ≤ N := i.isLt
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlt : x < |(∑ k ∈ range n, X k ω) / n - μ| - ScreenCore.radius σp A N n := by
    rcases lt_max_iff.1 hi with h | h
    · simpa [hn_def] using h
    · linarith
  have hsum : ∑ k ∈ range n, (X k ω - μ) = ((∑ k ∈ range n, X k ω) / n - μ) * n := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_mul, div_mul_cancel₀ _ hn'.ne']
    ring
  have hdev : n * ScreenCore.radius σp A N n + n * x ≤ |∑ k ∈ range n, (X k ω - μ)| := by
    rw [hsum, abs_mul, abs_of_pos hn']
    nlinarith
  -- the block `ℓ = ⌊log₂ (N / n)⌋` of `n`
  set ℓ := Nat.log 2 (N / n)
  have hq : N / n ≠ 0 := (Nat.div_pos hnN hn).ne'
  have h1 : 2 ^ ℓ ≤ N / n := Nat.pow_log_le_self 2 hq
  have h2 : N / n < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hℓ : 2 ^ ℓ * n ≤ N := (Nat.mul_le_mul_right n h1).trans (Nat.div_mul_le_self N n)
  have hℓ' : N < 2 ^ (ℓ + 1) * n :=
    (Nat.lt_div_mul_add hn).trans_le (by nlinarith [Nat.mul_le_mul_right n (Nat.succ_le_of_lt h2)])
  refine Set.mem_iUnion.2 ⟨ℓ, n, (Nat.le_div_iff_mul_le (by positivity)).2 (by linarith), ?_⟩
  exact (blockLevel_le hσp hA hx hn hℓ hℓ').trans hdev

end Peeling

section Tail

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Step 2 of the proof of [INC-P001, Lemma `lem:u-dev`]: the block `ℓ` has probability at most
`2 e^{-A/2} 2^{-ℓ} exp(-N 2^{-ℓ} x² / (8 σ_p²))`. -/
lemma measure_block_le {X : ℕ → Ω → ℝ} {μ σp A x : ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hsub : HasSubgaussianMGF (fun ω ↦ X 0 ω - μ) (σp ^ 2).toNNReal P) (hσp : 0 < σp)
    (hA : 0 < A) (hx : 0 ≤ x) {N : ℕ} (hN : 1 ≤ N) (ℓ : ℕ) :
    P {ω | ∃ n ≤ N / 2 ^ ℓ,
        σp * √(N * (1 / 2 : ℝ) ^ ℓ * (A + 2 * ℓ * log 2)) + N * (1 / 2 : ℝ) ^ ℓ * x / 2 ≤
          |∑ k ∈ range n, (X k ω - μ)|} ≤
      ENNReal.ofReal (2 * exp (-A / 2) *
        ((1 / 2 : ℝ) ^ ℓ * exp (-(N * (1 / 2 : ℝ) ^ ℓ * x ^ 2) / (8 * σp ^ 2)))) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set Nl : ℝ := N * (1 / 2 : ℝ) ^ ℓ with hNl_def
  set Al : ℝ := A + 2 * ℓ * log 2 with hAl_def
  set y := σp * √(Nl * Al) + Nl * x / 2 with hy_def
  have hNl : 0 < Nl := by positivity
  have hAl : 0 < Al := by
    have : 0 ≤ (ℓ : ℝ) * log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
    linarith
  have hsq : 0 < √(Nl * Al) := Real.sqrt_pos.2 (mul_pos hNl hAl)
  have hy : 0 < y := by positivity
  set m := N / 2 ^ ℓ with hm_def
  rcases Nat.eq_zero_or_pos m with hm | hm
  · refine le_trans (measure_mono (?_ : _ ⊆ (∅ : Set Ω))) (by simp)
    rintro ω ⟨n, hn, h⟩
    rw [hm, Nat.le_zero] at hn
    subst hn
    simp only [range_zero, sum_empty, abs_zero] at h
    exact absurd h (not_le.2 hy)
  have hmax := measure_exists_le_abs_sum_le_of_iIndepFun (X := fun k ω ↦ X k ω - μ)
    (hindep.comp (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub_const μ)
    (fun i ↦ hsub.congr_identDistrib ((hident i).comp (measurable_id.sub_const μ)).symm) hy.le m
  refine hmax.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.coe_toNNReal _ (sq_nonneg _)]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hmNl : (m : ℝ) ≤ Nl := by
    have : (m : ℝ) * 2 ^ ℓ ≤ N := by exact_mod_cast Nat.div_mul_le_self N (2 ^ ℓ)
    rw [hNl_def, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact this
  have hy2 : σp ^ 2 * Nl * Al + Nl ^ 2 * x ^ 2 / 4 ≤ y ^ 2 := by
    have hs := Real.sq_sqrt (mul_pos hNl hAl).le
    have hc : 0 ≤ σp * √(Nl * Al) * (Nl * x / 2) := by positivity
    rw [hy_def]
    nlinarith
  have e1 : y ^ 2 / (2 * Nl * σp ^ 2) ≤ y ^ 2 / (2 * m * σp ^ 2) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
  have e2 : Al / 2 + Nl * x ^ 2 / (8 * σp ^ 2) ≤ y ^ 2 / (2 * Nl * σp ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have : (Al / 2 + Nl * x ^ 2 / (8 * σp ^ 2)) * (2 * Nl * σp ^ 2) =
        σp ^ 2 * Nl * Al + Nl ^ 2 * x ^ 2 / 4 := by
      field_simp
      ring
    linarith
  have hexp : -y ^ 2 / (2 * m * σp ^ 2) ≤
      -A / 2 + -(ℓ * log 2) + -(N * (1 / 2 : ℝ) ^ ℓ * x ^ 2) / (8 * σp ^ 2) := by
    rw [neg_div, neg_div, neg_div]
    rw [hAl_def] at e2
    linarith
  have h2ℓ : exp (-(ℓ * log 2)) = (1 / 2 : ℝ) ^ ℓ := by
    rw [exp_neg, Real.exp_natCast_mul, exp_log two_pos, one_div, inv_pow]
  calc 2 * exp (-y ^ 2 / (2 * m * σp ^ 2))
      ≤ 2 * exp (-A / 2 + -(ℓ * log 2) + -(N * (1 / 2 : ℝ) ^ ℓ * x ^ 2) / (8 * σp ^ 2)) := by
        gcongr
    _ = _ := by rw [exp_add, exp_add, h2ℓ]; ring

/-- The tail bound of [INC-P001, Lemma `lem:u-dev`]:
`P(D' > x) ≤ 2 e^{-A/2} ∑_{ℓ ≥ 0} 2^{-ℓ} exp(-N 2^{-ℓ} x² / (8 σ_p²))`. -/
lemma measure_excess_gt_le {X : ℕ → Ω → ℝ} {μ σp A : ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hsub : HasSubgaussianMGF (fun ω ↦ X 0 ω - μ) (σp ^ 2).toNNReal P) (hσp : 0 < σp)
    (hA : 0 < A) {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    P {ω | x < ScreenCore.excess σp A N μ (fun i ↦ X i ω)} ≤
      ENNReal.ofReal (2 * Real.exp (-A / 2)) *
        ∑' ℓ : ℕ, ENNReal.ofReal
          ((1 / 2 : ℝ) ^ ℓ * Real.exp (-(N * (1 / 2 : ℝ) ^ ℓ * x ^ 2) / (8 * σp ^ 2))) := by
  refine (measure_mono (excess_gt_subset X hσp hA hx N)).trans ((measure_iUnion_le _).trans ?_)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun ℓ ↦
    (measure_block_le hindep hident hsub hσp hA hx hN ℓ).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity)]

end Tail

section Consequences

/-- The constant `C_D = 2√(2π) / (1 - 2^{-1/2})` of [INC-P001, Lemma `lem:u-dev`] is less than
`17.2`. -/
lemma constD_lt : 2 * √(2 * π) / (1 - 1 / √2) < 17.2 := by
  have hs : √(2 * π) < 2.507 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.pi_lt_d4]
  have h2 : 1.4142 < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2' : 1 / √2 < 0.7072 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- The Gaussian integral of the term `ℓ` of the series of [INC-P001, Lemma `lem:u-dev`]:
`∫_0^∞ 2^{-ℓ} exp(-N 2^{-ℓ} x² / (8 σ_p²)) dx = σ_p √(2π) / √N · 2^{-ℓ/2}`. -/
lemma lintegral_term_eq {σp : ℝ} (hσp : 0 < σp) {N : ℕ} (hN : 1 ≤ N) (ℓ : ℕ) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal
        ((1 / 2 : ℝ) ^ ℓ * exp (-(N * (1 / 2 : ℝ) ^ ℓ * x ^ 2) / (8 * σp ^ 2))) =
      ENNReal.ofReal (σp * √(2 * π) / √N * (1 / √2) ^ ℓ) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set b : ℝ := N * (1 / 2 : ℝ) ^ ℓ / (8 * σp ^ 2) with hb_def
  have hb : 0 < b := by positivity
  have hrw : ∀ x : ℝ, (1 / 2 : ℝ) ^ ℓ * exp (-(N * (1 / 2 : ℝ) ^ ℓ * x ^ 2) / (8 * σp ^ 2)) =
      (1 / 2 : ℝ) ^ ℓ * exp (-b * x ^ 2) := by
    intro x
    rw [hb_def]
    congr 2
    ring
  simp_rw [hrw]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_exp_neg_mul_sq hb).const_mul _).integrableOn
    (ae_of_all _ fun x ↦ by positivity), integral_const_mul, integral_gaussian_Ioi]
  congr 1
  rw [← sq_eq_sq₀ (by positivity) (by positivity)]
  have hs2 : ((1 / √2 : ℝ) ^ ℓ) ^ 2 = (1 / 2 : ℝ) ^ ℓ := by
    rw [← pow_mul, mul_comm, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have e1 : ((1 / 2 : ℝ) ^ ℓ * (√(π / b) / 2)) ^ 2 = ((1 / 2 : ℝ) ^ ℓ) ^ 2 * (π / b) / 4 := by
    rw [mul_pow, div_pow (√(π / b)), Real.sq_sqrt (by positivity)]
    ring
  have e2 : (σp * √(2 * π) / √N * (1 / √2) ^ ℓ) ^ 2 = σp ^ 2 * (2 * π) / N * (1 / 2 : ℝ) ^ ℓ := by
    rw [mul_pow, div_pow (σp * √(2 * π)), mul_pow, hs2, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hN'.le]
  rw [e1, e2, hb_def]
  field_simp
  ring

/-- The expectation bound of [INC-P001, Lemma `lem:u-dev`]:
`E[D'] ≤ C_D σ_p e^{-A/2} / √N`, by the layer-cake formula and the tail bound. -/
lemma lintegral_excess_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ σp A : ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hsub : HasSubgaussianMGF (fun ω ↦ X 0 ω - μ) (σp ^ 2).toNNReal P) (hσp : 0 < σp)
    (hA : 0 < A) {N : ℕ} (hN : 1 ≤ N) :
    ∫⁻ ω, ENNReal.ofReal (ScreenCore.excess σp A N μ (fun i ↦ X i ω)) ∂P ≤
      ENNReal.ofReal (2 * √(2 * π) / (1 - 1 / √2) * σp * exp (-A / 2) / √N) := by
  have hXm : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
  have hmeas : AEMeasurable (fun ω ↦ ScreenCore.excess σp A N μ (fun i ↦ X i ω)) P := by
    unfold ScreenCore.excess
    refine AEMeasurable.iSup fun n ↦ ?_
    have : AEMeasurable (fun ω ↦ ∑ i ∈ range (n + 1), X i ω) P :=
      Finset.aemeasurable_fun_sum _ fun i _ ↦ hXm i
    fun_prop
  have hnn : 0 ≤ᵐ[P] fun ω ↦ ScreenCore.excess σp A N μ (fun i ↦ X i ω) :=
    ae_of_all _ fun ω ↦ Real.iSup_nonneg fun _ ↦ le_max_right _ _
  have hr0 : (0 : ℝ) ≤ 1 / √2 := by positivity
  have hr1 : 1 / √2 < (1 : ℝ) := by
    rw [div_lt_one (by positivity), Real.lt_sqrt (by norm_num)]
    norm_num
  set K : ℝ := σp * √(2 * π) / √N with hK
  have hK0 : 0 ≤ K := by positivity
  rw [lintegral_eq_lintegral_meas_lt P hnn hmeas]
  calc ∫⁻ t in Set.Ioi 0, P {ω | t < ScreenCore.excess σp A N μ (fun i ↦ X i ω)}
      ≤ ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (2 * Real.exp (-A / 2)) *
          ∑' ℓ : ℕ, ENNReal.ofReal
            ((1 / 2 : ℝ) ^ ℓ * Real.exp (-(N * (1 / 2 : ℝ) ^ ℓ * t ^ 2) / (8 * σp ^ 2))) :=
        setLIntegral_mono' measurableSet_Ioi fun t ht ↦
          measure_excess_gt_le hindep hident hsub hσp hA hN (le_of_lt ht)
    _ = ENNReal.ofReal (2 * Real.exp (-A / 2)) * ∑' ℓ : ℕ, ENNReal.ofReal (K * (1 / √2) ^ ℓ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum fun ℓ ↦ by fun_prop]
        simp_rw [lintegral_term_eq hσp hN, hK]
    _ = ENNReal.ofReal (2 * √(2 * π) / (1 - 1 / √2) * σp * exp (-A / 2) / √N) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun ℓ ↦ by positivity)
          ((summable_geometric_of_lt_one hr0 hr1).mul_left K), tsum_mul_left,
          tsum_geometric_of_lt_one hr0 hr1, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hK]
        ring

end Consequences

/-- [INC-P001, Lemma `lem:u-dev`] Let `X_1, X_2, …` be i.i.d. with mean `μ` and
`E e^{λ(X_1 - μ)} ≤ e^{λ² σ_p² / 2}` for all `λ ∈ ℝ`. Let `N ≥ 1`, `A > 0`,
`ρ_n := σ_p √((2/n)(A + 2 log(N/n)))` for `n ∈ [N]`, `μ̂(n)` the mean of `X_1, …, X_n`, and
`D' := max_{1 ≤ n ≤ N} (|μ̂(n) - μ| - ρ_n)_+`. Then, for every `x ≥ 0`,
`P(D' > x) ≤ 2 e^{-A/2} ∑_{ℓ ≥ 0} 2^{-ℓ} exp(-N 2^{-ℓ} x² / (8 σ_p²))`. In particular
`P(D' > 0) ≤ 4 e^{-A/2}` and `E[D'] ≤ C_D σ_p e^{-A/2} / √N`, where
`C_D := 2√(2π) / (1 - 2^{-1/2}) < 17.2`.

The hypothesis `∫ X 0 dP = μ` is not used: the sub-Gaussian bound already centres `X 0` at `μ`.
Nor is `[IsProbabilityMeasure P]`, which follows from the independence (`nolint unusedArguments`:
the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem screen_deviation
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (μ σp A : ℝ) (N : ℕ)
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) P P)
    (_hmean : ∫ ω, X 0 ω ∂P = μ) (hσp : 0 < σp)
    (hsub : ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ X 0 ω - μ) (σp ^ 2).toNNReal P)
    (hN : 1 ≤ N) (hA : 0 < A) :
    (∀ x : ℝ, 0 ≤ x →
      P {ω | x < Incognita.StochasticBandits.ScreenCore.excess σp A N μ (fun i ↦ X i ω)} ≤
        ENNReal.ofReal (2 * Real.exp (-A / 2)) *
          ∑' ℓ : ℕ, ENNReal.ofReal
            ((1 / 2 : ℝ) ^ ℓ * Real.exp (-(N * (1 / 2 : ℝ) ^ ℓ * x ^ 2) / (8 * σp ^ 2)))) ∧
    P {ω | 0 < Incognita.StochasticBandits.ScreenCore.excess σp A N μ (fun i ↦ X i ω)} ≤
      ENNReal.ofReal (4 * Real.exp (-A / 2)) ∧
    ∫⁻ ω, ENNReal.ofReal
        (Incognita.StochasticBandits.ScreenCore.excess σp A N μ (fun i ↦ X i ω)) ∂P ≤
      ENNReal.ofReal
        (2 * √(2 * Real.pi) / (1 - 1 / √2) * σp * Real.exp (-A / 2) / √N) ∧
    2 * √(2 * Real.pi) / (1 - 1 / √2) < 17.2 := by
  refine ⟨fun x hx ↦ measure_excess_gt_le hindep hident hsub hσp hA hN hx, ?_,
    lintegral_excess_le hindep hident hsub hσp hA hN, constD_lt⟩
  refine (measure_excess_gt_le hindep hident hsub hσp hA hN le_rfl).trans_eq ?_
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
    zero_div, exp_zero, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_geometric_two,
    tsum_geometric_two, ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

end Incognita.P001
