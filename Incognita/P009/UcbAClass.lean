/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.AnytimeUpper
public import Incognita.P009.PointwiseRemainder
public import Incognita.P009.UcbC
public import LMLExplore.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # P009, `thm:sc`(iv): `UCB-A` with `β = 3/2` in the class `𝒮_C`

The proof of the frozen statement [INC-P009, Theorem `thm:sc`(iv)], as in the paper. With
`ℓ(t) = anytimeLevel (3/2) κ ℓ_min t`, `ℓ_min ≥ max {1, 1 - κ}`, `b_t = √(2 ℓ(t))`, `L = log t`:

* Step 1, the level: `monotone_anytimeLevel_three_halves` and `anytimeLevel_three_halves_le`
  (`ℓ(t) ≤ L - (3/2) log L + max {ℓ_min, -κ}`), and `eventually_pstar_three_halves_le`
  (`p*(b_s, m) ≤ 48 e^κ (log s)⁴ / s`);
* Step 2, the pointwise coefficient: `summable_pointwise_failure` (the two series of `R_T(Δ)`
  converge at a fixed gap) and `eventually_pointwise_remainder_le`;
* Step 3, the class: `exists_gamma_le_mul_log`, `Γ(T) ≤ G log T` for every `T ≥ 2`;
* `ucbA_sc_upper_anytime`: the frozen statement.
-/

@[expose] public section

open MeasureTheory Finset Filter

open ProbabilityTheory (gaussianReal gaussianPDFReal cdf)

open scoped Topology

namespace Incognita.P009

/-! ### The level -/

/-- [INC-P009, proof of Theorem `thm:sc`(iv), Step 1] The level (`eq:level`) with `β = 3/2` is
non-decreasing when `ℓ_min ≥ 1 - κ`: `L ↦ L - (3/2) log L` is non-decreasing on `[3/2, ∞)`, and at
most `1` on `[1, 3/2]`, where the floor `ℓ_min` is active. -/
lemma monotone_anytimeLevel_three_halves {κ ℓmin : ℝ} (h : 1 - κ ≤ ℓmin) :
    Monotone (StochasticBandits.anytimeLevel (3 / 2) κ ℓmin) := by
  intro t t' htt'
  have h1 := Real.one_le_log_natCast_of_three_le (le_max_right t 3)
  have h2 : Real.log (max t 3 : ℕ) ≤ Real.log (max t' 3 : ℕ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast max_le_max_right 3 htt')
  simp only [StochasticBandits.anytimeLevel]
  set L := Real.log (max t 3 : ℕ)
  set L' := Real.log (max t' 3 : ℕ)
  have hL0 : 0 < L := by linarith
  refine max_le (le_max_left _ _) ?_
  rcases le_or_gt (3 / 2) L with h3 | h3
  · refine le_max_of_le_right ?_
    have h4 := Real.log_le_sub_one_of_pos (div_pos (hL0.trans_le h2) hL0)
    rw [Real.log_div (by linarith) hL0.ne'] at h4
    have h5 : 3 / 2 * (L' / L - 1) ≤ L' - L := by
      rw [div_sub_one hL0.ne', ← mul_div_assoc, div_le_iff₀ hL0]
      nlinarith
    linarith
  · refine le_max_of_le_left (le_trans ?_ h)
    have h4 := Real.one_sub_inv_le_log_of_pos hL0
    have h5 : L - 3 / 2 * (1 - L⁻¹) ≤ 1 := by
      have h6 : L * L⁻¹ = 1 := mul_inv_cancel₀ hL0.ne'
      have h7 : 0 < L⁻¹ := inv_pos.2 hL0
      nlinarith [mul_nonneg h7.le (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3.le))]
    linarith

/-- [INC-P009, proof of Theorem `thm:sc`(iv), Step 1] For `t ≥ 3`, the level with `β = 3/2` is at
most `log t - (3/2) log log t + max {ℓ_min, -κ}`. -/
lemma anytimeLevel_three_halves_le (κ ℓmin : ℝ) {t : ℕ} (ht : 3 ≤ t) :
    StochasticBandits.anytimeLevel (3 / 2) κ ℓmin t ≤
      Real.log t - 3 / 2 * Real.log (Real.log t) + max ℓmin (-κ) := by
  have h1 := Real.one_le_log_natCast_of_three_le ht
  have h2 := Real.log_le_sub_one_of_pos (half_pos (zero_lt_one.trans_le h1))
  rw [Real.log_div (by linarith) two_ne_zero] at h2
  have h3 : 0 ≤ Real.log t - 3 / 2 * Real.log (Real.log t) := by linarith [Real.log_two_lt_d9]
  rw [StochasticBandits.anytimeLevel_of_three_le ht]
  exact max_le (by linarith [le_max_left ℓmin (-κ)]) (by linarith [le_max_right ℓmin (-κ)])

/-- The boundary `b_t = √(2 ℓ(t))` is at least `1` when `ℓ_min ≥ 1`. -/
lemma one_le_sqrt_two_mul_anytimeLevel {β κ ℓmin : ℝ} (h : 1 ≤ ℓmin) (t : ℕ) :
    1 ≤ √(2 * StochasticBandits.anytimeLevel β κ ℓmin t) := by
  have : ℓmin ≤ StochasticBandits.anytimeLevel β κ ℓmin t := le_max_left _ _
  exact Real.one_le_sqrt.2 (by linarith)

/-- [INC-P009, proof of Theorem `thm:sc`(iv)] For `β = 3/2`, large `s` and `1 ≤ m ≤ s`,
`p*(b_s, m) ≤ 48 e^κ (log s)⁴ / s` (`lem:3-pstar` and (`eq:3-phi`)). -/
lemma eventually_pstar_three_halves_le (κ ℓmin : ℝ) :
    ∀ᶠ s : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ s →
      ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        cdf (gaussianReal 0 1)
          (-(√(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s) / √(1 + (η : ℝ)))) ≤
      48 * Real.exp κ * (Real.log s ^ 4 / s) := by
  filter_upwards [eventually_anytimeLevel_bounds (β := 3 / 2) (κ := κ) (ℓmin := ℓmin)
    (by norm_num), eventually_ge_atTop 1] with s ⟨h1, h2, h3, h4, _⟩ hs m hm hms
  set b := √(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hb1 : 1 ≤ b := (one_le_sq_iff₀ (Real.sqrt_nonneg _)).1 (h1.trans h2)
  have hφ0 := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 b
  have hlogm : Real.log m ≤ Real.log s := Real.log_le_log hm0 (by exact_mod_cast hms)
  have hlogm0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have he : Real.exp (1 / 2) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hφ : gaussianPDFReal 0 1 b / b ≤ Real.exp κ * Real.log s ^ 2 / s := by
    refine ((div_le_self hφ0 hb1).trans h4).trans ?_
    gcongr
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have hpoly : (b ^ 2 + 1) * Real.log m + 1 ≤ 6 * Real.log s ^ 2 := by
    calc (b ^ 2 + 1) * Real.log m + 1 ≤ (4 * Real.log s + 1) * Real.log s + 1 := by gcongr
      _ ≤ 6 * Real.log s ^ 2 := by nlinarith
  calc _ ≤ 4 * Real.exp (1 / 2) * ((b ^ 2 + 1) * Real.log m + 1) * (gaussianPDFReal 0 1 b / b) :=
        (pstar_bound hb1 hm).trans (min_le_right _ _)
    _ ≤ 4 * 2 * (6 * Real.log s ^ 2) * (Real.exp κ * Real.log s ^ 2 / s) := by gcongr
    _ = _ := by ring

/-! ### The pointwise coefficient -/

/-- [INC-P009, proof of Theorem `thm:sc`(iv), Step 2, first sum and third term] For `β = 3/2`,
`Δ > 0` and large `s`, with `h₁(x) = 1 + 4/x + 8/x²`:
`s Φ̄(b_s) e^{-b_s Δ/2} h₁(b_s Δ) ≤ e^κ h₁(Δ) (log s)^{-2}`. -/
lemma eventually_mul_drift_failure_le {κ ℓmin Δ : ℝ} (hℓmin : 1 ≤ ℓmin) (hΔ : 0 < Δ) :
    ∀ᶠ s : ℕ in atTop,
      cdf (gaussianReal 0 1) (-√(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s)) *
          Real.exp (-(√(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s) * Δ / 2)) *
          (1 + 4 / (√(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s) * Δ) +
            8 / (√(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s) * Δ) ^ 2) ≤
        Real.exp κ * (1 + 4 / Δ + 8 / Δ ^ 2) * ((s : ℝ) * Real.log s ^ (2 : ℝ))⁻¹ := by
  filter_upwards [eventually_anytimeLevel_bounds (β := 3 / 2) (κ := κ) (ℓmin := ℓmin)
    (by norm_num), (tendsto_log_rpow_mul_exp_neg_sqrt_log (7 / 2) (half_pos hΔ)).eventually_le_const
      one_pos, eventually_ge_atTop 1] with s ⟨h1, h2, _, h4, _⟩ h5 hs
  have hb1 := one_le_sqrt_two_mul_anytimeLevel (β := 3 / 2) (κ := κ) hℓmin s
  set b := √(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s)
  set L := Real.log s
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hL0 : 0 < L := by linarith
  have hb0 : 0 < b := by linarith
  have hφ0 := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 b
  have hbL : √L ≤ b := Real.sqrt_le_iff.2 ⟨hb0.le, h2⟩
  have e1 : cdf (gaussianReal 0 1) (-b) ≤ Real.exp κ * L ^ (3 / 2 : ℝ) / s :=
    ((cdf_neg_le_gaussianPDFReal_div hb0).trans (div_le_self hφ0 hb1)).trans h4
  have e2 : Real.exp (-(b * Δ / 2)) ≤ Real.exp (-(Δ / 2) * √L) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hbL hΔ.le
    linarith
  have hbΔ : Δ ≤ b * Δ := le_mul_of_one_le_left hΔ.le hb1
  have e3 : 1 + 4 / (b * Δ) + 8 / (b * Δ) ^ 2 ≤ 1 + 4 / Δ + 8 / Δ ^ 2 := by gcongr
  have e4 : L ^ (3 / 2 : ℝ) * Real.exp (-(Δ / 2) * √L) ≤ (L ^ (2 : ℝ))⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    calc _ = L ^ (3 / 2 : ℝ) * L ^ (2 : ℝ) * Real.exp (-(Δ / 2) * √L) := by ring
      _ = L ^ (7 / 2 : ℝ) * Real.exp (-(Δ / 2) * √L) := by
          rw [← Real.rpow_add hL0]; norm_num
      _ ≤ 1 := h5
  calc _ ≤ Real.exp κ * L ^ (3 / 2 : ℝ) / s * Real.exp (-(Δ / 2) * √L) *
        (1 + 4 / Δ + 8 / Δ ^ 2) := by gcongr
    _ = Real.exp κ * (1 + 4 / Δ + 8 / Δ ^ 2) *
          ((s : ℝ)⁻¹ * (L ^ (3 / 2 : ℝ) * Real.exp (-(Δ / 2) * √L))) := by ring
    _ ≤ Real.exp κ * (1 + 4 / Δ + 8 / Δ ^ 2) * ((s : ℝ)⁻¹ * (L ^ (2 : ℝ))⁻¹) := by gcongr
    _ = _ := by rw [mul_inv]

/-- [INC-P009, proof of Theorem `thm:sc`(iv), Step 2, the two sums] At a fixed gap `Δ > 0`, the
series over `s` of the anytime failures in `R_T(Δ)` converges. -/
lemma summable_pointwise_failure {κ ℓmin Δ : ℝ} (hℓmin : 1 ≤ ℓmin) (hΔ : 0 < Δ) :
    Summable fun s : ℕ ↦
      cdf (gaussianReal 0 1) (-√(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s)) *
          Real.exp (-(√(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s) * Δ / 2)) *
          (1 + 4 / (√(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s) * Δ) +
            8 / (√(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s) * Δ) ^ 2) +
        cdf (gaussianReal 0 1)
            (-(√(s : ℝ) * Δ / 2 - √(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s))) *
          ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log s / Real.log (1 + (η : ℝ))⌋₊ + 1) *
            cdf (gaussianReal 0 1)
              (-(√(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s) / √(1 + (η : ℝ)))) := by
  have hcdf0 := ProbabilityTheory.cdf_nonneg (gaussianReal 0 1)
  refine Summable.add ?_ ?_
  · refine Summable.of_norm_bounded_eventually_nat ((Real.summable_inv_mul_log_rpow (p := 2)
      (by norm_num)).mul_left (Real.exp κ * (1 + 4 / Δ + 8 / Δ ^ 2))) ?_
    filter_upwards [eventually_mul_drift_failure_le (κ := κ) hℓmin hΔ] with s hs
    have := hcdf0 (-√(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s))
    rwa [Real.norm_of_nonneg (by positivity)]
  · -- `p* ≤ 1`, and `Φ̄(√s Δ / 2 - b_s) ≤ Φ̄(√s Δ / 4)` for large `s`
    have hsum : Summable fun s : ℕ ↦ cdf (gaussianReal 0 1) (0 - Δ / 4 * √(s : ℝ)) := by
      refine (summable_nat_add_iff 1).1 ?_
      simpa only [Nat.cast_add, Nat.cast_one] using (tsum_cdf_sub_mul_sqrt_le 0
        (by positivity : 0 < Δ / 4)).1
    refine Summable.of_norm_bounded_eventually_nat hsum ?_
    have hsqrt : Tendsto (fun s : ℕ ↦ √(s : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_anytimeLevel_bounds (β := 3 / 2) (κ := κ) (ℓmin := ℓmin)
      (by norm_num), hsqrt.eventually_ge_atTop (64 / Δ ^ 2), eventually_ge_atTop 1]
      with s ⟨h1, _, h3, _, h5⟩ h6 hs
    have hb1 := one_le_sqrt_two_mul_anytimeLevel (β := 3 / 2) (κ := κ) hℓmin s
    set b := √(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s)
    have hp0 := pstar_nonneg b s
    have hp1 := (pstar_bound hb1 hs).trans (min_le_left _ _)
    rw [Real.norm_of_nonneg (mul_nonneg (hcdf0 _) hp0)]
    refine (mul_le_of_le_one_right (hcdf0 _) hp1).trans
      (ProbabilityTheory.monotone_cdf _ ?_)
    have hs2 : √(s : ℝ) * √(s : ℝ) = s := Real.mul_self_sqrt (Nat.cast_nonneg s)
    have hLs : Real.log s ≤ √(s : ℝ) := by
      rw [← Real.sqrt_eq_rpow] at h5
      exact (le_self_pow₀ h1 (by norm_num)).trans h5
    have hbs : b ≤ √(s : ℝ) * Δ / 4 := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [div_le_iff₀ (by positivity)] at h6
      have h7 := mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg (s : ℝ))
      calc b ^ 2 ≤ 4 * √(s : ℝ) := h3.trans (by linarith)
        _ ≤ (√(s : ℝ) * Δ / 4) ^ 2 := by nlinarith
    linarith

/-- [INC-P009, proof of Theorem `thm:sc`(iv), Step 2] At a fixed gap `Δ > 0`, the remainder
`R_T(Δ)` of `lem:3-pointwise` for the level with `β = 3/2` is bounded for large `T`. -/
lemma eventually_pointwise_remainder_le {κ ℓmin Δ : ℝ} (hℓmin : 1 ≤ ℓmin) (hΔ : 0 < Δ) :
    let b : ℕ → ℝ := fun t ↦ √(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin t)
    let h₁ : ℝ → ℝ := fun x ↦ 1 + 4 / x + 8 / x ^ 2
    let Φbar : ℝ → ℝ := fun x ↦ cdf (gaussianReal 0 1) (-x)
    let pstar : ℝ → ℕ → ℝ := fun x m ↦
      ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        Φbar (x / √(1 + (η : ℝ)))
    ∃ B : ℝ, ∀ᶠ T : ℕ in atTop, Δ ^ 2 / 2 * ∑ s ∈ Ico 1 T,
        (Φbar (b s) * Real.exp (-(b s * Δ / 2)) * h₁ (b s * Δ) +
          Φbar (√(s : ℝ) * Δ / 2 - b s) * pstar (b s) s) +
      Δ ^ 2 / 2 * T * Φbar (b T) * Real.exp (-(b T * Δ / 2)) * h₁ (b T * Δ) +
      2 * (b T ^ 2 + 1) * pstar (b T) (T - 1) ≤ B := by
  intro b h₁ Φbar pstar
  have hsum := summable_pointwise_failure (κ := κ) hℓmin hΔ
  set f : ℕ → ℝ := fun s ↦ Φbar (b s) * Real.exp (-(b s * Δ / 2)) * h₁ (b s * Δ) +
    Φbar (√(s : ℝ) * Δ / 2 - b s) * pstar (b s) s with hf
  have hΦ0 : ∀ x, 0 ≤ Φbar x := fun x ↦ ProbabilityTheory.cdf_nonneg _ _
  have hf0 : ∀ s, 0 ≤ f s := fun s ↦ by
    have h1 : 0 < b s := zero_lt_one.trans_le (one_le_sqrt_two_mul_anytimeLevel hℓmin s)
    have := hΦ0 (b s)
    have := mul_nonneg (hΦ0 (√(s : ℝ) * Δ / 2 - b s)) (pstar_nonneg (b s) s)
    simp only [hf]
    positivity
  refine ⟨Δ ^ 2 / 2 * ∑' s, f s + Δ ^ 2 / 2 * (Real.exp κ * h₁ Δ) + 480 * Real.exp κ, ?_⟩
  filter_upwards [eventually_mul_drift_failure_le (κ := κ) hℓmin hΔ,
    eventually_pstar_three_halves_le κ ℓmin, eventually_anytimeLevel_bounds (β := 3 / 2) (κ := κ)
      (ℓmin := ℓmin) (by norm_num), eventually_ge_atTop 2] with T h3 h4 ⟨h1, _, h6, _, h7⟩ hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hT0 : (0 : ℝ) < T := by linarith
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun s _ ↦ hf0 s) (by positivity)
  · -- the final failure at the margin `Δ / 2`
    have e1 : 1 ≤ Real.log T ^ (2 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    have hh : 0 ≤ Real.exp κ * h₁ Δ := by positivity
    calc _ = Δ ^ 2 / 2 * (T * (Φbar (b T) * Real.exp (-(b T * Δ / 2)) * h₁ (b T * Δ))) := by ring
      _ ≤ Δ ^ 2 / 2 * (T * (Real.exp κ * h₁ Δ * ((T : ℝ) * Real.log T ^ (2 : ℝ))⁻¹)) := by
          gcongr
      _ = Δ ^ 2 / 2 * (Real.exp κ * h₁ Δ * (Real.log T ^ (2 : ℝ))⁻¹) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right hh (inv_le_one_of_one_le₀ e1)) (by positivity)
  · -- the final failure at the maximal bound
    have hL : Real.log T * Real.log T ^ 4 ≤ T := by
      rw [← Real.sqrt_eq_rpow] at h7
      calc _ ≤ √(T : ℝ) * √(T : ℝ) := by
            gcongr
            exact (le_self_pow₀ h1 (by norm_num)).trans h7
        _ = T := Real.mul_self_sqrt hT0.le
    have hb2 : b T ^ 2 + 1 ≤ 5 * Real.log T := by simp only [b]; linarith
    calc _ ≤ 2 * (5 * Real.log T) * (48 * Real.exp κ * (Real.log T ^ 4 / T)) := by
          gcongr
          · exact pstar_nonneg _ _
          · exact h4 (T - 1) (by omega) (by omega)
      _ = 480 * Real.exp κ * (Real.log T * Real.log T ^ 4 / T) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hT0).2 hL)

/-! ### The class -/

/-- [INC-P009, proof of Theorem `thm:sc`(iv), Step 3, first sum] There is `D ≥ 0` with
`Ψ₂(-b_s) ≤ D / s` for every `s ≥ 1`, for the level with `β = 3/2`. -/
lemma exists_psi_le_div (κ ℓmin : ℝ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ s : ℕ, 1 ≤ s →
    ∫ z, max (z - √(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s)) 0 ^ 2
      ∂gaussianReal 0 1 ≤ D * (s : ℝ)⁻¹ := by
  have hbdd : BddAbove (Set.range fun s : ℕ ↦ (s : ℝ) *
      ∫ z, max (z - √(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin s)) 0 ^ 2
        ∂gaussianReal 0 1) := by
    refine IsBoundedUnder.bddAbove_range ⟨5 * Real.exp κ, ?_⟩
    rw [eventually_map]
    filter_upwards [eventually_psi_le (β := 3 / 2) (κ := κ) (ℓmin := ℓmin) (by norm_num),
      eventually_ge_atTop 1] with s hs hs1
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    rw [sub_self, Real.rpow_zero, mul_one] at hs
    calc _ ≤ (s : ℝ) * (5 * Real.exp κ * (s : ℝ)⁻¹) := by gcongr
      _ = _ := by field_simp
  obtain ⟨D, hD⟩ := hbdd
  refine ⟨D, by simpa using hD ⟨0, rfl⟩, fun s hs ↦ ?_⟩
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  rw [← div_eq_mul_inv, le_div_iff₀ hs0, mul_comm]
  exact hD ⟨s, rfl⟩

/-- [INC-P009, proof of Theorem `thm:sc`(iv), Step 3] For the level with `β = 3/2`, the level and
the remainder `Γ` of `prop:ucba` are at most `E log T` and `G log T` for every `T ≥ 2`. -/
lemma exists_gamma_le_mul_log {κ ℓmin : ℝ} (hℓmin : 1 ≤ ℓmin) :
    let b : ℕ → ℝ := fun t ↦ √(2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin t)
    let h : ℝ → ℝ := fun x ↦ 1 + √(2 / Real.pi) / x + 1 / (2 * x ^ 2)
    let Ψ₂neg : ℝ → ℝ := fun x ↦ ∫ z, max (z - x) 0 ^ 2 ∂gaussianReal 0 1
    let pstar : ℝ → ℕ → ℝ := fun x m ↦
      ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        cdf (gaussianReal 0 1) (-(x / √(1 + (η : ℝ))))
    ∃ E G : ℝ, 0 ≤ E ∧ 0 ≤ G ∧ ∀ T : ℕ, 2 ≤ T →
      StochasticBandits.anytimeLevel (3 / 2) κ ℓmin T ≤ E * Real.log T ∧
      ∑ s ∈ Ico 1 T,
          (if b s < b T then
            min (h (b T) * Ψ₂neg (b s) / (2 * (1 - b s / b T) ^ 2))
              (8 * Ψ₂neg (b s) + (2 * b T ^ 2 + 1.34) * pstar (b s) s / s)
          else 8 * Ψ₂neg (b s) + (2 * b T ^ 2 + 1.34) * pstar (b s) s / s) +
        2 * T * Ψ₂neg (b T) + 2 * (b T ^ 2 + 1) * pstar (b T) (T - 1) ≤ G * Real.log T := by
  intro b h Ψ₂neg pstar
  obtain ⟨D, hD0, hD⟩ := exists_psi_le_div κ ℓmin
  have hb1 : ∀ t, 1 ≤ b t := fun t ↦ one_le_sqrt_two_mul_anytimeLevel hℓmin t
  have hp0 : ∀ x m, 0 ≤ pstar x m := fun x m ↦ pstar_nonneg x m
  -- the series of `p*(b_s, s) / s`
  have hsum : Summable fun s : ℕ ↦ pstar (b s) s / s := by
    refine Summable.of_norm_bounded_eventually_nat ((Real.summable_nat_rpow_inv.2
      (show (1 : ℝ) < 3 / 2 by norm_num)).mul_left (48 * Real.exp κ)) ?_
    filter_upwards [eventually_pstar_three_halves_le κ ℓmin, eventually_anytimeLevel_bounds
      (β := 3 / 2) (κ := κ) (ℓmin := ℓmin) (by norm_num), eventually_ge_atTop 1]
      with s h1 ⟨_, _, _, _, h5⟩ hs
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
    rw [Real.norm_of_nonneg (div_nonneg (hp0 _ _) hs0.le)]
    calc _ ≤ 48 * Real.exp κ * (Real.log s ^ 4 / s) / s := by gcongr; exact h1 s hs le_rfl
      _ ≤ 48 * Real.exp κ * ((s : ℝ) ^ (1 / 2 : ℝ) / s) / s := by gcongr
      _ = 48 * Real.exp κ * ((s : ℝ) ^ (1 / 2 : ℝ) / (s : ℝ) ^ 2) := by ring
      _ = _ := by
          rw [← Real.rpow_natCast (s : ℝ) 2, ← Real.rpow_sub hs0, ← Real.rpow_neg hs0.le]
          norm_num
  set S := ∑' s : ℕ, pstar (b s) s / s
  have hS0 : 0 ≤ S := tsum_nonneg fun s ↦ div_nonneg (hp0 _ _) (Nat.cast_nonneg s)
  set M₁ := max ℓmin (-κ)
  have hM₁ : 1 ≤ M₁ := hℓmin.trans (le_max_left _ _)
  refine ⟨2 + 2 * M₁, 28 * D + (4 * (2 + 2 * M₁) + 2.68) * S + 4 * (2 + 2 * M₁) + 4,
    by linarith, by positivity, fun T hT ↦ ?_⟩
  set lam := Real.log T with hlam
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hlam1 : 1 ≤ 2 * lam := by
    have : Real.log 2 ≤ lam := Real.log_le_log two_pos (by exact_mod_cast hT)
    linarith [Real.log_two_gt_d9]
  -- the level
  have hℓ : StochasticBandits.anytimeLevel (3 / 2) κ ℓmin T ≤ (2 + 2 * M₁) * lam := by
    have hgen : ∀ t : ℕ, 3 ≤ t →
        StochasticBandits.anytimeLevel (3 / 2) κ ℓmin t ≤ Real.log t + M₁ := fun t ht ↦ by
      have h4 := anytimeLevel_three_halves_le κ ℓmin ht
      have h5 := Real.log_nonneg (Real.one_le_log_natCast_of_three_le ht)
      linarith
    have h3 : StochasticBandits.anytimeLevel (3 / 2) κ ℓmin T ≤ 2 * lam + M₁ := by
      rcases Nat.lt_or_ge T 3 with h | h
      · have hT2 : T = 2 := by omega
        have e : StochasticBandits.anytimeLevel (3 / 2) κ ℓmin T =
            StochasticBandits.anytimeLevel (3 / 2) κ ℓmin 3 := by
          rw [hT2]; simp [StochasticBandits.anytimeLevel]
        have h6 : Real.log (3 : ℕ) ≤ 2 * lam := by
          rw [hlam, hT2, ← Real.log_rpow (by norm_num)]
          exact Real.log_le_log (by norm_num) (by norm_num)
        exact e.le.trans ((hgen 3 le_rfl).trans (add_le_add h6 le_rfl))
      · linarith [hgen T h]
    nlinarith
  refine ⟨hℓ, ?_⟩
  have hbT2 : b T ^ 2 = 2 * StochasticBandits.anytimeLevel (3 / 2) κ ℓmin T :=
    Real.sq_sqrt (by linarith [le_max_left ℓmin (Real.log (max T 3 : ℕ) -
      3 / 2 * Real.log (Real.log (max T 3 : ℕ)) - κ), show _ ≤
        StochasticBandits.anytimeLevel (3 / 2) κ ℓmin T from le_max_left _ _])
  have hbT : b T ^ 2 ≤ 2 * ((2 + 2 * M₁) * lam) := by rw [hbT2]; linarith
  -- the terms of the sum, bounded by the second entry of the minimum
  have hterm : ∀ s ∈ Ico 1 T, (if b s < b T then
        min (h (b T) * Ψ₂neg (b s) / (2 * (1 - b s / b T) ^ 2))
          (8 * Ψ₂neg (b s) + (2 * b T ^ 2 + 1.34) * pstar (b s) s / s)
      else 8 * Ψ₂neg (b s) + (2 * b T ^ 2 + 1.34) * pstar (b s) s / s) ≤
        8 * D * (s : ℝ)⁻¹ + (2 * b T ^ 2 + 1.34) * (pstar (b s) s / s) := by
    intro s hs
    have h1 : 8 * Ψ₂neg (b s) + (2 * b T ^ 2 + 1.34) * pstar (b s) s / s ≤
        8 * D * (s : ℝ)⁻¹ + (2 * b T ^ 2 + 1.34) * (pstar (b s) s / s) := by
      have := hD s (mem_Ico.1 hs).1
      rw [mul_div_assoc]
      refine add_le_add ?_ le_rfl
      calc _ ≤ 8 * (D * (s : ℝ)⁻¹) := by gcongr
        _ = _ := by ring
    split_ifs
    · exact (min_le_right _ _).trans h1
    · exact h1
  have hharm : ∑ s ∈ Ico 1 T, (s : ℝ)⁻¹ ≤ 1 + lam := by
    refine le_trans ?_ (harmonic_le_one_add_log T)
    rw [harmonic_eq_sum_Icc]
    push_cast
    exact sum_le_sum_of_subset_of_nonneg (fun s hs ↦ by
      rw [mem_Ico] at hs; exact mem_Icc.2 ⟨hs.1, hs.2.le⟩) fun s _ _ ↦ by positivity
  have hS : ∑ s ∈ Ico 1 T, pstar (b s) s / s ≤ S :=
    hsum.sum_le_tsum _ fun s _ ↦ div_nonneg (hp0 _ _) (Nat.cast_nonneg s)
  have h1 := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h1
  have h2 : 2 * T * Ψ₂neg (b T) ≤ 2 * D := by
    calc _ ≤ 2 * T * (D * (T : ℝ)⁻¹) := by gcongr; exact hD T (by omega)
      _ = 2 * D := by field_simp
  have h3 : 2 * (b T ^ 2 + 1) * pstar (b T) (T - 1) ≤ 2 * (b T ^ 2 + 1) :=
    mul_le_of_le_one_right (by positivity)
      ((pstar_bound (hb1 T) (by omega)).trans (min_le_left _ _))
  have h4 : 8 * D * ∑ s ∈ Ico 1 T, (s : ℝ)⁻¹ ≤ 8 * D * (3 * lam) := by gcongr; linarith
  have h5 : (2 * b T ^ 2 + 1.34) * ∑ s ∈ Ico 1 T, pstar (b s) s / s ≤
      (2 * (2 * ((2 + 2 * M₁) * lam)) + 1.34 * (2 * lam)) * S := by
    gcongr
    · exact sum_nonneg fun s _ ↦ div_nonneg (hp0 _ _) (Nat.cast_nonneg s)
    · linarith
  have h6 : 2 * D ≤ 2 * D * (2 * lam) := le_mul_of_one_le_right (by positivity) hlam1
  calc _ ≤ 8 * D * (3 * lam) + (2 * (2 * ((2 + 2 * M₁) * lam)) + 1.34 * (2 * lam)) * S +
        2 * D * (2 * lam) + 2 * (2 * ((2 + 2 * M₁) * lam) + 2 * lam) := by linarith
    _ = _ := by ring

/-- [INC-P009, Theorem `thm:sc`(iv)] For the Gaussian family with the means in `(-M, M)`, `κ ∈ ℝ`
and `ℓ_min ≥ max {1, 1 - κ}`, the anytime learner `UCB-A` with `β = 3/2` is in the class `𝒮_{C_A}`,
for a constant `C_A` that depends on `(M, κ, ℓ_min)` only, and satisfies the anytime pointwise bound
with the coefficient `-3/2` at every instance and every sub-optimal arm. -/
theorem ucbA_sc_upper_anytime :
    ∀ M : ℝ, 0 < M → ∀ κ ℓmin : ℝ, max 1 (1 - κ) ≤ ℓmin → ∃ C_A : ℝ, 0 < C_A ∧
      ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
        [MeasurableSingletonClass α], ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.gaussianIndex
            fun t _ ↦ Incognita.StochasticBandits.anytimeLevel (3 / 2) κ ℓmin t) →
        Incognita.StochasticBandits.IsUniformlySuperFastConvergent alg
          (Incognita.StochasticBandits.expFamilyClass (ProbabilityTheory.gaussianReal 0 1)
            (Set.Ioo (-M) M)) C_A ∧
        ∀ θ : α → ℝ, (∀ k, θ k ∈ Set.Ioo (-M) M) → ∀ a, θ a < (⨆ k, θ k) →
          Incognita.StochasticBandits.SatisfiesPointwiseBoundAnytime
            (ProbabilityTheory.gaussianReal 0 1) (-3 / 2) alg θ a := by
  intro M hM κ ℓmin hℓ
  have hℓ1 : 1 ≤ ℓmin := (le_max_left _ _).trans hℓ
  have hmono := monotone_anytimeLevel_three_halves ((le_max_right _ _).trans hℓ)
  have hpos : ∀ t, 1 ≤ t → 0 < StochasticBandits.anytimeLevel (3 / 2) κ ℓmin t :=
    fun t _ ↦ (zero_lt_one.trans_le hℓ1).trans_le (le_max_left _ _)
  obtain ⟨E, G, hE0, hG0, hEG⟩ := exists_gamma_le_mul_log (κ := κ) hℓ1
  refine ⟨8 * M ^ 2 + 2 + 2 * E + 2 * G, by positivity, ?_⟩
  intro α _ _ _ _ _ alg halg
  refine ⟨?_, fun θ _ a ha ↦ ?_⟩
  · -- the class: `prop:ucba`(i) and `1 ≤ 4 M² / Δ²`
    rintro ν ⟨θ, hθ, rfl⟩ _ a hgap T hT
    rw [gap_expFamilyBandit_gaussian] at hgap ⊢
    have hcost := ucba_upper _ hpos (fun t t' _ h ↦ hmono h) alg halg θ a (sub_pos.1 hgap) hT
    obtain ⟨h1, h2⟩ := hEG T hT
    have h3 := hcost.trans (add_le_add (add_le_add h1 le_rfl) h2)
    set Δ := (⨆ k, θ k) - θ a with hΔdef
    have hΔM : Δ ≤ 2 * M := by
      have : (⨆ k, θ k) ≤ M := ciSup_le fun k ↦ (hθ k).2.le
      linarith [(hθ a).1]
    rw [StochasticBandits.expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity),
      ← hΔdef] at h3
    have hlam : 1 ≤ 2 * Real.log T := by
      have : Real.log 2 ≤ Real.log T := Real.log_le_log two_pos (by exact_mod_cast hT)
      linarith [Real.log_two_gt_d9]
    have h4 : Δ ^ 2 ≤ 4 * M ^ 2 * (2 * Real.log T) :=
      (show Δ ^ 2 ≤ 4 * M ^ 2 by nlinarith).trans
        (le_mul_of_one_le_right (by positivity) hlam)
    rw [le_div_iff₀ (by positivity)]
    linarith
  · -- the pointwise coefficient: `lem:3-pointwise`
    have hΔ : 0 < (⨆ k, θ k) - θ a := sub_pos.2 ha
    have hK : 0 < (StochasticBandits.expFamilyKinf (gaussianReal 0 1) θ a).toReal := by
      rw [StochasticBandits.expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity)]
      positivity
    obtain ⟨B, hB⟩ := eventually_pointwise_remainder_le (κ := κ) hℓ1 hΔ
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 hB
    refine ⟨max ℓmin (-κ) + 1 / 2 + B, max 3 T₁, le_max_left _ _, fun T hT ↦ ?_⟩
    have hT3 : 3 ≤ T := (le_max_left _ _).trans hT
    have hcost := ucba_pointwise_remainder _ hpos (fun t t' _ h ↦ hmono h) alg halg θ a ha
      (T := T) (by omega)
    have h1 := hcost.trans (add_le_add le_rfl (hT₁ T ((le_max_right _ _).trans hT)))
    have h2 := anytimeLevel_three_halves_le κ ℓmin hT3
    rw [← sub_le_iff_le_add, le_div_iff₀ hK, mul_comm]
    linarith

end Incognita.P009
