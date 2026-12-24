/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Analysis.PSeries
public import Incognita.P009.RaisedBoundary
public import Incognita.P009.RoundLevel

/-! # P009, `prop:ucba`(ii): `UCB-A` with the level (`eq:level`), `β < 1/2`

The proof of the frozen statement [INC-P009, Proposition `prop:ucba`(ii)] from part (i)
(`ucba_upper`). With `ℓ(s) = anytimeLevel β κ ℓ_min s`, `b_s = √(2 ℓ(s))` and `L = log s`:

* `eventually_anytimeLevel_bounds`: for large `s`, `L ≤ b_s² ≤ 4L` and `φ(b_s) ≤ e^κ L^β / s`;
* `eventually_psi_le`, `eventually_pstar_le`: hence `Ψ₂(-b_s) ≤ 5 e^κ / (s L^{3/2 - β})` and
  `p*(b_s, m) ≤ 48 e^κ L³ / s` for `1 ≤ m ≤ s`;
* `summable_psi_anytimeLevel` (Step 6a: Bertrand's series, `β < 1/2`) and
  `summable_pstar_anytimeLevel` (Step 6b);
* `anytime_term_le`: the term of `s` in `Γ(T)` is at most a term that does not depend on `T`. When
  `b_s > b_T / 2` the factor `2 b_T² + 1.34` is at most `8 b_s² + 1.34`, so the threshold `σ_T` of
  Step 6b of the paper is not needed;
* `bddAbove_gamma`: `sup_T Γ(T) < ∞`.
-/

@[expose] public section

open MeasureTheory Finset Filter

open ProbabilityTheory (gaussianReal gaussianPDFReal cdf)

namespace Incognita.P009

/-- For large `s`, with `L = log s` and `b_s = √(2 ℓ(s))`: `1 ≤ L`, `L ≤ b_s² ≤ 4L`,
`φ(b_s) ≤ e^κ L^β / s` and `L⁴ ≤ √s`. -/
lemma eventually_anytimeLevel_bounds {β κ ℓmin : ℝ} (hβ : 0 ≤ β) :
    ∀ᶠ s : ℕ in atTop, 1 ≤ Real.log s ∧
      Real.log s ≤ √(2 * StochasticBandits.anytimeLevel β κ ℓmin s) ^ 2 ∧
      √(2 * StochasticBandits.anytimeLevel β κ ℓmin s) ^ 2 ≤ 4 * Real.log s ∧
      gaussianPDFReal 0 1 √(2 * StochasticBandits.anytimeLevel β κ ℓmin s) ≤
        Real.exp κ * Real.log s ^ β / s ∧
      Real.log s ^ 4 ≤ (s : ℝ) ^ (1 / 2 : ℝ) := by
  have hlog : Tendsto (fun s : ℕ ↦ Real.log s) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : ∀ᶠ s : ℕ in atTop, β * Real.log (Real.log s) ≤ 1 / 4 * Real.log s := by
    have h := (Real.isLittleO_log_id_atTop.const_mul_left β).def (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [hlog.eventually h, hlog.eventually_ge_atTop 0] with s hs hs0
    have h1 := (le_abs_self _).trans hs
    simpa [abs_of_nonneg hs0] using h1
  have hpow : ∀ᶠ s : ℕ in atTop, Real.log s ^ 4 ≤ (s : ℝ) ^ (1 / 2 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop 4 (show (0 : ℝ) < 1 / 2 by norm_num)).def one_pos
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with s hs
    have h1 := (le_abs_self _).trans hs
    rw [one_mul, Real.norm_of_nonneg (by positivity)] at h1
    exact_mod_cast h1
  filter_upwards [hloglog, hpow, hlog.eventually_ge_atTop 1, hlog.eventually_ge_atTop (4 * |κ|),
    hlog.eventually_ge_atTop ℓmin, eventually_ge_atTop 3] with s h1 h2 h3 h4 h5 h6
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hL0 : 0 < Real.log s := by linarith
  have hκ := abs_le.1 (show |κ| ≤ Real.log s / 4 by linarith)
  have hll : 0 ≤ β * Real.log (Real.log s) := mul_nonneg hβ (Real.log_nonneg h3)
  rw [StochasticBandits.anytimeLevel_of_three_le h6]
  set ℓ := max ℓmin (Real.log s - β * Real.log (Real.log s) - κ) with hℓ
  have hℓ1 : Real.log s - β * Real.log (Real.log s) - κ ≤ ℓ := le_max_right _ _
  have hℓ2 : ℓ ≤ 2 * Real.log s := max_le (by linarith) (by linarith)
  have hsq : √(2 * ℓ) ^ 2 = 2 * ℓ := Real.sq_sqrt (by linarith)
  refine ⟨h3, by rw [hsq]; linarith, by rw [hsq]; linarith, ?_, h2⟩
  have hexp : Real.exp (-ℓ) ≤ Real.exp κ * Real.log s ^ β / s := by
    calc Real.exp (-ℓ) ≤ Real.exp (κ + Real.log (Real.log s) * β - Real.log s) :=
          Real.exp_le_exp.2 (by linarith)
      _ = _ := by rw [Real.exp_sub, Real.exp_add, Real.exp_log hs0, Real.rpow_def_of_pos hL0]
  refine le_trans ?_ hexp
  have h2π : 1 ≤ √(2 * Real.pi) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, hsq]
  rw [show -(2 * ℓ) / 2 = -ℓ by ring]
  exact mul_le_of_le_one_left (Real.exp_nonneg _) (inv_le_one_of_one_le₀ h2π)

/-- [INC-P009, proof of Proposition `prop:ucba`, Step 6a] For large `s`,
`Ψ₂(-b_s) ≤ 5 e^κ / (s (log s)^{3/2 - β})`. -/
lemma eventually_psi_le {β κ ℓmin : ℝ} (hβ : 0 ≤ β) :
    ∀ᶠ s : ℕ in atTop,
      ∫ z, max (z - √(2 * StochasticBandits.anytimeLevel β κ ℓmin s)) 0 ^ 2 ∂gaussianReal 0 1 ≤
        5 * Real.exp κ * ((s : ℝ) * Real.log s ^ (3 / 2 - β))⁻¹ := by
  filter_upwards [eventually_anytimeLevel_bounds (κ := κ) (ℓmin := ℓmin) hβ,
    eventually_ge_atTop 1] with s ⟨h1, h2, _, h4, _⟩ hs
  set b := √(2 * StochasticBandits.anytimeLevel β κ ℓmin s) with hb
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hL0 : 0 < Real.log s := by linarith
  have hb1 : 1 ≤ b := (one_le_sq_iff₀ (Real.sqrt_nonneg _)).1 (h1.trans h2)
  have hb0 : 0 < b := by linarith
  have hφ0 := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 b
  have hb3 : Real.log s ^ (3 / 2 : ℝ) ≤ b ^ 3 := by
    calc Real.log s ^ (3 / 2 : ℝ) ≤ (b ^ 2) ^ (3 / 2 : ℝ) := by gcongr
      _ = b ^ 3 := by
          rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hb0.le, ← Real.rpow_natCast b 3]
          norm_num
  calc _ ≤ gaussianPDFReal 0 1 b * (2 / b ^ 3 + 3 / b ^ 5) := psi2_neg_le hb0
    _ ≤ gaussianPDFReal 0 1 b * (2 / b ^ 3 + 3 / b ^ 3) := by
        gcongr
        norm_num
    _ = 5 * gaussianPDFReal 0 1 b / b ^ 3 := by ring
    _ ≤ 5 * (Real.exp κ * Real.log s ^ β / s) / Real.log s ^ (3 / 2 : ℝ) := by gcongr
    _ = _ := by
        rw [Real.rpow_sub hL0]
        field_simp

/-- [INC-P009, proof of Proposition `prop:ucba`, Steps 6b and 6c] For `β ≤ 1`, large `s` and
`1 ≤ m ≤ s`, `p*(b_s, m) ≤ 48 e^κ (log s)³ / s`. -/
lemma eventually_pstar_le {β κ ℓmin : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∀ᶠ s : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ s →
      ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        cdf (gaussianReal 0 1)
          (-(√(2 * StochasticBandits.anytimeLevel β κ ℓmin s) / √(1 + (η : ℝ)))) ≤
      48 * Real.exp κ * Real.log s ^ 3 / s := by
  filter_upwards [eventually_anytimeLevel_bounds (κ := κ) (ℓmin := ℓmin) hβ,
    eventually_ge_atTop 1] with s ⟨h1, h2, h3, h4, _⟩ hs m hm hms
  set b := √(2 * StochasticBandits.anytimeLevel β κ ℓmin s) with hb
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hL0 : 0 < Real.log s := by linarith
  have hb1 : 1 ≤ b := (one_le_sq_iff₀ (Real.sqrt_nonneg _)).1 (h1.trans h2)
  have hφ0 := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 b
  have hlogm : Real.log m ≤ Real.log s := Real.log_le_log hm0 (by exact_mod_cast hms)
  have hlogm0 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have he : Real.exp (1 / 2) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  have hφ : gaussianPDFReal 0 1 b / b ≤ Real.exp κ * Real.log s / s := by
    calc gaussianPDFReal 0 1 b / b ≤ gaussianPDFReal 0 1 b := div_le_self hφ0 hb1
      _ ≤ Real.exp κ * Real.log s ^ β / s := h4
      _ ≤ Real.exp κ * Real.log s ^ (1 : ℝ) / s := by gcongr
      _ = _ := by rw [Real.rpow_one]
  have hpoly : (b ^ 2 + 1) * Real.log m + 1 ≤ 6 * Real.log s ^ 2 := by
    calc (b ^ 2 + 1) * Real.log m + 1 ≤ (4 * Real.log s + 1) * Real.log s + 1 := by gcongr
      _ ≤ 6 * Real.log s ^ 2 := by nlinarith
  calc _ ≤ 4 * Real.exp (1 / 2) * ((b ^ 2 + 1) * Real.log m + 1) * (gaussianPDFReal 0 1 b / b) :=
        (pstar_bound hb1 hm).trans (min_le_right _ _)
    _ ≤ 4 * 2 * (6 * Real.log s ^ 2) * (Real.exp κ * Real.log s / s) := by gcongr
    _ = _ := by ring

/-- [INC-P009, proof of Proposition `prop:ucba`, Step 6a] `∑_s Ψ₂(-b_s) < ∞` when `β < 1/2`. -/
lemma summable_psi_anytimeLevel {β κ ℓmin : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1 / 2) :
    Summable fun s : ℕ ↦
      ∫ z, max (z - √(2 * StochasticBandits.anytimeLevel β κ ℓmin s)) 0 ^ 2 ∂gaussianReal 0 1 := by
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_inv_mul_log_rpow (p := 3 / 2 - β) (by linarith)).mul_left (5 * Real.exp κ)) ?_
  filter_upwards [eventually_psi_le (κ := κ) (ℓmin := ℓmin) hβ] with s hs
  rwa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- [INC-P009, proof of Proposition `prop:ucba`, Step 6b] `∑_s (8 b_s² + 1.34) p*(b_s, s) / s < ∞`
when `β ≤ 1`. -/
lemma summable_pstar_anytimeLevel {β κ ℓmin : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    Summable fun s : ℕ ↦ (8 * √(2 * StochasticBandits.anytimeLevel β κ ℓmin s) ^ 2 + 1.34) *
      (⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log s / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        cdf (gaussianReal 0 1)
          (-(√(2 * StochasticBandits.anytimeLevel β κ ℓmin s) / √(1 + (η : ℝ))))) / s := by
  refine Summable.of_norm_bounded_eventually_nat
    ((Real.summable_nat_rpow_inv.2 (show (1 : ℝ) < 3 / 2 by norm_num)).mul_left
      (1632 * Real.exp κ)) ?_
  filter_upwards [eventually_anytimeLevel_bounds (κ := κ) (ℓmin := ℓmin) hβ,
    eventually_pstar_le (κ := κ) (ℓmin := ℓmin) hβ hβ1, eventually_ge_atTop 1]
    with s ⟨h1, _, h3, _, h5⟩ hp hs
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hp0 := pstar_nonneg √(2 * StochasticBandits.anytimeLevel β κ ℓmin s) s
  have hp1 := hp s hs le_rfl
  rw [Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (34 * Real.log s) * (48 * Real.exp κ * Real.log s ^ 3 / s) / s := by
        gcongr
        linarith
    _ = 1632 * Real.exp κ * (Real.log s ^ 4 / (s : ℝ) ^ 2) := by ring
    _ ≤ 1632 * Real.exp κ * ((s : ℝ) ^ (1 / 2 : ℝ) / (s : ℝ) ^ 2) := by gcongr
    _ = _ := by
        rw [← Real.rpow_natCast (s : ℝ) 2, ← Real.rpow_sub hs0, ← Real.rpow_neg hs0.le]
        norm_num

/-- [INC-P009, proof of Proposition `prop:ucba`, Step 6] The term of `s` in `Γ(T)`, for boundaries
`0 < b₁ ≤ b ≤ B` (`b = b_s`, `B = b_T`), `Ψ = Ψ₂(-b)` and `p = p*(b, s)`, is at most
`(2 h(b₁) + 8) Ψ + (8 b² + 1.34) p / s`: the first entry of the minimum if `b ≤ B / 2`, the second
one if `B < 2b`. -/
lemma anytime_term_le {b₁ b B Ψ p : ℝ} (hb₁ : 0 < b₁) (h₁b : b₁ ≤ b) (hbB : b ≤ B) (hΨ : 0 ≤ Ψ)
    (hp : 0 ≤ p) (s : ℕ) :
    (if b < B then min ((1 + √(2 / Real.pi) / B + 1 / (2 * B ^ 2)) * Ψ / (2 * (1 - b / B) ^ 2))
        (8 * Ψ + (2 * B ^ 2 + 1.34) * p / s)
      else 8 * Ψ + (2 * B ^ 2 + 1.34) * p / s) ≤
      (2 * (1 + √(2 / Real.pi) / b₁ + 1 / (2 * b₁ ^ 2)) + 8) * Ψ +
        (8 * b ^ 2 + 1.34) * p / s := by
  have hb : 0 < b := hb₁.trans_le h₁b
  have hB : 0 < B := hb.trans_le hbB
  have hh : 1 + √(2 / Real.pi) / B + 1 / (2 * B ^ 2) ≤
      1 + √(2 / Real.pi) / b₁ + 1 / (2 * b₁ ^ 2) := by
    have := h₁b.trans hbB
    gcongr
  have hh0 : 0 ≤ 1 + √(2 / Real.pi) / B + 1 / (2 * B ^ 2) := by positivity
  have hp' : 0 ≤ (8 * b ^ 2 + 1.34) * p / s := by positivity
  rcases le_or_gt b (B / 2) with hcase | hcase
  · rw [ite_eq_left (by linarith)]
    refine (min_le_left _ _).trans ?_
    have hr : 1 / 2 ≤ 1 - b / B := by
      have : b / B ≤ 1 / 2 := by rw [div_le_iff₀ hB]; linarith
      linarith
    have hr2 : 1 / 2 ≤ 2 * (1 - b / B) ^ 2 := by nlinarith
    calc _ ≤ (1 + √(2 / Real.pi) / B + 1 / (2 * B ^ 2)) * Ψ / (1 / 2) := by gcongr
      _ = 2 * (1 + √(2 / Real.pi) / B + 1 / (2 * B ^ 2)) * Ψ := by ring
      _ ≤ 2 * (1 + √(2 / Real.pi) / b₁ + 1 / (2 * b₁ ^ 2)) * Ψ := by gcongr
      _ ≤ _ := by linarith
  · have hsec : 8 * Ψ + (2 * B ^ 2 + 1.34) * p / s ≤
        (2 * (1 + √(2 / Real.pi) / b₁ + 1 / (2 * b₁ ^ 2)) + 8) * Ψ +
          (8 * b ^ 2 + 1.34) * p / s := by
      have hB2 : 2 * B ^ 2 ≤ 8 * b ^ 2 := by nlinarith
      have h0 : 0 ≤ 2 * (1 + √(2 / Real.pi) / b₁ + 1 / (2 * b₁ ^ 2)) := by linarith
      refine add_le_add ?_ (by gcongr)
      gcongr
      linarith
    split_ifs
    · exact (min_le_right _ _).trans hsec
    · exact hsec

/-- [INC-P009, proof of Proposition `prop:ucba`, Steps 6a and 6c] The final failure for `β ≤ 1`: for
large `T`, `2 T Ψ₂(-b_T) ≤ 10 e^κ` and `2 (b_T² + 1) p*(b_T, T - 1) ≤ 480 e^κ`. -/
lemma eventually_final_failure_le {β κ ℓmin : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∀ᶠ T : ℕ in atTop,
      2 * T * (∫ z, max (z - √(2 * StochasticBandits.anytimeLevel β κ ℓmin T)) 0 ^ 2
        ∂gaussianReal 0 1) ≤ 10 * Real.exp κ ∧
      2 * (√(2 * StochasticBandits.anytimeLevel β κ ℓmin T) ^ 2 + 1) *
        (⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log (T - 1 : ℕ) / Real.log (1 + (η : ℝ))⌋₊ + 1) *
          cdf (gaussianReal 0 1)
            (-(√(2 * StochasticBandits.anytimeLevel β κ ℓmin T) / √(1 + (η : ℝ))))) ≤
        480 * Real.exp κ := by
  filter_upwards [eventually_anytimeLevel_bounds (κ := κ) (ℓmin := ℓmin) hβ,
    eventually_psi_le (κ := κ) (ℓmin := ℓmin) hβ,
    eventually_pstar_le (κ := κ) (ℓmin := ℓmin) hβ hβ1,
    eventually_ge_atTop 2] with T ⟨h1, _, h3, _, h5⟩ hΨ hp hT
  set b := √(2 * StochasticBandits.anytimeLevel β κ ℓmin T)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hT0 : (0 : ℝ) < T := by linarith
  constructor
  · have hpow : 1 ≤ Real.log T ^ (3 / 2 - β) := Real.one_le_rpow h1 (by linarith)
    calc _ ≤ 2 * T * (5 * Real.exp κ * ((T : ℝ) * Real.log T ^ (3 / 2 - β))⁻¹) := by gcongr
      _ = 10 * Real.exp κ * (Real.log T ^ (3 / 2 - β))⁻¹ := by field_simp; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hpow)
  · have hsqrt : (T : ℝ) ^ (1 / 2 : ℝ) ≤ T := Real.rpow_le_self_of_one_le hT1 (by norm_num)
    have hb2 : b ^ 2 + 1 ≤ 5 * Real.log T := by linarith
    have hL0 : 0 < Real.log T := by linarith
    calc _ ≤ 2 * (5 * Real.log T) * (48 * Real.exp κ * Real.log T ^ 3 / T) := by
          gcongr
          · exact pstar_nonneg _ _
          · exact hp (T - 1) (by omega) (by omega)
      _ = 480 * Real.exp κ * (Real.log T ^ 4 / T) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hT0).2 (h5.trans hsqrt))

/-- [INC-P009, proof of Proposition `prop:ucba`, Step 6] `sup_T Γ(T) < ∞` for the level (`eq:level`)
with `0 ≤ β < 1/2`, `Γ` of (`eq:3-Gamma`). -/
lemma bddAbove_gamma {β κ ℓmin : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1 / 2) (hℓmin : 0 < ℓmin) :
    let b : ℕ → ℝ := fun t ↦ √(2 * StochasticBandits.anytimeLevel β κ ℓmin t)
    let h : ℝ → ℝ := fun x ↦ 1 + √(2 / Real.pi) / x + 1 / (2 * x ^ 2)
    let Ψ₂neg : ℝ → ℝ := fun x ↦ ∫ z, max (z - x) 0 ^ 2 ∂gaussianReal 0 1
    let pstar : ℝ → ℕ → ℝ := fun x m ↦
      ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        cdf (gaussianReal 0 1) (-(x / √(1 + (η : ℝ))))
    BddAbove (Set.range fun T : ℕ ↦
      ∑ s ∈ Ico 1 T,
          (if b s < b T then
            min (h (b T) * Ψ₂neg (b s) / (2 * (1 - b s / b T) ^ 2))
              (8 * Ψ₂neg (b s) + (2 * b T ^ 2 + 1.34) * pstar (b s) s / s)
          else 8 * Ψ₂neg (b s) + (2 * b T ^ 2 + 1.34) * pstar (b s) s / s) +
        2 * T * Ψ₂neg (b T) + 2 * (b T ^ 2 + 1) * pstar (b T) (T - 1)) := by
  intro b h Ψ₂neg pstar
  have hΨ0 : ∀ x, 0 ≤ Ψ₂neg x := fun x ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hp0 : ∀ x m, 0 ≤ pstar x m := fun x m ↦ pstar_nonneg x m
  have hbpos : ∀ t, 0 < b t := fun t ↦
    Real.sqrt_pos.2 (mul_pos two_pos (hℓmin.trans_le (le_max_left _ _)))
  have hbmono : Monotone b := fun t t' htt' ↦ Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (monotone_anytimeLevel (by linarith) htt') zero_le_two)
  set f : ℕ → ℝ := fun s ↦ (2 * h (b 1) + 8) * Ψ₂neg (b s) +
    (8 * b s ^ 2 + 1.34) * pstar (b s) s / s with hf
  have hfsum : Summable f :=
    ((summable_psi_anytimeLevel (κ := κ) (ℓmin := ℓmin) hβ hβ').mul_left _).add
      (summable_pstar_anytimeLevel (κ := κ) (ℓmin := ℓmin) hβ (by linarith))
  have hh1 : 0 ≤ h (b 1) := by have := hbpos 1; positivity
  have hf0 : ∀ s, 0 ≤ f s := fun s ↦ by
    have := hΨ0 (b s); have := hp0 (b s) s; positivity
  refine IsBoundedUnder.bddAbove_range ⟨∑' s, f s + 10 * Real.exp κ + 480 * Real.exp κ, ?_⟩
  rw [eventually_map]
  filter_upwards [eventually_final_failure_le (κ := κ) (ℓmin := ℓmin) hβ (by linarith)]
    with T ⟨hΨ, hp⟩
  refine add_le_add (add_le_add ?_ hΨ) hp
  refine (sum_le_sum fun s hs ↦ ?_).trans (hfsum.sum_le_tsum (Ico 1 T) fun s _ ↦ hf0 s)
  obtain ⟨hs1, hsT⟩ := mem_Ico.1 hs
  exact anytime_term_le (hbpos 1) (hbmono hs1) (hbmono hsT.le) (hΨ0 _) (hp0 _ _) s

/-- [INC-P009, proof of Proposition `prop:ucba`, Step 7] For `t ≥ 3` and `0 ≤ β ≤ 1`,
`ℓ(t) ≤ log t - β log log t + max {ℓ_min, -κ}`. -/
lemma anytimeLevel_le {β κ ℓmin : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) {t : ℕ} (ht : 3 ≤ t) :
    StochasticBandits.anytimeLevel β κ ℓmin t ≤
      Real.log t - β * Real.log (Real.log t) + max ℓmin (-κ) := by
  have ht3 : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have h1 : 1 ≤ Real.log t :=
    (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_three.le.trans ht3)
  have h2 := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h1)
  have h3 : 0 ≤ Real.log t - β * Real.log (Real.log t) := by nlinarith
  rw [StochasticBandits.anytimeLevel_of_three_le ht]
  exact max_le (by linarith [le_max_left ℓmin (-κ)]) (by linarith [le_max_right ℓmin (-κ)])

/-- [INC-P009, Proposition `prop:ucba`(ii)] `UCB-A` with the level (`eq:level`), `β ∈ [0, 1/2)`,
`κ ∈ ℝ`, `ℓ_min > 0`: the level is non-decreasing, `Γ̄ = sup_{T ≥ 3} Γ(T) < ∞`, and for every
Gaussian instance, every sub-optimal arm `a` and every `t ≥ 3`,
`𝒦_inf (E N_a(t) - 1) ≤ log t - β log log t + max {ℓ_min, -κ} + 1/2 + Γ̄`; hence `UCB-A` is in
`𝒰_{-β}^any`. -/
theorem ucba_upper_anytime {β κ ℓmin : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1 / 2)
    (hℓmin : 0 < ℓmin) :
    let ℓ : ℕ → ℝ := Incognita.StochasticBandits.anytimeLevel β κ ℓmin
    let b : ℕ → ℝ := fun t ↦ √(2 * ℓ t)
    let h : ℝ → ℝ := fun x ↦ 1 + √(2 / Real.pi) / x + 1 / (2 * x ^ 2)
    let Ψ₂neg : ℝ → ℝ := fun x ↦ ∫ z, max (z - x) 0 ^ 2 ∂ProbabilityTheory.gaussianReal 0 1
    let pstar : ℝ → ℕ → ℝ := fun x m ↦
      ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(x / √(1 + (η : ℝ))))
    let Γ : ℕ → ℝ := fun T ↦
      ∑ s ∈ Finset.Ico 1 T,
          (if b s < b T then
            min (h (b T) * Ψ₂neg (b s) / (2 * (1 - b s / b T) ^ 2))
              (8 * Ψ₂neg (b s) + (2 * b T ^ 2 + 1.34) * pstar (b s) s / s)
          else 8 * Ψ₂neg (b s) + (2 * b T ^ 2 + 1.34) * pstar (b s) s / s) +
        2 * T * Ψ₂neg (b T) + 2 * (b T ^ 2 + 1) * pstar (b T) (T - 1)
    Monotone ℓ ∧ BddAbove (Γ '' Set.Ici 3) ∧
      ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
        [MeasurableSingletonClass α], ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.gaussianIndex fun t _ ↦ ℓ t) →
        (∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k → ∀ t : ℕ, 3 ≤ t →
          (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
              a).toReal *
              (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                  (Incognita.StochasticBandits.expFamilyBandit
                    (ProbabilityTheory.gaussianReal 0 1) θ))) - 1) ≤
            Real.log t - β * Real.log (Real.log t) + max ℓmin (-κ) + 1 / 2 +
              sSup (Γ '' Set.Ici 3)) ∧
        alg ∈ Incognita.StochasticBandits.uniformClassAnytime (ProbabilityTheory.gaussianReal 0 1)
          Set.univ (-β) := by
  intro ℓ b h Ψ₂neg pstar Γ
  have hmono : Monotone ℓ := monotone_anytimeLevel (by linarith)
  have hbdd : BddAbove (Γ '' Set.Ici 3) :=
    (bddAbove_gamma (κ := κ) hβ hβ' hℓmin).mono (Set.image_subset_range _ _)
  refine ⟨hmono, hbdd, ?_⟩
  intro α _ _ _ _ _ alg halg
  have hmain : ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k → ∀ t : ℕ, 3 ≤ t →
      (StochasticBandits.expFamilyKinf (gaussianReal 0 1) θ a).toReal *
          (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (StochasticBandits.expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
        Real.log t - β * Real.log (Real.log t) + max ℓmin (-κ) + 1 / 2 +
          sSup (Γ '' Set.Ici 3) := by
    intro θ a ha t ht
    have h1 := ucba_upper ℓ (fun t _ ↦ hℓmin.trans_le (le_max_left _ _))
      (fun t t' _ htt' ↦ hmono htt') alg halg θ a ha (T := t) (by omega)
    have h2 : Γ t ≤ sSup (Γ '' Set.Ici 3) := le_csSup hbdd ⟨t, ht, rfl⟩
    have h3 := anytimeLevel_le (κ := κ) (ℓmin := ℓmin) hβ (by linarith) ht
    refine h1.trans ?_
    change ℓ t + 1 / 2 + Γ t ≤ _
    linarith
  refine ⟨hmain, max ℓmin (-κ) + 1 / 2 + sSup (Γ '' Set.Ici 3), 3, le_rfl, ?_⟩
  intro t ht θ _ _ a ha
  have h1 := hmain θ a ha t ht
  have hK : 0 < (StochasticBandits.expFamilyKinf (gaussianReal 0 1) θ a).toReal := by
    have : 0 < (⨆ k, θ k) - θ a := sub_pos.2 ha
    rw [StochasticBandits.expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity)]
    positivity
  rw [← sub_le_iff_le_add, le_div_iff₀ hK, mul_comm]
  linarith

end Incognita.P009
