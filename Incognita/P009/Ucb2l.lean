/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.TwoLevelCost
public import Incognita.StochasticBandits.SecondOrderIndices
public import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-! # P009, `thm:hk-upper`(ii) and `thm:main`(i)–(ii): the upper bounds for `UCB-2L`

With `L = log T`, `D = log log T - 4 log log log T` (`ucb2lDrop`) and `ℓ_h` (`ucb2lHighLevel`):

* `ucb2lHighLevel_mem`: above an absolute threshold (`eventually_log_conditions`), the equation of
  `ℓ_h` has a solution in `[L / 2, L]` (intermediate value theorem), which is `ℓ_h`;
* `tendsto_ucb2lHighLevel_sub`: `ℓ_h = L - (3/2) log L - log log L - log (4 √π) + o(1)`;
* `ucb2l_cost_le`: `two_level_cost` with the split `η = 1 / L`, where every error term is bounded by
  a function of `L`;
* the frozen statements `hk_upper_ucb2l`, `ucb2l_upper_third` and `ucb2l_upper`.
-/

@[expose] public section

open MeasureTheory Filter Topology Learning Bandits Incognita.StochasticBandits

open Real (exp log exp_pos)

open ProbabilityTheory (gaussianReal gaussianPDFReal)

namespace Incognita.P009

/-- `T φ(√(2ℓ)) / (2ℓ)^{3/2} = T e^{-ℓ} / (4 √π ℓ^{3/2})`, the function of the equation of `ℓ_h`. -/
lemma mul_gaussianPDFReal_div_eq_ucb2lFun (T : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    T * gaussianPDFReal 0 1 √(2 * ℓ) / √(2 * ℓ) ^ 3 = ucb2lFun T ℓ := by
  have h2 : √(2 * ℓ) ^ 3 = 2 * ℓ * (√2 * √ℓ) := by
    rw [pow_succ, Real.sq_sqrt (by positivity), Real.sqrt_mul (by norm_num)]
  have h3 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [ucb2lFun, TauCeti.Probability.gaussianPDFReal_zero_one, Real.sq_sqrt (by positivity),
    Real.rpow_three_div_two_eq_mul_sqrt, h2, Real.sqrt_mul (by norm_num) Real.pi,
    show -(2 * ℓ / 2) = -ℓ by ring]
  have h4 : √ℓ ≠ 0 := (Real.sqrt_pos.2 hℓ).ne'
  have h5 : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp
  linear_combination (-2 * (T : ℝ)) * h3

/-- The conditions on `L = log T` used below hold for `T` large. -/
lemma eventually_log_conditions :
    ∀ᶠ L : ℝ in atTop, 16 ≤ L ∧ 1 ≤ log (log L) ∧ 4 * log (log L) + 2 ≤ log L ∧
      8 * log L ≤ L ∧ 2 * L ^ 3 ≤ exp (L / 2) := by
  have hlog : ∀ᶠ x : ℝ in atTop, 8 * log x ≤ x := by
    filter_upwards [Real.isLittleO_log_id_atTop.def (by norm_num : (0 : ℝ) < 1 / 8),
      eventually_ge_atTop 1] with x h1 h2
    rw [Real.norm_of_nonneg (Real.log_nonneg h2), id, Real.norm_of_nonneg (by linarith)] at h1
    linarith
  have hexp : ∀ᶠ x : ℝ in atTop, 2 * x ^ 3 ≤ exp (x / 2) := by
    filter_upwards [(isLittleO_pow_exp_pos_mul_atTop 3 (by norm_num : (0 : ℝ) < 1 / 2)).def
      (by norm_num : (0 : ℝ) < 1 / 2), eventually_ge_atTop 0] with x h1 h2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (exp_pos _).le,
      show 1 / 2 * x = x / 2 by ring] at h1
    linarith
  have hloglog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop 16, hloglog.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually hlog, Real.tendsto_log_atTop.eventually_ge_atTop 4, hlog,
    hexp] with L h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, by linarith, h5, h6⟩

/-- `1 ≤ 4 √π ≤ 8`. -/
lemma four_mul_sqrt_pi_mem : 1 ≤ 4 * √Real.pi ∧ 4 * √Real.pi ≤ 8 := by
  have h1 : 1 ≤ √Real.pi := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
  have h2 : √Real.pi ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_le_four]⟩
  constructor <;> linarith

/-- [INC-P009, Section 3, the two-level index] For `T` large, the equation of `ℓ_h` has its solution
in `[log T / 2, log T]`, and `ucb2lHighLevel T` is this solution. -/
lemma ucb2lHighLevel_mem {T : ℕ} (h1 : 16 ≤ log T) (h2 : 1 ≤ log (log (log T)))
    (h3 : 4 * log (log (log T)) + 2 ≤ log (log T)) (h4 : 8 * log (log T) ≤ log T)
    (h5 : 2 * log T ^ 3 ≤ exp (log T / 2)) :
    log T / 2 ≤ ucb2lHighLevel T ∧ ucb2lHighLevel T ≤ log T ∧
      ucb2lFun T (ucb2lHighLevel T) = ucb2lDrop T - 1 := by
  have hT : 0 < T := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h1; linarith
  have hTexp : (T : ℝ) = exp (log T) := (Real.exp_log (by exact_mod_cast hT)).symm
  obtain ⟨hc1, hc8⟩ := four_mul_sqrt_pi_mem
  set L := log (T : ℝ) with hL
  have hD : ucb2lDrop T = log L - 4 * log (log L) := rfl
  have hpow : ∀ x : ℝ, 1 ≤ x → 1 ≤ x ^ (3 / 2 : ℝ) ∧ x ^ (3 / 2 : ℝ) ≤ x ^ 2 := fun x hx ↦
    ⟨Real.one_le_rpow hx (by norm_num), by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)⟩
  have hcont : ContinuousOn (ucb2lFun T) (Set.Icc (L / 2) L) := by
    unfold ucb2lFun
    refine ContinuousOn.div (by fun_prop) (continuousOn_const.mul
      (continuousOn_id.rpow_const fun x _ ↦ Or.inr (by norm_num))) fun x hx ↦ ?_
    have : 0 < x := by linarith [hx.1]
    positivity
  have hright : ucb2lFun T L ≤ ucb2lDrop T - 1 := by
    have h : 1 ≤ 4 * √Real.pi * L ^ (3 / 2 : ℝ) :=
      one_le_mul_of_one_le_of_one_le hc1 (hpow L (by linarith)).1
    rw [ucb2lFun, hTexp, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact (div_le_one_of_le₀ h (by linarith)).trans (by rw [hD]; linarith)
  have hleft : ucb2lDrop T - 1 ≤ ucb2lFun T (L / 2) := by
    obtain ⟨hp1, hp2⟩ := hpow (L / 2) (by linarith)
    rw [ucb2lFun, hTexp, ← Real.exp_add, show L + -(L / 2) = L / 2 by ring,
      le_div_iff₀ (by positivity)]
    calc (ucb2lDrop T - 1) * (4 * √Real.pi * (L / 2) ^ (3 / 2 : ℝ))
        ≤ L * (8 * (L / 2) ^ 2) := by
          gcongr
          rw [hD]; linarith
      _ = 2 * L ^ 3 := by ring
      _ ≤ _ := h5
  obtain ⟨ℓ, hℓ, heq⟩ := intermediate_value_Icc' (by linarith) hcont ⟨hright, hleft⟩
  rw [ucb2lHighLevel_eq hT (by rw [hD]; linarith) (by rw [hD]; linarith [hℓ.1]) heq]
  exact ⟨hℓ.1, hℓ.2, heq⟩

/-- [INC-P009, proof of Theorem `thm:hk-upper`(ii), Step 5] The equation of `ℓ_h` in logarithms. -/
lemma ucb2lHighLevel_log_eq {T : ℕ} (hT : 0 < T) (hH : 0 < ucb2lHighLevel T)
    (heq : ucb2lFun T (ucb2lHighLevel T) = ucb2lDrop T - 1) :
    log T - ucb2lHighLevel T - log (4 * √Real.pi) - 3 / 2 * log (ucb2lHighLevel T) =
      log (ucb2lDrop T - 1) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [← heq, ucb2lFun, Real.log_div (by positivity) (by positivity),
    Real.log_mul (x := (T : ℝ)) (by positivity) (by positivity),
    Real.log_mul (y := ucb2lHighLevel T ^ (3 / 2 : ℝ)) (by positivity) (by positivity),
    Real.log_exp, Real.log_rpow hH]
  ring

/-- [INC-P009, Theorem `thm:hk-upper`(ii)] The expansion of the high level of `UCB-2L`:
`ℓ_h = log T - (3/2) log log T - log log log T - log (4 √π) + o(1)`. -/
lemma tendsto_ucb2lHighLevel_sub :
    Tendsto (fun T : ℕ ↦ ucb2lHighLevel T - (log T - 3 / 2 * log (log T) - log (log (log T)) -
      log (4 * √Real.pi))) atTop (𝓝 0) := by
  have hL : Tendsto (fun T : ℕ ↦ log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL2 := Real.tendsto_log_atTop.comp hL
  have hdiv : Tendsto (fun x : ℝ ↦ log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  -- the ratio `ℓ_h / log T`
  have hratio : Tendsto (fun T : ℕ ↦ ucb2lHighLevel T / log T) atTop (𝓝 1) := by
    have hlow : Tendsto (fun T : ℕ ↦ 1 - (log (4 * √Real.pi) * (log (T : ℝ))⁻¹ +
        5 / 2 * (log (log T) / log T))) atTop (𝓝 1) := by
      simpa using ((((hinv.comp hL).const_mul (log (4 * √Real.pi))).add
        ((hdiv.comp hL).const_mul (5 / 2))).const_sub 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hL.eventually eventually_log_conditions, eventually_gt_atTop 0]
        with T ⟨h1, h2, h3, h4, h5⟩ hT
      obtain ⟨hH1, hH2, heq⟩ := ucb2lHighLevel_mem h1 h2 h3 h4 h5
      have h6 := ucb2lHighLevel_log_eq hT (by linarith) heq
      have h7 : log (ucb2lHighLevel T) ≤ log (log T) := Real.log_le_log (by linarith) hH2
      have hD : ucb2lDrop T = log (log T) - 4 * log (log (log T)) := rfl
      have h8 : log (ucb2lDrop T - 1) ≤ log (log T) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h9 : 0 < log (T : ℝ) := by linarith
      rw [le_div_iff₀ h9]
      field_simp
      linarith
    · filter_upwards [hL.eventually eventually_log_conditions] with T ⟨h1, h2, h3, h4, h5⟩
      exact div_le_one_of_le₀ (ucb2lHighLevel_mem h1 h2 h3 h4 h5).2.1 (by linarith)
  -- the ratio `(D - 1) / log log T`
  have hratio' : Tendsto (fun T : ℕ ↦ (ucb2lDrop T - 1) / log (log T)) atTop (𝓝 1) := by
    have h : Tendsto (fun T : ℕ ↦ 1 - (4 * (log (log (log T)) / log (log T)) +
        (log (log (T : ℝ)))⁻¹)) atTop (𝓝 1) := by
      simpa using ((((hdiv.comp hL2).const_mul 4).add (hinv.comp hL2)).const_sub 1)
    refine h.congr' ?_
    filter_upwards [hL2.eventually_gt_atTop 0] with T hT
    have hT' : log (log (T : ℝ)) ≠ 0 := ne_of_gt hT
    rw [ucb2lDrop]
    field_simp
    ring
  have hlim := ((hratio.log one_ne_zero).const_mul (-(3 / 2))).sub (hratio'.log one_ne_zero)
  simp only [Real.log_one, mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hL.eventually eventually_log_conditions, eventually_gt_atTop 0]
    with T ⟨h1, h2, h3, h4, h5⟩ hT
  obtain ⟨hH1, -, heq⟩ := ucb2lHighLevel_mem h1 h2 h3 h4 h5
  have h6 := ucb2lHighLevel_log_eq hT (by linarith) heq
  have hD : ucb2lDrop T = log (log T) - 4 * log (log (log T)) := rfl
  rw [Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
  linarith

/-- [INC-P009, proof of Theorem `thm:hk-upper`(ii), Step 5] The two ranges of the gap: the maximum
of `two_level_cost` is at most `ℓ_h + o(1)`, with `F = D - 1`, `e^{L₃} = log L` and `η = 1 / L`. -/
lemma two_level_max_le {L L₃ D H l : ℝ} (hL : 16 ≤ L) (hD : 2 ≤ D) (hDL : D ≤ exp L₃)
    (hL₃ : 0 ≤ L₃) (hlH : l = H - D) :
    max (H + (D - 1) * (16 * exp (-(3 / 4 * ((1 - 1 / L) * (2 * L₃))))) / (1 - 1 / L) ^ 2)
        (l + l / 4 * exp (-l / 4) + (D - 1) / (1 - 1 / L) ^ 2) ≤
      H + 32 * exp (-L₃ / 4) + 4 * exp L₃ / L := by
  have hη : 1 / L ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hL
  have hη0 : 0 < 1 / L := by positivity
  set η := 1 / L with hηdef
  have hη2 : 1 / 2 ≤ (1 - η) ^ 2 := by nlinarith
  have hη2' : 0 < (1 - η) ^ 2 := by linarith
  refine max_le ?_ ?_
  · have h1 : (D - 1) * (16 * exp (-(3 / 4 * ((1 - η) * (2 * L₃))))) / (1 - η) ^ 2 ≤
        32 * exp (-L₃ / 4) := by
      have h0 : exp (-(3 / 4 * ((1 - η) * (2 * L₃)))) ≤ exp (-(5 / 4 * L₃)) :=
        Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hη hL₃])
      rw [div_le_iff₀ hη2']
      calc _ ≤ exp L₃ * (16 * exp (-(5 / 4 * L₃))) := by
            gcongr
            linarith
        _ = 16 * exp (-L₃ / 4) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ _ := by nlinarith [exp_pos (-L₃ / 4)]
    have h2 : 0 ≤ 4 * exp L₃ / L := by positivity
    linarith
  · have h1 : l / 4 * exp (-l / 4) ≤ 1 := by
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      linarith [Real.add_one_le_exp (l / 4)]
    have h2 : (D - 1) / (1 - η) ^ 2 ≤ D - 1 + 4 * exp L₃ / L := by
      rw [div_le_iff₀ hη2', show 4 * exp L₃ / L = 4 * exp L₃ * η by rw [hηdef]; ring]
      have h3 : 1 ≤ (1 + 4 * η) * (1 - η) ^ 2 := by nlinarith [mul_pos hη0 hη0]
      have h4 : (D - 1) * 1 ≤ (D - 1) * ((1 + 4 * η) * (1 - η) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
      have h5 : (D - 1) * (4 * η * (1 - η) ^ 2) ≤ exp L₃ * (4 * η * (1 - η) ^ 2) := by
        gcongr
        linarith
      nlinarith
    linarith [exp_pos (-L₃ / 4)]

/-- [INC-P009, proof of Theorem `thm:hk-upper`(ii), Steps 2 and 5] The partial term of
`two_level_cost`, with the split `η = 1 / L`, is at most `102 L⁵ e^{-L / 4}`. -/
lemma two_level_partial_le {T : ℕ} {L H l : ℝ} (hLT : L = log T) (hL : 16 ≤ L) (hH : L / 2 ≤ H)
    (hHL : H ≤ L) (hl : L / 4 ≤ l) (hlH : l ≤ H) :
    (H + 1 / 2) / (1 / L) ^ 2 *
        (2 * √(2 * exp 1) * ((2 * H + 1) * log T + 1) *
            (gaussianPDFReal 0 1 √(2 * H) / √(2 * H)) +
          (Nat.log 2 T + 1) * (exp 1 * (√(2 * l + 1) * exp (-l)))) ≤
      102 * (L ^ 5 * exp (-L / 4)) := by
  have hH0 : 0 < H := by linarith
  have he : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h1 : √(2 * exp 1) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have h2 : gaussianPDFReal 0 1 √(2 * H) / √(2 * H) ≤ exp (-L / 4) := by
    refine (div_le_self (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _)
      (Real.one_le_sqrt.2 (by linarith))).trans ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, Real.sq_sqrt (by linarith)]
    refine (mul_le_of_le_one_left (exp_pos _).le (inv_le_one_of_one_le₀
      (Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])))).trans ?_
    exact Real.exp_le_exp.2 (by linarith)
  have h3 : (Nat.log 2 T : ℝ) + 1 ≤ 3 * L := by
    have h4 : (Nat.log 2 T : ℝ) ≤ Real.logb 2 T := Real.natLog_le_logb T 2
    have h5 : Real.logb 2 T ≤ 2 * L := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num)), ← hLT]
      nlinarith [Real.log_two_gt_d9]
    linarith
  have h4 : √(2 * l + 1) ≤ 3 * L := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have h5 : exp (-l) ≤ exp (-L / 4) := Real.exp_le_exp.2 (by linarith)
  have h6 : (2 * H + 1) * log T + 1 ≤ 4 * L ^ 2 := by rw [← hLT]; nlinarith
  have h7 : 0 ≤ (2 * H + 1) * log T + 1 := by rw [← hLT]; positivity
  have h8 : (H + 1 / 2) / (1 / L) ^ 2 ≤ 2 * L ^ 3 := by
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one]
    nlinarith [sq_nonneg L]
  have h9 : 0 ≤ (H + 1 / 2) / (1 / L) ^ 2 := by
    have : 0 ≤ H + 1 / 2 := by linarith
    positivity
  calc _ ≤ 2 * L ^ 3 * (2 * 3 * (4 * L ^ 2) * exp (-L / 4) +
        3 * L * (3 * (3 * L * exp (-L / 4)))) := by
        have := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 √(2 * H)
        gcongr
    _ = _ := by ring

/-- [INC-P009, proof of Theorem `thm:hk-upper`(ii), Steps 4 and 5] The failures at the counts above
`n₁` in `two_level_cost`: they are at most a constant times `L₃² / (log L)³`, `e^{L₃} = log L`. The
hypothesis `hF` is the equation of `ℓ_h`. -/
lemma two_level_low_le {T : ℕ} {L L₃ D H l n₁ : ℝ} (hL : 16 ≤ L) (hL₃ : 1 ≤ L₃) (hD : 1 ≤ D)
    (hDL : D ≤ exp L₃) (hexpD : exp D = L / exp L₃ ^ 4) (hH : L / 2 ≤ H) (hHL : H ≤ L)
    (hl : L / 4 ≤ l) (hlH : l = H - D) (hF : ucb2lFun T H = D - 1)
    (hn₁ : H * l / (8 * L₃ ^ 2) ≤ n₁) :
    4 * exp 1 * √(2 * l + 1) * (T * exp (-l)) / (l * (1 - 1 / L) ^ 2 * n₁) ≤
      50000 * (L₃ ^ 2 * exp (-(3 * L₃))) := by
  have hL0 : 0 < L := by linarith
  have hH0 : 0 < H := by linarith
  have hl0 : 0 < l := by linarith
  have he : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  obtain ⟨hc1, hc8⟩ := four_mul_sqrt_pi_mem
  -- `T e^{-l} = 4 √π ℓ_h^{3/2} (D - 1) e^D`
  have hTl : T * exp (-l) = 4 * √Real.pi * (H * √H) * (D - 1) * (L / exp L₃ ^ 4) := by
    rw [ucb2lFun, Real.rpow_three_div_two_eq_mul_sqrt, div_eq_iff (by positivity)] at hF
    rw [hlH, show -(H - D) = -H + D by ring, Real.exp_add, ← mul_assoc, hF, hexpD]
    ring
  have hsqrt : √(2 * l + 1) * √H ≤ 2 * L := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hη : 1 / 2 ≤ (1 - 1 / L) ^ 2 := by
    have : 1 / L ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hL
    nlinarith
  have hE : 0 < exp L₃ := exp_pos _
  have hnum : 4 * exp 1 * √(2 * l + 1) * (T * exp (-l)) ≤
      192 * (L ^ 2 * H) / exp L₃ ^ 3 := by
    calc _ = 4 * exp 1 * (4 * √Real.pi) * (√(2 * l + 1) * √H) * H * (D - 1) *
          (L / exp L₃ ^ 4) := by rw [hTl]; ring
      _ ≤ 4 * 3 * 8 * (2 * L) * H * exp L₃ * (L / exp L₃ ^ 4) := by
          gcongr
          linarith
      _ = _ := by field_simp; ring
  have hden : H * L ^ 2 / (256 * L₃ ^ 2) ≤ l * (1 - 1 / L) ^ 2 * n₁ := by
    calc _ = L / 4 * (1 / 2) * (H * (L / 4) / (8 * L₃ ^ 2)) := by field_simp; ring
      _ ≤ l * (1 - 1 / L) ^ 2 * (H * l / (8 * L₃ ^ 2)) := by gcongr
      _ ≤ _ := by gcongr
  calc _ ≤ 192 * (L ^ 2 * H) / exp L₃ ^ 3 / (H * L ^ 2 / (256 * L₃ ^ 2)) := by gcongr
    _ = 49152 * (L₃ ^ 2 * exp (-(3 * L₃))) := by
        rw [Real.exp_neg, show 3 * L₃ = (3 : ℕ) * L₃ by norm_num, Real.exp_natCast_mul]
        field_simp
        ring
    _ ≤ _ := by
        gcongr
        norm_num

/-- [INC-P009, proof of Theorem `thm:hk-upper`(ii), Step 5] The cost of `UCB-2L` at a horizon `T`
above an absolute threshold, with `L = log T` and explicit error terms. -/
lemma ucb2l_cost_le {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T : ℕ} (h1 : 16 ≤ log T) (h2 : 1 ≤ log (log (log T)))
    (h3 : 4 * log (log (log T)) + 2 ≤ log (log T)) (h4 : 8 * log (log T) ≤ log T)
    (h5 : 2 * log T ^ 3 ≤ exp (log T / 2)) {alg : Algorithm Unit α ℝ}
    (halg : IsIndexPolicy alg (gaussianIndex fun _ n ↦ ucb2lLevel T n)) (θ : α → ℝ) {a : α}
    (ha : θ a < ⨆ k, θ k) :
    (expFamilyKinf (gaussianReal 0 1) θ a).toReal *
        (∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure alg
          (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
      ucb2lHighLevel T + 1 / 2 + (32 * exp (-log (log (log T)) / 4) + 4 * (log (log T) / log T) +
        102 * (log T ^ 5 * exp (-log T / 4)) +
          50000 * (log (log (log T)) ^ 2 * exp (-(3 * log (log (log T)))))) := by
  obtain ⟨hH1, hH2, heq⟩ := ucb2lHighLevel_mem h1 h2 h3 h4 h5
  have hT : 1 ≤ T := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h1; linarith
  have hD : ucb2lDrop T = log (log T) - 4 * log (log (log T)) := rfl
  have hn : ucb2lDropCount T = ⌊ucb2lHighLevel T * (ucb2lHighLevel T - ucb2lDrop T) /
    (2 * log (log (log T))) ^ 2⌋₊ := rfl
  set H := ucb2lHighLevel T
  set D := ucb2lDrop T
  set n₁ := ucb2lDropCount T
  set L := log (T : ℝ) with hL
  set L₃ := log (log L) with hL₃
  have hE : exp L₃ = log L := Real.exp_log (by linarith)
  have hl : L / 4 ≤ H - D := by linarith
  have hexpD : exp D = L / exp L₃ ^ 4 := by
    rw [hD, Real.exp_sub, Real.exp_log (by linarith), ← Real.exp_natCast_mul]
    norm_num
  -- the count `n₁`
  have hq : 1 ≤ H * (H - D) / (2 * L₃) ^ 2 := by
    rw [one_le_div (by positivity)]
    have h6 : 2 * L₃ ≤ L / 4 := by linarith
    nlinarith
  have hn1 : 1 ≤ n₁ := hn ▸ (Nat.one_le_floor_iff _).2 hq
  have hn2 : (n₁ : ℝ) ≤ H * (H - D) / (2 * L₃) ^ 2 := hn ▸ Nat.floor_le (by linarith)
  have hn3 : H * (H - D) / (8 * L₃ ^ 2) ≤ n₁ := by
    have h6 : H * (H - D) / (2 * L₃) ^ 2 < n₁ + 1 := hn ▸ Nat.lt_floor_add_one _
    have h7 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn1
    have h8 : H * (H - D) / (8 * L₃ ^ 2) = H * (H - D) / (2 * L₃) ^ 2 / 2 := by
      field_simp; ring
    linarith
  have hcost := two_level_cost hT hn1 (H := H) (l := H - D) (η := 1 / L) (y₀ := 2 * L₃)
    (by linarith) (by linarith) (by positivity) (by rw [div_lt_one (by linarith)]; linarith)
    (by rwa [le_div_iff₀ (by positivity), mul_comm] at hn2) halg θ ha
  simp only [mul_gaussianPDFReal_div_eq_ucb2lFun T (by linarith : 0 < H), heq] at hcost
  have hmax := two_level_max_le (L := L) (L₃ := L₃) (D := D) (H := H) h1 (by linarith)
    (by rw [hE]; linarith) (by linarith) rfl
  have hpart := two_level_partial_le hL h1 hH1 hH2 hl (by linarith)
  have hlow := two_level_low_le h1 h2 (by linarith) (by rw [hE]; linarith) hexpD hH1 hH2 hl rfl
    heq hn3
  rw [hE, mul_div_assoc 4] at hmax
  linarith

/-- The error terms of `ucb2l_cost_le` tend to `0`. -/
lemma tendsto_ucb2l_error :
    Tendsto (fun T : ℕ ↦ 32 * exp (-log (log (log T)) / 4) + 4 * (log (log T) / log T) +
        102 * (log T ^ 5 * exp (-log T / 4)) +
          50000 * (log (log (log T)) ^ 2 * exp (-(3 * log (log (log T)))))) atTop (𝓝 0) := by
  have hL : Tendsto (fun T : ℕ ↦ log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL3 := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hL)
  have hpoly : ∀ (n : ℕ) (b : ℝ), 0 < b →
      Tendsto (fun x : ℝ ↦ x ^ n * exp (-b * x)) atTop (𝓝 0) := fun n b hb ↦ by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero n b hb
  have e1 := ((hpoly 0 (1 / 4) (by norm_num)).comp hL3).const_mul 32
  have e2 := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hL).const_mul 4
  have e3 := ((hpoly 5 (1 / 4) (by norm_num)).comp hL).const_mul 102
  have e4 := ((hpoly 2 3 (by norm_num)).comp hL3).const_mul 50000
  have h := ((e1.add e2).add e3).add e4
  simp only [mul_zero, add_zero] at h
  refine h.congr fun T ↦ ?_
  simp only [Function.comp_apply, id, pow_zero, one_mul]
  congr 4 <;> ring_nf

/-- **[INC-P009, Theorem `thm:hk-upper`(ii)]** For the Gaussian family and `𝒜 = ℝ`, there are an
absolute threshold `T₂` and a sequence `ε_T → 0`, independent of `K` and `θ`, such that for every
`K ≥ 2`, every `T ≥ max {T₂, K}`, every `θ ∈ ℝ^K` and every sub-optimal arm `a`, `UCB-2L` satisfies
`𝒦_inf (E_θ N_a(T) - 1) ≤ ℓ_h + 1/2 + ε_T`, and
`ℓ_h + 1/2 + ε_T = log T - (3/2) log log T - log log log T - log (4 √π) + 1/2 + o(1)`. -/
theorem hk_upper_ucb2l :
    ∃ T₂ : ℕ, ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun T : ℕ ↦ Incognita.StochasticBandits.ucb2lHighLevel T -
          (Real.log T - 3 / 2 * Real.log (Real.log T) - Real.log (Real.log (Real.log T)) -
            Real.log (4 * √Real.pi))) Filter.atTop (nhds 0) ∧
      ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
        [MeasurableSingletonClass α], ∀ T : ℕ, max T₂ (Fintype.card α) ≤ T →
        ∀ alg : Learning.Algorithm Unit α ℝ,
          Incognita.StochasticBandits.IsIndexPolicy alg
            (Incognita.StochasticBandits.gaussianIndex
              (fun _ N ↦ Incognita.StochasticBandits.ucb2lLevel T N)) →
        ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k →
          (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
              a).toReal *
              (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                  (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                    θ))) - 1) ≤
            Incognita.StochasticBandits.ucb2lHighLevel T + 1 / 2 + ε T := by
  have hL : Tendsto (fun T : ℕ ↦ log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (hL.eventually eventually_log_conditions)
  refine ⟨T₂, _, tendsto_ucb2l_error, tendsto_ucb2lHighLevel_sub, ?_⟩
  intro α _ _ _ _ _ T hT alg halg θ a ha
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT₂ T ((le_max_left _ _).trans hT)
  exact ucb2l_cost_le h1 h2 h3 h4 h5 halg θ ha

/-- **[INC-P009, Theorem `thm:main`(ii), upper bound]** For the Gaussian family with the parameter
set `ℝ`, there is a sequence `ε_T → 0`, depending on `T` only, such that for every `K ≥ 2` there is
a threshold above which, at every horizon `T`, `UCB-2L` satisfies, for every instance `θ ∈ ℝ^K` and
every sub-optimal arm `a`,
`E_θ[N_a(T)] ≤ (log T - (3/2) log log T - log log log T - log(4 √π) + 1/2 + ε_T) / 𝒦_inf + 1`. -/
theorem ucb2l_upper_third :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
        [MeasurableSingletonClass α], ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
        ∀ alg : Learning.Algorithm Unit α ℝ,
          Incognita.StochasticBandits.IsIndexPolicy alg
            (Incognita.StochasticBandits.gaussianIndex
              (fun _ N ↦ Incognita.StochasticBandits.ucb2lLevel T N)) →
        ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k →
          ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                  θ))) ≤
            (Real.log T - 3 / 2 * Real.log (Real.log T) - Real.log (Real.log (Real.log T)) -
                Real.log (4 * √Real.pi) + 1 / 2 + ε T) /
              (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
                a).toReal + 1 := by
  obtain ⟨T₂, ε, hε, hH, hcost⟩ := hk_upper_ucb2l
  refine ⟨_, by simpa using hε.add hH, fun α _ _ _ _ _ ↦ ⟨max T₂ (Fintype.card α), ?_⟩⟩
  intro T hT alg halg θ a ha
  have h := hcost α T hT alg halg θ a ha
  have hΔ : 0 < (⨆ k, θ k) - θ a := sub_pos.2 ha
  have hK : 0 < (expFamilyKinf (gaussianReal 0 1) θ a).toReal := by
    rw [expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity)]
    positivity
  rw [← sub_le_iff_le_add, le_div_iff₀ hK]
  linarith

/-- **[INC-P009, Theorem `thm:main`(i), upper bound, `𝒜 = ℝ`]** For the Gaussian family with the
parameter set `ℝ`, there is a constant `C₂` such that for every `K ≥ 2` there is a threshold above
which, at every horizon `T`, `UCB-2L` satisfies, for every instance `θ ∈ ℝ^K` and every
sub-optimal arm `a`, `E_θ[N_a(T)] ≤ (log T - (3/2) log log T + C₂) / 𝒦_inf + 1`. The proof gives
`C₂ = 1`: the terms `- log log log T - log (4 √π)` of `ucb2l_upper_third` are negative. -/
theorem ucb2l_upper :
    ∃ C₂ : ℝ, ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.gaussianIndex
            (fun _ N ↦ Incognita.StochasticBandits.ucb2lLevel T N)) →
      ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k →
        ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                θ))) ≤
          (Real.log T - 3 / 2 * Real.log (Real.log T) + C₂) /
            (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
              a).toReal + 1 := by
  obtain ⟨ε, hε, hthird⟩ := ucb2l_upper_third
  have hL : Tendsto (fun T : ℕ ↦ log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((hL.eventually eventually_log_conditions).and
    (hε.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨1, fun α _ _ _ _ _ ↦ ?_⟩
  obtain ⟨T₀, hT₀⟩ := hthird α
  refine ⟨max T₀ T₁, fun T hT alg halg θ a ha ↦ ?_⟩
  refine (hT₀ T ((le_max_left _ _).trans hT) alg halg θ a ha).trans ?_
  obtain ⟨⟨-, h1, -⟩, h2⟩ := hT₁ T ((le_max_right _ _).trans hT)
  have h3 := Real.log_nonneg four_mul_sqrt_pi_mem.1
  gcongr ?_ / _ + 1
  linarith

end Incognita.P009
