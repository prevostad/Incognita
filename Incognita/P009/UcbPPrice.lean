/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.UcbC
public import Incognita.P009.UcbPFailure
public import Incognita.P009.UcbPNormal

/-! # P009, `thm:price`(iii): the class of `UCB-P`

`UCB-P` is the Gaussian index policy at the level `Λ_n = min {L, ℓ_C + c₀ L / n}` of the count `n`,
with `L = log T` and `ℓ_C = L - (3/2 + p) log L - κ` (`constantLevel (3/2 + p) κ T`).

* `eventually_ucbp_conditions`: the conditions of `lem:2b-pn` and `lem:2b-pf` hold for large `T`;
* `ucbp_cost_le`: at a fixed horizon, the normal, partial and failure terms of
  `frozen_gaussian_decomposition` with the split `1/2`;
* `ucbP_price_upper`: the frozen statement of [INC-P009, Theorem `thm:price`(iii)]. The paper treats
  the horizons `T < K` apart, by the forced pulls; the decomposition used here needs no condition
  `T ≥ K`.
-/

@[expose] public section

open MeasureTheory Finset Filter Learning Bandits Incognita.StochasticBandits

open ProbabilityTheory (gaussianReal cdf cdf_nonneg monotone_cdf HasLaw iIndepFun)

namespace Incognita.P009

/-- [INC-P009, proof of Theorem `thm:price`(iii), Step 2] For large `T`, with `L = log T` and
`ℓ = L - β log L - κ`: `78 ≤ ℓ`, `1 + √(2L) ≤ 1.1 √(2ℓ)`, `2.5 (L - ℓ) ≤ 0.0604 √(2ℓ)` and
`2 (L - ℓ) ≤ c₀ L`. -/
lemma eventually_ucbp_conditions (β κ : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ T : ℕ in atTop, 78 ≤ constantLevel β κ T ∧
      1 + √(2 * Real.log T) ≤ 1.1 * √(2 * constantLevel β κ T) ∧
      2.5 * (Real.log T - constantLevel β κ T) ≤ 0.0604 * √(2 * constantLevel β κ T) ∧
      2 * (Real.log T - constantLevel β κ T) ≤ c₀ * Real.log T := by
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun T : ℕ ↦ √(Real.log T)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  -- `β log L ≤ 0.005 √L`
  have hloglog : ∀ᶠ T : ℕ in atTop, β * Real.log (Real.log T) ≤ 0.005 * √(Real.log T) := by
    have h := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left β).def
      (show (0 : ℝ) < 0.005 by norm_num)
    filter_upwards [hlog.eventually h] with T hT
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hT
    exact (le_abs_self _).trans hT
  filter_upwards [hloglog, hsqrt.eventually_ge_atTop 100, hsqrt.eventually_ge_atTop (200 * κ),
    hsqrt.eventually_ge_atTop (1 / c₀)] with T h1 h2 h3 h4
  have hdef : constantLevel β κ T = Real.log T - β * Real.log (Real.log T) - κ := rfl
  set ℓ := constantLevel β κ T
  set L := Real.log T
  have hL0 : 0 < L := Real.sqrt_pos.1 (by linarith)
  have hs2 : √L ^ 2 = L := Real.sq_sqrt hL0.le
  have hD : L - ℓ ≤ 0.01 * √L := by linarith
  have hsL : 100 * √L ≤ L := by nlinarith
  have hℓ : 0.9999 * L ≤ ℓ := by linarith
  have hbL : √L ≤ √(2 * ℓ) := Real.sqrt_le_sqrt (by linarith)
  have hbB : 0.99 * √(2 * L) ≤ √(2 * ℓ) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hL2 : √L ≤ √(2 * L) := Real.sqrt_le_sqrt (by linarith)
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have h5 : 1 ≤ c₀ * √L := by rwa [div_le_iff₀' hc₀] at h4
  have h6 : √L ≤ c₀ * L := by nlinarith [Real.sqrt_nonneg L]
  linarith

/-- [INC-P009, proof of Theorem `thm:price`(iii)] **The cost of `UCB-P` at a fixed horizon**: under
the conditions of `eventually_ucbp_conditions`, with `L = log T`, `ℓ = ℓ_C` and `b = √(2ℓ)`,
`𝒦_inf (E N_a(T) - 1)` is at most the normal term `ℓ + 1`, plus the partial term
`2 (2L + 1) p*(b, T)`, plus the failure term `4 / (√(2π) b³) + B_F Δ^{-p}`. -/
lemma ucbp_cost_le {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p κ c₀ : ℝ} (hp : 0 ≤ p) (hκ : 2 ≤ κ) (hc₀ : 0 < c₀)
    (hc₀' : c₀ ≤ 1 / 500) {T : ℕ} (hT : 3 ≤ T) (h1 : 78 ≤ constantLevel (3 / 2 + p) κ T)
    (h2 : Real.log T ≤ 2 * constantLevel (3 / 2 + p) κ T)
    (h3 : 1 + √(2 * Real.log T) ≤ 1.1 * √(2 * constantLevel (3 / 2 + p) κ T))
    (h4 : 2.5 * (Real.log T - constantLevel (3 / 2 + p) κ T) ≤
      0.0604 * √(2 * constantLevel (3 / 2 + p) κ T))
    (h5 : 2 * (Real.log T - constantLevel (3 / 2 + p) κ T) ≤ c₀ * Real.log T)
    {alg : Algorithm Unit α ℝ}
    (halg : IsIndexPolicy alg (gaussianIndex fun _ n ↦ ucbpLevel p κ c₀ T n)) (θ : α → ℝ) {a : α}
    (ha : θ a < ⨆ k, θ k) :
    let Δ := (⨆ k, θ k) - θ a
    let b := √(2 * constantLevel (3 / 2 + p) κ T)
    (expFamilyKinf (gaussianReal 0 1) θ a).toReal *
        (∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure alg
          (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
      constantLevel (3 / 2 + p) κ T + 1 +
        2 * (2 * Real.log T + 1) * (⨅ η : Set.Ioi (0 : ℝ),
          2 * (⌊Real.log T / Real.log (1 + (η : ℝ))⌋₊ + 1) *
            cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))) +
        (4 / (√(2 * Real.pi) * b ^ 3) +
          Real.exp κ * (p / (2 * Real.exp 1 * c₀)) ^ (p / 2) * 2 ^ (p / 2) * Real.Gamma (p + 2) *
            2 ^ (p + 2) / √(2 * Real.pi) * Δ ^ (-p)) := by
  intro Δ b
  have hΔ : 0 < Δ := sub_pos.2 ha
  have hℓL := ucbp_const_le_log hp (by linarith : 0 ≤ κ) hT
  have hL1 : 1 ≤ Real.log (T : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hT)
  have hdef : constantLevel (3 / 2 + p) κ T =
    Real.log T - (3 / 2 + p) * Real.log (Real.log T) - κ := rfl
  rw [← hdef] at hℓL
  have hD : 0 < Real.log T - constantLevel (3 / 2 + p) κ T := by
    have := mul_nonneg (by positivity : 0 ≤ 3 / 2 + p) (Real.log_nonneg hL1)
    linarith
  set ℓ := constantLevel (3 / 2 + p) κ T
  set L := Real.log (T : ℝ)
  -- the boundary lies between `b` and `√(2L)`
  set β : ℕ → ℝ := fun n ↦ √(2 * ucbpLevel p κ c₀ T n) with hβ
  have hbβ : ∀ n, b ≤ β n := fun n ↦ by
    have : 0 ≤ c₀ * L / n := by positivity
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (le_min hℓL (by linarith)) zero_le_two)
  have hβL : ∀ n, β n ≤ √(2 * L) := fun n ↦
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)
  -- a random walk with `𝒩(0, 1)` steps: the coordinates of the product measure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ x i
  have hξm : ∀ i, Measurable (ξ i) := fun i ↦ measurable_pi_apply i
  have hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P := fun i ↦
    ⟨(hξm i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hξind : iIndepFun ξ P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hdec := frozen_gaussian_decomposition hξm hξ hξind (ucbpLevel p κ c₀ T) T halg θ ha (1 / 2)
  simp only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div_mul_eq_div] at hdec
  -- the normal term
  have hN : Δ ^ 2 / 2 * ∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1) (-(√(s : ℝ) * Δ - β s)) ≤ ℓ + 1 := by
    obtain ⟨hs, hle⟩ := capped_normal_cost (β := β) hc₀ hc₀' h1 h2 hℓL h3 h4 (fun _ ↦ rfl) hΔ
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hle
    rw [sum_Ico_eq_sum_range]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
      (hs.sum_le_tsum (range (T - 1)) fun _ _ ↦ cdf_nonneg _ _)
    rw [add_comm 1 i, mul_comm Δ]
  -- the partial term
  have hN' : ∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1) (-(√(s : ℝ) * (Δ / 2) - β s)) ≤
      (2 * L + 1) / (Δ / 2) ^ 2 := by
    have h := sum_cdf_normal_le √(2 * L) (half_pos hΔ) T
    rw [Real.sq_sqrt (by linarith)] at h
    exact (sum_le_sum fun s _ ↦ monotone_cdf _ (by linarith [hβL s])).trans h
  have hp0 : P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ ∑ i ∈ range n, ξ i ω ≤
      -0 * n - β n * √(n : ℝ)} ≤ ⨅ η : Set.Ioi (0 : ℝ),
        2 * (⌊Real.log T / Real.log (1 + (η : ℝ))⌋₊ + 1) *
          cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ)))) := by
    refine (measureReal_mono ?_ (measure_ne_top P _)).trans
      (measureReal_exists_le_neg_mul_sqrt_le_iInf hξm hξind hξ (Real.sqrt_nonneg _) T)
    rintro ω ⟨n, hn, hnT, hle⟩
    refine ⟨n, hn, hnT, hle.trans ?_⟩
    have := mul_le_mul_of_nonneg_right (hbβ n) (Real.sqrt_nonneg (n : ℝ))
    linarith
  -- the failure term
  have hF := (mul_le_mul_of_nonneg_left (measureReal_exists_crossing_le_sum hξ hξind β (Δ / 2) T)
    (by positivity : 0 ≤ Δ ^ 2 / 2 * T)).trans (ucbp_failure_cost (κ := κ) hp hc₀ hT
      (by rw [← hdef]; linarith) (by rw [← hdef, le_div_iff₀ hD]; exact h5) Δ hΔ)
  rw [← hdef] at hF
  set ps := ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log T / Real.log (1 + (η : ℝ))⌋₊ + 1) *
    cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))
  have hpart := mul_le_mul hN' hp0 measureReal_nonneg (by positivity)
  rw [expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity)]
  refine (mul_le_mul_of_nonneg_left hdec (by positivity : 0 ≤ Δ ^ 2 / 2)).trans ?_
  have h6 := mul_le_mul_of_nonneg_left hpart (by positivity : 0 ≤ Δ ^ 2 / 2)
  have h7 : Δ ^ 2 / 2 * ((2 * L + 1) / (Δ / 2) ^ 2 * ps) = 2 * (2 * L + 1) * ps := by
    field_simp
  rw [mul_add, mul_add, ← mul_assoc (Δ ^ 2 / 2) (T : ℝ)]
  exact add_le_add (add_le_add hN (h6.trans_eq h7)) hF

/-- **[INC-P009, Theorem `thm:price`(iii)]** For the Gaussian family, `p ≥ 0`, `κ ≥ 2` and
`c₀ ∈ (0, 1/500]`, there is `T₀ ≥ 3`, free of the number of arms, such that `UCB-P` with any tie
rule is in the class `𝒞_{T₀}(-3/2 - p, p, B_F)`. -/
theorem ucbP_price_upper :
    ∀ p : ℝ, 0 ≤ p → ∀ κ : ℝ, 2 ≤ κ → ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 / 500 →
      ∃ T₀ : ℕ, 3 ≤ T₀ ∧
      ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
        [MeasurableSingletonClass α], ∀ π : ℕ → Learning.Algorithm Unit α ℝ,
        (∀ T : ℕ, 3 ≤ T → Incognita.StochasticBandits.IsIndexPolicy (π T)
          (Incognita.StochasticBandits.gaussianIndex
            fun _ n ↦ Incognita.StochasticBandits.ucbpLevel p κ c₀ T n)) →
        π ∈ Incognita.StochasticBandits.polyConstClass T₀ (-3 / 2 - p) p
          (Real.exp κ * (p / (2 * Real.exp 1 * c₀)) ^ (p / 2) * 2 ^ (p / 2) * Real.Gamma (p + 2) *
            2 ^ (p + 2) / √(2 * Real.pi)) := by
  intro p hp κ hκ c₀ hc₀ hc₀'
  have hsmall := ((tendsto_log_rpow_mul_exp_neg_log (3 / 2 + p + 3)).const_mul
    (4 * (180 * Real.exp κ))).eventually_le_const
      (show 4 * (180 * Real.exp κ) * 0 < 1 / 4 by norm_num)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((eventually_ucbp_conditions (3 / 2 + p) κ hc₀).and
    ((eventually_constantLevel_bounds (by positivity : 0 ≤ 3 / 2 + p) κ).and hsmall))
  refine ⟨max 3 T₁, le_max_left _ _, fun α _ _ _ _ _ π hπ T hT θ a ha ↦ ?_⟩
  have hT3 : 3 ≤ T := (le_max_left _ _).trans hT
  obtain ⟨⟨h1, h3, h4, h5⟩, ⟨-, -, hLb, -, -, h6⟩, h7⟩ := hT₁ T ((le_max_right _ _).trans hT)
  have hb2 : √(2 * constantLevel (3 / 2 + p) κ T) ^ 2 = 2 * constantLevel (3 / 2 + p) κ T :=
    Real.sq_sqrt (by linarith)
  have hcost := ucbp_cost_le hp hκ hc₀ hc₀' hT3 h1 (hLb.trans_eq hb2) h3 h4 h5 (hπ T hT3) θ ha
  have hpart := h6 T (by omega) le_rfl
  have hps := pstar_nonneg √(2 * constantLevel (3 / 2 + p) κ T) T
  have hΔ : 0 < (⨆ k, θ k) - θ a := sub_pos.2 ha
  have hK : 0 < (expFamilyKinf (gaussianReal 0 1) θ a).toReal := by
    rw [expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hdef : constantLevel (3 / 2 + p) κ T =
    Real.log T - (3 / 2 + p) * Real.log (Real.log T) - κ := rfl
  dsimp only at hcost
  rw [gap_expFamilyBandit_gaussian, ← sub_le_iff_le_add, le_div_iff₀ hK, mul_comm]
  set b := √(2 * constantLevel (3 / 2 + p) κ T)
  set ps := ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log T / Real.log (1 + (η : ℝ))⌋₊ + 1) *
    cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))
  -- the partial term
  have h8 : 2 * (2 * Real.log T + 1) * ps ≤ 1 / 4 := by
    calc _ ≤ 4 * ((b ^ 2 + 1) * ps) := by nlinarith
      _ ≤ _ := by linarith
  -- the failures at the level `log T`
  have h9 : 4 / (√(2 * Real.pi) * b ^ 3) ≤ 1 / 4 := by
    have hb12 : 12 ≤ b := Real.le_sqrt_of_sq_le (by linarith)
    have hb3 : (12 : ℝ) ^ 3 ≤ b ^ 3 := by gcongr
    have hπ1 : 1 ≤ √(2 * Real.pi) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end Incognita.P009
