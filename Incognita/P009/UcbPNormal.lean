/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.Ma3NormalCost
public import Incognita.P009.TwoLevelCost

/-! # P009, `lem:2b-pn`: the normal term of `UCB-P`

The level of `UCB-P` at the count `n` is `Λ_n = min {L, ℓ + c₀ L / n}`, with `L = log T` and
`ℓ = ℓ_C = L - (3/2 + p) log L - κ`.

* `capped_normal_cost`: for real `ℓ ≤ L` and `c₀ ≤ 1/500`, under the conditions of the paper,
  `(Δ² / 2) ∑_{n ≥ 1} Φ̄(Δ √n - √(2 Λ_n)) ≤ ℓ + 1`. The integer part of the exit count pays for the
  raise, as in [INC-P009, Lemma `lem:normal-raised`]: the penalty is bounded below at two points
  (`le_penalty_add_penalty`, `le_integral_gaussianReal_of_le_add_sub`), not by counting the pieces
  between the thresholds, which gives `0.0516 y` or `0.102 b_C` for the paper's `0.0388 y` or
  `0.0604 b_C`, `y = Δ² / 2`.
* `ucbP_normal_term`: the frozen statement of [INC-P009, Lemma `lem:2b-pn`].
-/

@[expose] public section

open MeasureTheory Real Set

open ProbabilityTheory (gaussianReal cdf cdf_nonneg HasLaw iIndepFun)

open scoped ENNReal

namespace Incognita.P009

/-- [INC-P009, proof of Lemma `lem:2b-pn`] For the boundary `β_n = √(2 min {L, ℓ + c₀ L / n})`
with `78 ≤ ℓ ≤ L ≤ 2ℓ`, `0 < c₀ ≤ 1/500`, `1 + √(2L) ≤ 1.1 √(2ℓ)` and
`2.5 (L - ℓ) ≤ 0.0604 √(2ℓ)`: `(Δ² / 2) ∑_{n ≥ 1} Φ̄(Δ √n - β_n) ≤ ℓ + 1`, and the series
converges. -/
lemma capped_normal_cost {ℓ L c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1 / 500) (hℓ : 78 ≤ ℓ)
    (hLℓ : L ≤ 2 * ℓ) (hℓL : ℓ ≤ L) (hB : 1 + √(2 * L) ≤ 1.1 * √(2 * ℓ))
    (hD : 2.5 * (L - ℓ) ≤ 0.0604 * √(2 * ℓ)) {β : ℕ → ℝ}
    (hβdef : ∀ n, β n = √(2 * min L (ℓ + c₀ * L / n))) {Δ : ℝ} (hΔ : 0 < Δ) :
    Summable (fun n : ℕ ↦
        cdf (gaussianReal 0 1) (-(Δ * √((n + 1 : ℕ) : ℝ) - β (n + 1)))) ∧
      Δ ^ 2 / 2 * ∑' n : ℕ, cdf (gaussianReal 0 1) (-(Δ * √((n + 1 : ℕ) : ℝ) - β (n + 1))) ≤
        ℓ + 1 := by
  have hL0 : 0 < L := by linarith
  have hr : ∀ n : ℕ, 0 ≤ c₀ * L / n := fun n ↦ by positivity
  have hΛ : ∀ n : ℕ, ℓ ≤ min L (ℓ + c₀ * L / n) := fun n ↦ le_min hℓL (by linarith [hr n])
  have hβsq : ∀ n, β n ^ 2 = 2 * min L (ℓ + c₀ * L / n) := fun n ↦ by
    rw [hβdef]; exact sq_sqrt (by linarith [hΛ n])
  have hβ : ∀ n, 1 ≤ n → 0 < β n := fun n _ ↦ by
    rw [hβdef]; exact sqrt_pos.2 (by linarith [hΛ n])
  have hΛmono : ∀ n n' : ℕ, 1 ≤ n → n ≤ n' →
      min L (ℓ + c₀ * L / n') ≤ min L (ℓ + c₀ * L / n) := fun n n' hn hnn ↦ by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    gcongr
  have hβmono : ∀ n n', 1 ≤ n → n ≤ n' → β n' ≤ β n := fun n n' hn hnn ↦ by
    rw [hβdef, hβdef]
    exact sqrt_le_sqrt (by linarith [hΛmono n n' hn hnn])
  set b := √(2 * ℓ) with hbdef
  have hb2 : b ^ 2 = 2 * ℓ := sq_sqrt (by linarith)
  have hb12 : 12.4 ≤ b := le_sqrt_of_sq_le (by linarith)
  have hbβ : ∀ n, 1 ≤ n → b ≤ β n := fun n _ ↦ by
    rw [hβdef]; exact sqrt_le_sqrt (by linarith [hΛ n])
  have hβ1sq : β 1 ^ 2 ≤ 2 * L := by rw [hβsq]; linarith [min_le_left L (ℓ + c₀ * L / (1 : ℕ))]
  have hβ1 : β 1 ≤ 1.1 * b - 1 := by
    have : β 1 ≤ √(2 * L) := le_sqrt_of_sq_le hβ1sq
    linarith
  have hk : ∀ z, ∀ s, 1 ≤ s →
      (s ≤ {s : ℕ | 1 ≤ s ∧ Δ * √(s : ℝ) - β s < z}.ncard ↔ Δ * √(s : ℝ) - β s < z) :=
    fun z _ hs ↦ le_ncard_iff_sub_lt hβmono hΔ z hs
  set k : ℝ → ℕ := fun z ↦ {s : ℕ | 1 ≤ s ∧ Δ * √(s : ℝ) - β s < z}.ncard
  refine ⟨(tsum_cdf_eq_integral_count hβ hβmono hΔ hk).2.1, ?_⟩
  obtain ⟨hpi, hmain⟩ := normal_cost_add_penalty_le hβ hβmono hΔ hk
  have hpen0 := fun z ↦ count_mul_le hΔ hk z
  set pen : ℝ → ℝ := fun z ↦ (z + β (max (k z) 1)) ^ 2 / 2 - Δ ^ 2 / 2 * k z
  have hpenm : Measurable pen :=
    ((measurable_id.add (antitone_level hβmono hk).measurable).pow_const 2 |>.div_const 2).sub
      ((Nat.mono_cast.comp (monotone_of_le_iff hk)).measurable.const_mul _)
  -- the raise `E` at the exit count `k(-b / 2)`
  set k₀ := k (-(b / 2))
  obtain ⟨E, hEdef⟩ : ∃ E, min L (ℓ + c₀ * L / (max k₀ 1 : ℕ)) - ℓ = E := ⟨_, rfl⟩
  have hE1 : E ≤ L - ℓ := by
    rw [← hEdef]; linarith [min_le_left L (ℓ + c₀ * L / (max k₀ 1 : ℕ))]
  -- far from the exit, the level is at most `L ≤ 2ℓ`, on an event of probability `e^{-ℓ/4}`
  have hfar : L * cdf (gaussianReal 0 1) (-(b / 2)) ≤ 0.1 := by
    have h1 : cdf (gaussianReal 0 1) (-(b / 2)) ≤ exp (-ℓ / 4) :=
      cdf_neg_half_sqrt_le (by linarith)
    have h2 : 20 * ℓ ≤ exp (ℓ / 4) := by
      have h := pow_div_factorial_le_exp (ℓ / 4) (by linarith) 4
      rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num [Nat.factorial]] at h
      have h3 : (78 : ℝ) ^ 3 ≤ ℓ ^ 3 := by gcongr
      nlinarith
    calc L * cdf (gaussianReal 0 1) (-(b / 2)) ≤ 2 * ℓ * exp (-ℓ / 4) := by
          gcongr; exact cdf_nonneg _ _
      _ ≤ 0.1 := by
          rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]; linarith
  have hlevel : 1 / 2 * ∫ z, β (max (k z) 1) ^ 2 ∂gaussianReal 0 1 ≤ ℓ + E + 0.1 := by
    have h1 := integral_level_sq_le hβ hβmono hk (b / 2)
    rw [hβsq] at h1
    have h2 := mul_le_mul_of_nonneg_right hβ1sq (cdf_nonneg (gaussianReal 0 1) (-(b / 2)))
    linarith
  obtain ⟨y, hyΔ⟩ : ∃ y, Δ ^ 2 / 2 = y := ⟨_, rfl⟩
  have hy : 0 < y := hyΔ ▸ by positivity
  have hE2 : E ≤ 0.032 * y := by
    have h1 : b / 2 ≤ Δ * √((k₀ + 1 : ℕ) : ℝ) := by
      have h := (hk (-(b / 2)) (k₀ + 1) (Nat.le_add_left 1 k₀)).not.1 (Nat.not_succ_le_self k₀)
      linarith [hbβ (k₀ + 1) (Nat.le_add_left 1 k₀)]
    have h2 := pow_le_pow_left₀ (by linarith) h1 2
    rw [mul_pow, div_pow, hb2, sq_sqrt (Nat.cast_nonneg _)] at h2
    have h3 : ((k₀ + 1 : ℕ) : ℝ) ≤ 2 * ((max k₀ 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k₀ + 1 ≤ 2 * max k₀ 1)
    have h4 : (0 : ℝ) < ((max k₀ 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max k₀ 1)
    have h5 : ℓ ≤ 8 * y * ((max k₀ 1 : ℕ) : ℝ) := by
      rw [← hyΔ]; nlinarith [sq_nonneg Δ]
    have h6 : c₀ * L / ((max k₀ 1 : ℕ) : ℝ) ≤ 0.032 * y := by
      rw [div_le_iff₀ h4]
      calc c₀ * L ≤ 1 / 500 * (2 * ℓ) := by gcongr
        _ ≤ _ := by linarith
    linarith [min_le_right L (ℓ + c₀ * L / (max k₀ 1 : ℕ))]
  -- the penalty pays for the raise
  have key : E ≤ ∫ z, pen z ∂gaussianReal 0 1 := by
    rcases le_or_gt y (2 * b) with hyb | hyb
    · have hδ : y / (2 * b) * b = y / 2 := by field_simp
      have hδ0 : 0 ≤ y / (2 * b) := by positivity
      have hδ1 : y / (2 * b) ≤ 1 := (div_le_one (by linarith)).2 hyb
      have hpen := le_integral_gaussianReal_of_le_add_sub (m := 0.43 * y) hpen0 hpenm hpi hδ0
        hδ1 (by positivity) fun z hz hz₁ ↦ le_penalty_add_penalty hΔ hβmono hk (by linarith)
          hbβ hβ1 hδ0 hz hz₁ (by nlinarith) (by rw [hyΔ]; nlinarith)
      linarith
    · have hpen := le_integral_gaussianReal_of_le_add_sub (m := 0.85 * b) hpen0 hpenm hpi
        zero_le_one le_rfl (by positivity) fun z hz hz₁ ↦ le_penalty_add_penalty hΔ hβmono hk
          (by linarith) hbβ hβ1 zero_le_one hz hz₁ (by linarith) (by rw [hyΔ]; linarith)
      linarith
  linarith

/-- The constant part `ℓ_C = log T - (3/2 + p) log log T - κ` of the level of `UCB-P` is at most
`log T`, for `p ≥ 0`, `κ ≥ 0` and `T ≥ 3`. -/
lemma ucbp_const_le_log {p κ : ℝ} (hp : 0 ≤ p) (hκ : 0 ≤ κ) {T : ℕ} (hT : 3 ≤ T) :
    log T - (3 / 2 + p) * log (log T) - κ ≤ log T := by
  have h1 : 1 ≤ log (T : ℝ) := by
    rw [le_log_iff_exp_le (by positivity)]
    exact exp_one_lt_three.le.trans (by exact_mod_cast hT)
  have := mul_nonneg (by positivity : 0 ≤ 3 / 2 + p) (log_nonneg h1)
  linarith

/-- [INC-P009, Lemma `lem:2b-pn`] The normal term of `UCB-P`: under the conditions of the paper on
`ℓ_C = log T - (3/2 + p) log log T - κ`, `(Δ²/2) (E τ_a(θ⋆) - 1) ≤ ℓ_C + 1` for every `Δ > 0`, where
`τ_a(θ⋆)` is the first count `n ≥ 1` with `S_n / n + b_n / √n < Δ`. From `capped_normal_cost`; the
conditions `log T - ℓ_C ≤ c₀ log T` and `(log T - ℓ_C) e^{-ℓ_C/4} ≤ 1` are not used. -/
theorem ucbP_normal_term {p κ c₀ : ℝ} (hp : 0 ≤ p) (hκ : 2 ≤ κ)
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1 / 500) {T : ℕ} (hT : 3 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) :
    let L := Real.log T
    let ℓC := L - (3 / 2 + p) * Real.log L - κ
    let bC := √(2 * ℓC)
    let b : ℕ → ℝ := fun n ↦ √(2 * Incognita.StochasticBandits.ucbpLevel p κ c₀ T n)
    let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, ξ i ω
    let τ : ℝ → Ω → ℕ∞ := fun Δ ω ↦ sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | 1 ≤ n ∧
      S n ω / n + b n / √(n : ℝ) < Δ})
    max 78 (L / 2) ≤ ℓC → L - ℓC ≤ c₀ * L → (1 + √(2 * L)) / bC ≤ 1.1 →
      2.5 * (L - ℓC) ≤ 0.0604 * bC → (L - ℓC) * Real.exp (-ℓC / 4) ≤ 1 →
      ∀ Δ : ℝ, 0 < Δ →
        ENNReal.ofReal (Δ ^ 2 / 2) * (∫⁻ ω, (τ Δ ω : ℝ≥0∞) ∂ℙ - 1) ≤ ENNReal.ofReal (ℓC + 1) := by
  intro L ℓC bC b S τ h1 _ h3 h4 _ Δ hΔ
  have hℓ : 78 ≤ ℓC := (le_max_left _ _).trans h1
  have hbC : 0 < bC := sqrt_pos.2 (by linarith)
  obtain ⟨hsum, hle⟩ := capped_normal_cost (β := b) hc₀ hc₀' hℓ
    (by linarith [(le_max_right _ _).trans h1]) (ucbp_const_le_log hp (by linarith) hT)
    ((div_le_iff₀ hbC).1 h3) h4 (fun _ ↦ rfl) hΔ
  exact (ofReal_mul_lintegral_exit_sub_one_le hξ hξind b Δ hsum).trans
    (ENNReal.ofReal_le_ofReal hle)

end Incognita.P009
