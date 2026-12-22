/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.ConstantLevel
public import Incognita.P009.DecompositionMargins
public import TauCeti.Probability.Distributions.Gaussian.Moments

/-! # P009, `prop:ucba`(i): `UCB-A` with a non-decreasing level

The proof of the frozen statement [INC-P009, Proposition `prop:ucba`(i)] from `lem:decomposition`.
Steps 1 (normal term) and 4 (final failure) of the paper's proof are `sum_cdf_normal_le` and
`sum_lintegral_final_failure_le` of `Incognita/P009/ConstantLevel.lean`. The two bounds on the
anytime failure of the count `s`, at the boundary `b = b_s ≤ B = b_T`, are here:

* `lintegral_anytime_failure_le_drift` (Step 2, `b < B`): `h(B) Ψ₂(-b) / ((1 - b/B)² Δ²)`, by the
  union bound `crossing_drift` and `∫ (1 + z₊/B)² ∂𝒩(0, 1) = h(B)` (`integral_one_add_max_div_sq`);
* `lintegral_anytime_failure_le_pstar` (Step 3): `(16 Ψ₂(-b) + 2 (2B² + 1.34) p*(b, s) / s) / Δ²`.
  The paper's two cases and its numerical bound `sup x² Φ̄(x) < 0.1663` are replaced by one
  pointwise bound: with `v = √s Δ`, either `√s g_s ≥ v/4` (drift bound), or `Z + B > 3v/4`, where
  `p*(b, s) ≤ p*(b, s) (16/9) (Z + B)₊² / v²`, of mean at most `p*(b, s) (16/9) (B² + 1) / v²`.
-/

@[expose] public section

open MeasureTheory Finset

open ProbabilityTheory (gaussianReal cdf HasLaw iIndepFun)

open scoped ENNReal

namespace Incognita.P009

/-- `E Z₊ = 1 / √(2π)`, written `√(2/π) / 2`. -/
lemma integral_max_zero_gaussianReal :
    ∫ z, max z 0 ∂gaussianReal 0 1 = √(2 / Real.pi) / 2 := by
  have h1 : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  have h2 : (fun z : ℝ ↦ max z 0) = fun z ↦ (|z| + z) / 2 := by
    funext z
    rcases le_total z 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  rw [h2, integral_div, integral_add h1.abs h1, TauCeti.Probability.integral_abs_gaussianReal,
    ProbabilityTheory.integral_id_gaussianReal]
  simp

/-- `E Z₊² = 1 / 2`. -/
lemma integral_max_zero_sq_gaussianReal :
    ∫ z, max z 0 ^ 2 ∂gaussianReal 0 1 = 1 / 2 := by
  have hi : Integrable (fun z : ℝ ↦ max z 0 ^ 2) (gaussianReal 0 1) := by
    simpa using integrable_max_add_sq 0
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
    rw [ProbabilityTheory.gaussianReal_map_neg]; simp
  have hneg : ∫ z, max (-z) 0 ^ 2 ∂gaussianReal 0 1 = ∫ z, max z 0 ^ 2 ∂gaussianReal 0 1 := by
    conv_rhs => rw [← hmap]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have hi' : Integrable (fun z : ℝ ↦ max (-z) 0 ^ 2) (gaussianReal 0 1) := by
    have := hi
    rw [← hmap] at this
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).1 this
  have hsum := integral_add hi hi'
  have hsq := LMLExplore.integral_sub_sq_gaussianReal (μ := 0) (v := 1) 0
  have hfun : (fun z : ℝ ↦ max z 0 ^ 2 + max (-z) 0 ^ 2) = fun z ↦ (z - 0) ^ 2 := by
    funext z
    rcases le_total z 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  rw [hfun, hsq, hneg] at hsum
  norm_num at hsum
  linarith

/-- `E (1 + Z₊ / B)² = h(B) = 1 + √(2/π) / B + 1 / (2B²)`, with the integrability. -/
lemma integral_one_add_max_div_sq (B : ℝ) :
    Integrable (fun z : ℝ ↦ (1 + max z 0 / B) ^ 2) (gaussianReal 0 1) ∧
      ∫ z, (1 + max z 0 / B) ^ 2 ∂gaussianReal 0 1 =
        1 + √(2 / Real.pi) / B + 1 / (2 * B ^ 2) := by
  have h1 : Integrable (fun z : ℝ ↦ max z 0) (gaussianReal 0 1) :=
    ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).pos_part
  have h2 : Integrable (fun z : ℝ ↦ max z 0 ^ 2) (gaussianReal 0 1) := by
    simpa using integrable_max_add_sq 0
  have hfun : (fun z : ℝ ↦ (1 + max z 0 / B) ^ 2) =
      fun z ↦ (1 + 2 / B * max z 0) + 1 / B ^ 2 * max z 0 ^ 2 := by
    funext z; ring
  have h3 : Integrable (fun z : ℝ ↦ 1 + 2 / B * max z 0) (gaussianReal 0 1) :=
    (integrable_const 1).add (h1.const_mul _)
  rw [hfun]
  refine ⟨h3.add (h2.const_mul _), ?_⟩
  rw [integral_add h3 (h2.const_mul _), integral_add (integrable_const 1) (h1.const_mul _),
    integral_const_mul, integral_const_mul, integral_max_zero_gaussianReal,
    integral_max_zero_sq_gaussianReal]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- The probability of a crossing with the margin `Δ - (z + b) / √s` is a measurable function of
`z`, being non-decreasing. -/
lemma measurable_measure_crossing_margin {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : ℕ → Ω → ℝ) (Δ b : ℝ) (s m : ℕ) :
    Measurable fun z : ℝ ↦ P {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ ∑ i ∈ range n, ξ i ω ≤
      -(Δ - (z + b) / √(s : ℝ)) * n - b * √(n : ℝ)} := by
  refine Monotone.measurable fun z z' hzz' ↦ measure_mono ?_
  rintro ω ⟨n, hn, hnm, hle⟩
  refine ⟨n, hn, hnm, hle.trans ?_⟩
  gcongr

section Failure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : ℕ → Ω → ℝ}

/-- [INC-P009, proof of Proposition `prop:ucba`, Step 2] The anytime failure of the count `s` at
the boundary `b < B`:
`E[1{Z < √s Δ - B} q_s(Δ - (Z + b) / √s)] ≤ h(B) Ψ₂(-b) / ((1 - b/B)² Δ²)`, where
`q_s(γ) = P(∃ n ≤ s, S_n ≤ -γ n - b √n)`. -/
lemma lintegral_anytime_failure_le_drift
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hξind : iIndepFun ξ P) {b B Δ : ℝ} (hb : 0 < b)
    (hbB : b < B) (hΔ : 0 < Δ) {s : ℕ} (hs : 1 ≤ s) :
    ∫⁻ z, (Set.Iio (√(s : ℝ) * Δ - B)).indicator (fun z ↦
        P {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ s ∧ ∑ i ∈ range n, ξ i ω ≤
          -(Δ - (z + b) / √(s : ℝ)) * n - b * √(n : ℝ)}) z ∂gaussianReal 0 1 ≤
      ENNReal.ofReal ((1 + √(2 / Real.pi) / B + 1 / (2 * B ^ 2)) *
        (∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1) / ((1 - b / B) ^ 2 * Δ ^ 2)) := by
  set Ψ := ∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1
  have hΨ : 0 ≤ Ψ := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 < B := hb.trans hbB
  have hrs : 0 < √(s : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hs)
  have hr : 0 < 1 - b / B := by rw [sub_pos, div_lt_one hB]; exact hbB
  obtain ⟨hint, hval⟩ := integral_one_add_max_div_sq B
  set C := Ψ / ((1 - b / B) ^ 2 * Δ ^ 2) with hC
  have hC0 : 0 ≤ C := by positivity
  have hpt : ∀ z, (Set.Iio (√(s : ℝ) * Δ - B)).indicator (fun z ↦
        P {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ s ∧ ∑ i ∈ range n, ξ i ω ≤
          -(Δ - (z + b) / √(s : ℝ)) * n - b * √(n : ℝ)}) z ≤
      ENNReal.ofReal (C * (1 + max z 0 / B) ^ 2) := by
    intro z
    by_cases hz : z ∈ Set.Iio (√(s : ℝ) * Δ - B)
    swap
    · rw [Set.indicator_of_notMem hz]; exact zero_le
    rw [Set.indicator_of_mem hz]
    have hzB : B < √(s : ℝ) * Δ - z := by have := Set.mem_Iio.1 hz; linarith
    set v := √(s : ℝ) * Δ with hv
    have hv0 : 0 < v := by positivity
    set γ := Δ - (z + b) / √(s : ℝ) with hγ
    have hγv : √(s : ℝ) * γ = v - z - b := by rw [hγ, hv]; field_simp; ring
    -- the margin: `√s γ ≥ (1 - b / B) (v - z)`
    have hmargin : (1 - b / B) * (v - z) ≤ √(s : ℝ) * γ := by
      have : b ≤ b / B * (v - z) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hB]
        nlinarith
      rw [hγv]; linarith
    have hvz : 0 < v - z := hB.trans hzB
    have hγ0 : 0 < γ := by
      have : 0 < √(s : ℝ) * γ := lt_of_lt_of_le (by positivity) hmargin
      exact (mul_pos_iff_of_pos_left hrs).1 this
    -- the ratio: `v / (v - z) ≤ 1 + z₊ / B`
    have hratio : v ≤ (1 + max z 0 / B) * (v - z) := by
      have h0 : 0 ≤ max z 0 := le_max_right _ _
      have h1 : max z 0 ≤ max z 0 / B * (v - z) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hB]
        nlinarith
      have h2 : z ≤ max z 0 := le_max_left _ _
      linarith
    obtain ⟨-, h1, h2⟩ := crossing_drift hξ hξind hb hγ0 hs
    refine (h1.trans (ENNReal.ofReal_le_ofReal h2)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hkey : (1 - b / B) * Δ ≤ (1 + max z 0 / B) * γ := by
      have h0 : 0 ≤ 1 + max z 0 / B := by positivity
      have h3 : √(s : ℝ) * ((1 - b / B) * Δ) ≤ √(s : ℝ) * ((1 + max z 0 / B) * γ) := by
        calc √(s : ℝ) * ((1 - b / B) * Δ) = (1 - b / B) * v := by rw [hv]; ring
          _ ≤ (1 - b / B) * ((1 + max z 0 / B) * (v - z)) := by gcongr
          _ = (1 + max z 0 / B) * ((1 - b / B) * (v - z)) := by ring
          _ ≤ (1 + max z 0 / B) * (√(s : ℝ) * γ) := by gcongr
          _ = √(s : ℝ) * ((1 + max z 0 / B) * γ) := by ring
      exact le_of_mul_le_mul_left h3 hrs
    have hsq : ((1 - b / B) * Δ) ^ 2 ≤ ((1 + max z 0 / B) * γ) ^ 2 := by gcongr
    rw [hC, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc Ψ * ((1 - b / B) ^ 2 * Δ ^ 2) = Ψ * ((1 - b / B) * Δ) ^ 2 := by ring
      _ ≤ Ψ * ((1 + max z 0 / B) * γ) ^ 2 := by gcongr
      _ = Ψ * (1 + max z 0 / B) ^ 2 * γ ^ 2 := by ring
  refine (lintegral_mono hpt).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul C)
    (ae_of_all _ fun z ↦ by positivity), integral_const_mul, hval]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by rw [hC]; ring))

/-- [INC-P009, proof of Proposition `prop:ucba`, Step 3] The anytime failure of the count `s` at
the boundary `b ≤ B`:
`E[1{Z < √s Δ - B} q_s(Δ - (Z + b) / √s)] ≤ (16 Ψ₂(-b) + 2 (2B² + 1.34) p*(b, s) / s) / Δ²`. -/
lemma lintegral_anytime_failure_le_pstar (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hξind : iIndepFun ξ P) {b B Δ : ℝ} (hb : 0 < b)
    (hbB : b ≤ B) (hΔ : 0 < Δ) {s : ℕ} (hs : 1 ≤ s) :
    ∫⁻ z, (Set.Iio (√(s : ℝ) * Δ - B)).indicator (fun z ↦
        P {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ s ∧ ∑ i ∈ range n, ξ i ω ≤
          -(Δ - (z + b) / √(s : ℝ)) * n - b * √(n : ℝ)}) z ∂gaussianReal 0 1 ≤
      ENNReal.ofReal ((8 * (∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1) +
        (2 * B ^ 2 + 1.34) * (⨅ η : Set.Ioi (0 : ℝ),
          2 * (⌊Real.log s / Real.log (1 + (η : ℝ))⌋₊ + 1) *
            cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))) / s) * (2 / Δ ^ 2)) := by
  set Ψ := ∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1
  set p := ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log s / Real.log (1 + (η : ℝ))⌋₊ + 1) *
    cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))
  have hΨ : 0 ≤ Ψ := integral_nonneg fun _ ↦ sq_nonneg _
  have hp : 0 ≤ p := pstar_nonneg b s
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hrs : 0 < √(s : ℝ) := Real.sqrt_pos.2 hs0
  set v := √(s : ℝ) * Δ with hv
  have hv0 : 0 < v := by positivity
  have hv2 : v ^ 2 = s * Δ ^ 2 := by rw [hv, mul_pow, Real.sq_sqrt hs0.le]
  set D := p * (16 / 9) / v ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have hpt : ∀ z, (Set.Iio (v - B)).indicator (fun z ↦
        P {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ s ∧ ∑ i ∈ range n, ξ i ω ≤
          -(Δ - (z + b) / √(s : ℝ)) * n - b * √(n : ℝ)}) z ≤
      ENNReal.ofReal (16 * Ψ / Δ ^ 2 + D * max (z + B) 0 ^ 2) := by
    intro z
    by_cases hz : z ∈ Set.Iio (v - B)
    swap
    · rw [Set.indicator_of_notMem hz]; exact zero_le
    rw [Set.indicator_of_mem hz]
    have hzB := Set.mem_Iio.1 hz
    set γ := Δ - (z + b) / √(s : ℝ) with hγ
    have hγv : √(s : ℝ) * γ = v - z - b := by rw [hγ, hv]; field_simp; ring
    have hγ0 : 0 < γ := by
      have : 0 < √(s : ℝ) * γ := by rw [hγv]; linarith
      exact (mul_pos_iff_of_pos_left hrs).1 this
    by_cases hlarge : z + B ≤ 3 / 4 * v
    · -- the margin is at least `Δ / 4`: the union bound
      have hγΔ : Δ / 4 ≤ γ := by
        refine le_of_mul_le_mul_left ?_ hrs
        rw [hγv]
        linarith
      obtain ⟨-, h1, h2⟩ := crossing_drift hξ hξind hb hγ0 hs
      refine (h1.trans (ENNReal.ofReal_le_ofReal h2)).trans (ENNReal.ofReal_le_ofReal ?_)
      calc Ψ / γ ^ 2 ≤ Ψ / (Δ / 4) ^ 2 := by gcongr
        _ = 16 * Ψ / Δ ^ 2 := by field_simp; ring
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · -- `Z + B` is large: the maximal bound `p*`
      rw [not_le] at hlarge
      refine ((measure_mono ?_).trans (crossing_sqrt hξm hξ hξind hb hs)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      · rintro ω ⟨n, hn, hns, hle⟩
        refine ⟨n, hn, hns, hle.trans ?_⟩
        have : 0 ≤ γ * n := by positivity
        linarith
      · have hsq : (3 / 4 * v) ^ 2 ≤ max (z + B) 0 ^ 2 := by
          gcongr
          exact hlarge.le.trans (le_max_left _ _)
        have h3 : p ≤ D * max (z + B) 0 ^ 2 := by
          calc p = D * (3 / 4 * v) ^ 2 := by rw [hD]; field_simp; ring
            _ ≤ _ := by gcongr
        have h4 : 0 ≤ 16 * Ψ / Δ ^ 2 := by positivity
        change p ≤ _
        linarith
  refine (lintegral_mono hpt).trans ?_
  have hi := integrable_max_add_sq B
  have hc : Integrable (fun _ : ℝ ↦ 16 * Ψ / Δ ^ 2) (gaussianReal 0 1) := integrable_const _
  have hcD : Integrable (fun z : ℝ ↦ 16 * Ψ / Δ ^ 2 + D * max (z + B) 0 ^ 2) (gaussianReal 0 1) :=
    hc.add (hi.const_mul D)
  rw [← ofReal_integral_eq_lintegral_ofReal hcD (ae_of_all _ fun z ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add hc (hi.const_mul D), integral_const_mul]
  have h5 := mul_le_mul_of_nonneg_left (integral_max_add_sq_le B) hD0
  have h6 : D * (B ^ 2 + 1) ≤ (2 * B ^ 2 + 1.34) * p / s * (2 / Δ ^ 2) := by
    have h7 : 16 / 9 * (B ^ 2 + 1) ≤ 2 * (2 * B ^ 2 + 1.34) := by nlinarith [sq_nonneg B]
    calc D * (B ^ 2 + 1) = p / (s * Δ ^ 2) * (16 / 9 * (B ^ 2 + 1)) := by rw [hD, hv2]; ring
      _ ≤ p / (s * Δ ^ 2) * (2 * (2 * B ^ 2 + 1.34)) := by gcongr
      _ = _ := by field_simp
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  calc _ ≤ 16 * Ψ / Δ ^ 2 + (2 * B ^ 2 + 1.34) * p / s * (2 / Δ ^ 2) := by linarith
    _ = _ := by ring

end Failure

/-- [INC-P009, Proposition `prop:ucba`(i)] `UCB-A` with a non-decreasing level `ℓ(t) > 0`: for every
Gaussian instance, every sub-optimal arm `a` and every `T ≥ 2`,
`𝒦_inf (E N_a(T) - 1) ≤ ℓ(T) + 1/2 + Γ(T)`, with `Γ` of (`eq:3-Gamma`). -/
theorem ucba_upper {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ℓ : ℕ → ℝ) (hℓ : ∀ t, 1 ≤ t → 0 < ℓ t) (hmono : ∀ t t', 1 ≤ t → t ≤ t' → ℓ t ≤ ℓ t')
    (alg : Learning.Algorithm Unit α ℝ)
    (halg : Incognita.StochasticBandits.IsIndexPolicy alg
      (Incognita.StochasticBandits.gaussianIndex fun t _ ↦ ℓ t))
    (θ : α → ℝ) (a : α) (ha : θ a < ⨆ k, θ k) {T : ℕ} (hT : 2 ≤ T) :
    let b : ℕ → ℝ := fun t ↦ √(2 * ℓ t)
    let h : ℝ → ℝ := fun x ↦ 1 + √(2 / Real.pi) / x + 1 / (2 * x ^ 2)
    let Ψ₂neg : ℝ → ℝ := fun x ↦ ∫ z, max (z - x) 0 ^ 2 ∂ProbabilityTheory.gaussianReal 0 1
    let pstar : ℝ → ℕ → ℝ := fun x m ↦
      ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(x / √(1 + (η : ℝ))))
    let second : ℕ → ℝ := fun s ↦
      8 * Ψ₂neg (b s) + (2 * b T ^ 2 + 1.34) * pstar (b s) s / s
    let Γ : ℝ := ∑ s ∈ Finset.Ico 1 T,
        (if b s < b T then min (h (b T) * Ψ₂neg (b s) / (2 * (1 - b s / b T) ^ 2)) (second s)
          else second s) +
      2 * T * Ψ₂neg (b T) + 2 * (b T ^ 2 + 1) * pstar (b T) (T - 1)
    (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ a).toReal *
        (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit
            (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
              θ))) - 1) ≤
      ℓ T + 1 / 2 + Γ := by
  intro b h Ψ₂neg pstar second Γ
  set Δ := (⨆ k, θ k) - θ a with hΔdef
  have hΔ : 0 < Δ := sub_pos.2 ha
  have hbpos : ∀ t, 1 ≤ t → 0 < b t := fun t ht ↦ Real.sqrt_pos.2 (by linarith [hℓ t ht])
  have hbT : 0 < b T := hbpos T (by omega)
  have hbT2 : b T ^ 2 = 2 * ℓ T := Real.sq_sqrt (by linarith [hℓ T (by omega)])
  have hΨ0 : ∀ x, 0 ≤ Ψ₂neg x := fun x ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hp0 : ∀ x m, 0 ≤ pstar x m := fun x m ↦ pstar_nonneg x m
  have hh0 : 0 ≤ h (b T) := by positivity
  -- a random walk with `𝒩(0, 1)` steps: the coordinates of the product measure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ x i
  have hξm : ∀ i, Measurable (ξ i) := fun i ↦ measurable_pi_apply i
  have hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P := fun i ↦
    ⟨(hξm i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hξind : iIndepFun ξ P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  obtain ⟨hD₁, hD₂, hbs⟩ := decomposition_margins.2 ℓ hℓ hmono T hT
  have hdec := decomposition hξm hξ hξind (fun t _ ↦ ℓ t) (fun t _ ht _ ↦ hℓ t ht) hT
    hD₁ hD₂ alg halg θ a ha
  simp only [← hΔdef] at hdec
  set term : ℕ → ℝ := fun s ↦
    if b s < b T then min (h (b T) * Ψ₂neg (b s) / (2 * (1 - b s / b T) ^ 2)) (second s)
      else second s with hterm
  have hsecond0 : ∀ s, 0 ≤ second s := fun s ↦ by have := hΨ0 (b s); have := hp0 (b s) s; positivity
  have hterm0 : ∀ s, 0 ≤ term s := fun s ↦ by
    simp only [hterm]
    split_ifs
    · exact le_min (by have := hΨ0 (b s); positivity) (hsecond0 s)
    · exact hsecond0 s
  -- the anytime failure of the count `s`
  have hany : ∀ s ∈ Ico 1 T, ∫⁻ z, (Set.Iio (√(s : ℝ) * Δ - b T)).indicator (fun z ↦
        P {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ s ∧ ∑ i ∈ range n, ξ i ω ≤
          -(Δ - (z + b s) / √(s : ℝ)) * n - b s * √(n : ℝ)}) z ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (term s * (2 / Δ ^ 2)) := by
    intro s hs
    obtain ⟨hs1, hsT⟩ := mem_Ico.1 hs
    have hsec := lintegral_anytime_failure_le_pstar hξm hξ hξind (hbpos s hs1)
      (hbs s hs1 (by omega)) hΔ hs1
    simp only [hterm]
    split_ifs with hlt
    · rcases min_choice (h (b T) * Ψ₂neg (b s) / (2 * (1 - b s / b T) ^ 2)) (second s) with hm | hm
      · rw [hm]
        refine (lintegral_anytime_failure_le_drift hξ hξind (hbpos s hs1) hlt hΔ hs1).trans
          (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
        have : 1 - b s / b T ≠ 0 := (sub_pos.2 ((div_lt_one hbT).2 hlt)).ne'
        change h (b T) * Ψ₂neg (b s) / ((1 - b s / b T) ^ 2 * Δ ^ 2) = _
        field_simp
      · rw [hm]; exact hsec
    · exact hsec
  have hfail := sum_lintegral_final_failure_le hξm hξ hξind hbT hΔ hT
  set F : ℝ := (4 * T * Ψ₂neg (b T) + 4 * (b T ^ 2 + 1) * pstar (b T) (T - 1)) / Δ ^ 2 with hF
  have hF0 : 0 ≤ F := by have := hΨ0 (b T); have := hp0 (b T) (T - 1); positivity
  have hS0 : 0 ≤ ∑ s ∈ Ico 1 T, term s * (2 / Δ ^ 2) :=
    sum_nonneg fun s _ ↦ mul_nonneg (hterm0 s) (by positivity)
  have hbound : ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
      ∂(Learning.trajMeasure alg (Learning.Environment.bandit
        (StochasticBandits.expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
      ENNReal.ofReal ((b T ^ 2 + 1) / Δ ^ 2 + (∑ s ∈ Ico 1 T, term s * (2 / Δ ^ 2) + F)) := by
    refine hdec.trans ?_
    rw [sum_add_distrib, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add hS0 hF0]
    refine add_le_add ?_ ?_
    · rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ ProbabilityTheory.cdf_nonneg _ _]
      exact ENNReal.ofReal_le_ofReal (sum_cdf_normal_le (b T) hΔ T)
    · refine le_trans ?_ (add_le_add ((sum_le_sum hany).trans_eq
        (ENNReal.ofReal_sum_of_nonneg fun s _ ↦ mul_nonneg (hterm0 s) (by positivity)).symm) hfail)
      rw [← sum_add_distrib]
      refine sum_le_sum fun s _ ↦ ?_
      rw [← lintegral_add_left
        ((measurable_measure_crossing_margin P ξ Δ (b s) s s).indicator measurableSet_Iio)]
      refine lintegral_mono fun z ↦ ?_
      by_cases hz : z ∈ Set.Iio (√(s : ℝ) * Δ - b T)
      · simp only [Set.indicator_of_mem hz]
        rw [Set.indicator_of_mem (show z ∈ Set.Iio (√(s : ℝ) * Δ - √(2 * ℓ T)) from hz)]
      · rw [Set.indicator_of_notMem (show z ∉ Set.Iio (√(s : ℝ) * Δ - √(2 * ℓ T)) from hz)]
        exact zero_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound
  rw [StochasticBandits.expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity), ← hΔdef]
  calc Δ ^ 2 / 2 * _ ≤ Δ ^ 2 / 2 *
        ((b T ^ 2 + 1) / Δ ^ 2 + (∑ s ∈ Ico 1 T, term s * (2 / Δ ^ 2) + F)) :=
        mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = (b T ^ 2 + 1) / 2 + (∑ s ∈ Ico 1 T, term s +
          2 * T * Ψ₂neg (b T) + 2 * (b T ^ 2 + 1) * pstar (b T) (T - 1)) := by
        rw [hF, ← sum_mul]
        field_simp
        ring
    _ = ℓ T + 1 / 2 + Γ := by
        rw [show (b T ^ 2 + 1) / 2 = ℓ T + 1 / 2 by rw [hbT2]; ring]

end Incognita.P009
