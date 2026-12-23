/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.CrossingProofs
public import Incognita.P009.Decomposition

/-! # P009, `lem:3-unif`: the uniform remainder of a constant level

The proof of the frozen statement [INC-P009, Lemma `lem:3-unif`], as in the paper, from
`lem:decomposition` with the constant boundary `b = √(2ℓ)`. Its two terms are Steps 1 and 4 of the
proof of [INC-P009, Proposition `prop:ucba`], stated for one boundary value `b`:

* `sum_cdf_normal_le` (Step 1): `∑_{s < T} Φ̄(√s Δ - b) ≤ (b² + 1) / Δ²`;
* `sum_lintegral_final_failure_le` (Step 4): the final failures at the boundary `b` sum to at most
  `(4 T Ψ₂(-b) + 4 (b² + 1) p*(b, T - 1)) / Δ²`.

As in the frozen statements, `Ψ₂(-b)` is `∫ z, max (z - b) 0 ^ 2 ∂𝒩(0, 1)` and `p*(b, m)` the
infimum over `η > 0` of `2 (⌊log m / log (1 + η)⌋₊ + 1) Φ̄(b / √(1 + η))`.
-/

@[expose] public section

open MeasureTheory Finset

open ProbabilityTheory (gaussianReal cdf HasLaw iIndepFun)

open scoped ENNReal

namespace Incognita.P009

/-- `p*(b, m)` is non-negative. -/
lemma pstar_nonneg (b : ℝ) (m : ℕ) :
    0 ≤ ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
      cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ)))) :=
  Real.iInf_nonneg fun _ ↦ mul_nonneg (by positivity) (ProbabilityTheory.cdf_nonneg _ _)

/-- [INC-P009, proof of Proposition `prop:ucba`, Step 1] The normal terms at the boundary `b`:
`∑_{s < T} Φ̄(√s Δ - b) ≤ (b² + 1) / Δ²`. -/
lemma sum_cdf_normal_le (b : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (T : ℕ) :
    ∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1) (-(√(s : ℝ) * Δ - b)) ≤ (b ^ 2 + 1) / Δ ^ 2 := by
  obtain ⟨hsum, hle⟩ := tsum_cdf_sub_mul_sqrt_le_sq_add_one b hΔ
  refine le_trans ?_ hle
  rw [sum_Ico_eq_sum_range]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
    (hsum.sum_le_tsum (range (T - 1)) fun _ _ ↦ ProbabilityTheory.cdf_nonneg _ _)
  congr 1
  push_cast
  rw [add_comm (1 : ℝ)]
  ring

section Failure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : ℕ → Ω → ℝ}

/-- [INC-P009, proof of Proposition `prop:ucba`, Step 4, one count] For the boundary `b > 0`, a gap
`Δ > 0`, a count `s ≥ 1` and a value `z < √s Δ - b` of `Z`, with the margin
`γ = Δ - (z + b) / √s`: the crossing probability is at most `4 Ψ₂(-b) / Δ²` if
`z + b ≤ √s Δ / 2` (then `γ ≥ Δ / 2`), and at most `p*(b, m)` otherwise. -/
lemma measure_crossing_margin_le (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hξind : iIndepFun ξ P) {b Δ : ℝ} (hb : 0 < b)
    (hΔ : 0 < Δ) {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) {z : ℝ} (hz : z < √(s : ℝ) * Δ - b) :
    P {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ ∑ i ∈ range n, ξ i ω ≤
        -(Δ - (z + b) / √(s : ℝ)) * n - b * √(n : ℝ)} ≤
      ENNReal.ofReal (4 * (∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1) / Δ ^ 2) +
        (Set.Ioi (Δ / 2 * √(s : ℝ) - b)).indicator (fun _ ↦ ENNReal.ofReal
          (⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
            cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ)))))) z := by
  have hrs : 0 < √(s : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hs)
  set γ := Δ - (z + b) / √(s : ℝ) with hγ
  have hγ0 : 0 < γ := by
    rw [hγ, sub_pos, div_lt_iff₀ hrs]
    linarith
  by_cases hlarge : z ∈ Set.Ioi (Δ / 2 * √(s : ℝ) - b)
  · -- small `s`: the maximal bound `p*`
    rw [Set.indicator_of_mem hlarge]
    refine le_add_left ((measure_mono ?_).trans (crossing_sqrt hξm hξ hξind hb hm))
    rintro ω ⟨n, hn, hnm, hle⟩
    refine ⟨n, hn, hnm, hle.trans ?_⟩
    have : 0 ≤ γ * n := by positivity
    linarith
  · -- large `s`: the union bound, with a margin at least `Δ / 2`
    have hγΔ : Δ / 2 ≤ γ := by
      have h1 : (z + b) / √(s : ℝ) ≤ Δ / 2 := by
        rw [div_le_iff₀ hrs]
        have := not_lt.1 hlarge
        linarith
      linarith
    obtain ⟨-, h1, h2⟩ := crossing_drift hξ hξind hb hγ0 hm
    refine le_add_right ((h1.trans (ENNReal.ofReal_le_ofReal h2)).trans
      (ENNReal.ofReal_le_ofReal ?_))
    have hΨ : 0 ≤ ∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    calc (∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1) / γ ^ 2
        ≤ (∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1) / (Δ / 2) ^ 2 := by gcongr
      _ = 4 * (∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1) / Δ ^ 2 := by
          field_simp
          ring

/-- [INC-P009, proofs of Proposition `prop:ucba`, Step 4, and of Theorem `thm:anytime-upper`(i),
Step 6] The final failures at a boundary `G(n) ∈ [b, B]` that depends on the count:
`∑_{s < T} E[1{Z < √s Δ - G(s)} r_T(Δ - (Z + G(s)) / √s)]` is at most
`(4 T Ψ₂(-b) + 4 (B² + 1) p*(b, T - 1)) / Δ²`, where
`r_T(γ) = P(∃ n ≤ T - 1, S_n ≤ -γ n - G(n) √n)`. -/
lemma sum_lintegral_final_failure_le_of_le (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hξind : iIndepFun ξ P) {b B Δ : ℝ} (hb : 0 < b)
    (hΔ : 0 < Δ) {G : ℕ → ℝ} (hG : ∀ n, 1 ≤ n → b ≤ G n) (hGB : ∀ n, 1 ≤ n → G n ≤ B) {T : ℕ}
    (hT : 2 ≤ T) :
    ∑ s ∈ Ico 1 T, ∫⁻ z, (Set.Iio (√(s : ℝ) * Δ - G s)).indicator (fun z ↦
        P {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T - 1 ∧ ∑ i ∈ range n, ξ i ω ≤
          -(Δ - (z + G s) / √(s : ℝ)) * n - G n * √(n : ℝ)}) z ∂gaussianReal 0 1 ≤
      ENNReal.ofReal ((4 * T * (∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1) +
        4 * (B ^ 2 + 1) * ⨅ η : Set.Ioi (0 : ℝ),
          2 * (⌊Real.log (T - 1 : ℕ) / Real.log (1 + (η : ℝ))⌋₊ + 1) *
            cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))) / Δ ^ 2) := by
  set Ψ := ∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1 with hΨ
  set p := ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log (T - 1 : ℕ) / Real.log (1 + (η : ℝ))⌋₊ + 1) *
    cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ)))) with hp
  have hΨ0 : 0 ≤ Ψ := integral_nonneg fun _ ↦ sq_nonneg _
  have hp0 : 0 ≤ p := pstar_nonneg b (T - 1)
  -- one count
  have hterm : ∀ s ∈ Ico 1 T, ∫⁻ z, (Set.Iio (√(s : ℝ) * Δ - G s)).indicator (fun z ↦
        P {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T - 1 ∧ ∑ i ∈ range n, ξ i ω ≤
          -(Δ - (z + G s) / √(s : ℝ)) * n - G n * √(n : ℝ)}) z ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (4 * Ψ / Δ ^ 2 +
        p * cdf (gaussianReal 0 1) (-(√(s : ℝ) * (Δ / 2) - B))) := by
    intro s hs
    have hs1 := (mem_Ico.1 hs).1
    have htail : gaussianReal 0 1 (Set.Ioi (Δ / 2 * √(s : ℝ) - B)) =
        ENNReal.ofReal (cdf (gaussianReal 0 1) (-(√(s : ℝ) * (Δ / 2) - B))) := by
      rw [← ofReal_measureReal (measure_ne_top _ _),
        TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
      congr 2
      simp [mul_comm]
    calc _ ≤ ∫⁻ z, (ENNReal.ofReal (4 * Ψ / Δ ^ 2) +
            (Set.Ioi (Δ / 2 * √(s : ℝ) - B)).indicator (fun _ ↦ ENNReal.ofReal p) z)
              ∂gaussianReal 0 1 := by
          refine lintegral_mono fun z ↦ ?_
          by_cases hz : z ∈ Set.Iio (√(s : ℝ) * Δ - G s)
          · rw [Set.indicator_of_mem hz]
            -- the boundary `b` at the shifted value `z + G(s) - b`
            have hz' : z + G s - b < √(s : ℝ) * Δ - b := by linarith [Set.mem_Iio.1 hz]
            refine (measure_mono ?_).trans ((measure_crossing_margin_le hξm hξ hξind hb hΔ
              (show 1 ≤ T - 1 by omega) hs1 hz').trans (add_le_add le_rfl ?_))
            · rintro ω ⟨n, hn, hnT, hle⟩
              refine ⟨n, hn, hnT, hle.trans ?_⟩
              rw [sub_add_cancel]
              have := mul_le_mul_of_nonneg_right (hG n hn) (Real.sqrt_nonneg (n : ℝ))
              linarith
            · by_cases hmem : z + G s - b ∈ Set.Ioi (Δ / 2 * √(s : ℝ) - b)
              · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_Ioi.2 (by
                  linarith [Set.mem_Ioi.1 hmem, hGB s hs1]))]
              · rw [Set.indicator_of_notMem hmem]
                exact zero_le
          · rw [Set.indicator_of_notMem hz]
            exact zero_le
      _ = ENNReal.ofReal (4 * Ψ / Δ ^ 2) +
            ENNReal.ofReal p * gaussianReal 0 1 (Set.Ioi (Δ / 2 * √(s : ℝ) - B)) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_indicator_const measurableSet_Ioi]
      _ = _ := by
          rw [htail, ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_add (by positivity)
            (mul_nonneg hp0 (ProbabilityTheory.cdf_nonneg _ _))]
  refine (sum_le_sum hterm).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦
    add_nonneg (by positivity) (mul_nonneg hp0 (ProbabilityTheory.cdf_nonneg _ _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (sum_cdf_normal_le B (half_pos hΔ) T) hp0
  have h2 : ((T - 1 : ℕ) : ℝ) * (4 * Ψ / Δ ^ 2) ≤ T * (4 * Ψ / Δ ^ 2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T 1) (by positivity)
  calc _ ≤ T * (4 * Ψ / Δ ^ 2) + p * ((B ^ 2 + 1) / (Δ / 2) ^ 2) := add_le_add h2 h1
    _ = (4 * T * Ψ + 4 * (B ^ 2 + 1) * p) / Δ ^ 2 := by
        field_simp
        ring

/-- [INC-P009, proof of Proposition `prop:ucba`, Step 4] The final failures at the boundary `b`:
`∑_{s < T} E[1{Z < √s Δ - b} r_T(Δ - (Z + b) / √s)] ≤ (4 T Ψ₂(-b) + 4 (b² + 1) p*(b, T - 1)) / Δ²`,
where `r_T(γ) = P(∃ n ≤ T - 1, S_n ≤ -γ n - b √n)`: the constant boundary in
`sum_lintegral_final_failure_le_of_le`. -/
lemma sum_lintegral_final_failure_le (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hξind : iIndepFun ξ P) {b Δ : ℝ} (hb : 0 < b)
    (hΔ : 0 < Δ) {T : ℕ} (hT : 2 ≤ T) :
    ∑ s ∈ Ico 1 T, ∫⁻ z, (Set.Iio (√(s : ℝ) * Δ - b)).indicator (fun z ↦
        P {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T - 1 ∧ ∑ i ∈ range n, ξ i ω ≤
          -(Δ - (z + b) / √(s : ℝ)) * n - b * √(n : ℝ)}) z ∂gaussianReal 0 1 ≤
      ENNReal.ofReal ((4 * T * (∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1) +
        4 * (b ^ 2 + 1) * ⨅ η : Set.Ioi (0 : ℝ),
          2 * (⌊Real.log (T - 1 : ℕ) / Real.log (1 + (η : ℝ))⌋₊ + 1) *
            cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))) / Δ ^ 2) :=
  sum_lintegral_final_failure_le_of_le hξm hξ hξind hb hΔ (G := fun _ ↦ b) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl) hT

end Failure

/-- [INC-P009, Lemma `lem:3-unif`] For a learner that pulls every arm once and then the arm of
largest Gaussian index at the constant level `ℓ > 0`, with `b = √(2ℓ)`: for every Gaussian instance,
every sub-optimal arm `a` and every `T ≥ 2`,
`𝒦_inf (E N_a(T) - 1) ≤ ℓ + 1/2 + 4T Ψ₂(-b) + 4 (b² + 1) p*(b, T - 1)`. -/
theorem constant_level_remainder {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {ℓ : ℝ} (hℓ : 0 < ℓ) {T : ℕ} (hT : 2 ≤ T)
    (alg : Learning.Algorithm Unit α ℝ)
    (halg : Incognita.StochasticBandits.IsIndexPolicy alg
      (Incognita.StochasticBandits.gaussianIndex fun _ _ ↦ ℓ))
    (θ : α → ℝ) (a : α) (ha : θ a < ⨆ k, θ k) :
    let b : ℝ := √(2 * ℓ)
    let Ψ₂neg : ℝ → ℝ := fun x ↦ ∫ z, max (z - x) 0 ^ 2 ∂ProbabilityTheory.gaussianReal 0 1
    let pstar : ℝ → ℕ → ℝ := fun x m ↦
      ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(x / √(1 + (η : ℝ))))
    (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ a).toReal *
        (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit
            (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
              θ))) - 1) ≤
      ℓ + 1 / 2 + 4 * T * Ψ₂neg b + 4 * (b ^ 2 + 1) * pstar b (T - 1) := by
  intro b Ψ₂neg pstar
  set Δ := (⨆ k, θ k) - θ a with hΔdef
  have hΔ : 0 < Δ := sub_pos.2 ha
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hb2 : b ^ 2 = 2 * ℓ := Real.sq_sqrt (by positivity)
  have hΨ0 : 0 ≤ Ψ₂neg b := integral_nonneg fun _ ↦ sq_nonneg _
  have hp0 : 0 ≤ pstar b (T - 1) := pstar_nonneg b (T - 1)
  -- a random walk with `𝒩(0, 1)` steps: the coordinates of the product measure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ x i
  have hξm : ∀ i, Measurable (ξ i) := fun i ↦ measurable_pi_apply i
  have hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P := fun i ↦
    ⟨(hξm i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hξind : iIndepFun ξ P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hdec := decomposition hξm hξ hξind (fun _ _ ↦ ℓ) (fun _ _ _ _ ↦ hℓ) hT
    (fun _ _ _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ _ _ ↦ le_rfl) alg halg θ a ha
  simp only [← hΔdef] at hdec
  set F : ℝ := (4 * T * Ψ₂neg b + 4 * (b ^ 2 + 1) * pstar b (T - 1)) / Δ ^ 2 with hF
  have hF0 : 0 ≤ F := by positivity
  have hfail := sum_lintegral_final_failure_le hξm hξ hξind hb hΔ hT
  -- the anytime failure is at most the final failure
  have hbound : ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
      ∂(Learning.trajMeasure alg (Learning.Environment.bandit
        (StochasticBandits.expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
      ENNReal.ofReal ((b ^ 2 + 1) / Δ ^ 2 + 2 * F) := by
    refine hdec.trans ?_
    rw [sum_add_distrib, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ?_
    · rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ ProbabilityTheory.cdf_nonneg _ _]
      exact ENNReal.ofReal_le_ofReal (sum_cdf_normal_le b hΔ T)
    · rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      refine le_trans ?_ (mul_le_mul_right hfail 2)
      rw [mul_sum]
      refine sum_le_sum fun s hs ↦ ?_
      rw [← lintegral_const_mul' _ _ (by simp)]
      refine lintegral_mono fun z ↦ ?_
      by_cases hz : z ∈ Set.Iio (√(s : ℝ) * Δ - √(2 * ℓ))
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, two_mul (P _)]
        refine add_le_add (measure_mono ?_) le_rfl
        rintro ω ⟨n, hn, hns, hle⟩
        exact ⟨n, hn, by have := (mem_Ico.1 hs).2; omega, hle⟩
      · rw [Set.indicator_of_notMem hz]
        exact zero_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound
  rw [StochasticBandits.expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity), ← hΔdef]
  calc Δ ^ 2 / 2 * _ ≤ Δ ^ 2 / 2 * ((b ^ 2 + 1) / Δ ^ 2 + 2 * F) :=
        mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = (b ^ 2 + 1) / 2 + (4 * T * Ψ₂neg b + 4 * (b ^ 2 + 1) * pstar b (T - 1)) := by
        rw [hF]
        field_simp
    _ = ℓ + 1 / 2 + 4 * T * Ψ₂neg b + 4 * (b ^ 2 + 1) * pstar b (T - 1) := by
        rw [hb2]
        ring

end Incognita.P009
