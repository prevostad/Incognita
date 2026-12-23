/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.NormalRaised
public import Incognita.P009.RaisedSum

/-! # P009, `thm:anytime-upper`(i) and `thm:main`(iii), upper bound: `UCB-R`

The proof of the frozen statements [INC-P009, Theorem `thm:anytime-upper`(i)] (`anytime_upper_ucbR`)
and [INC-P009, Theorem `thm:main`(iii), upper bound, `𝒜 = ℝ`] (`ucbR_upper_anytime`), from the
decomposition `decomp_raised`. The normal term is `normal_raised`. The anytime failure of the count
`s`, with `v = √s Δ`, is bounded by `lintegral_raised_anytime_failure_le`:

* region I, a margin at least `Δ/4`: the crossing of `lem:raised-crossing`, summed over `s` by
  `exists_sum_raised_crossing_le`;
* region II, `Z > v/2`: the probability `Φ̄(v/2)`, summed by `sum_cdf_normal_le`;
* region III, otherwise: then `v < 4 B(ℓ(s), s)`, and `p*(b_s, s)` is at most
  `16 B(ℓ(s), s)² p*(b_s, s) / (s Δ²) ≤ 64 ℓ(s) p*(b_s, s) / (s Δ²)`, whose sum over `s` converges
  (`summable_pstar_anytimeLevel`): the paper's three cases and its threshold `σ_T` are not needed.

The final failure is `sum_lintegral_final_failure_le_of_le` and `eventually_final_failure_le`.
-/

@[expose] public section

open MeasureTheory Finset Filter

open ProbabilityTheory (gaussianReal cdf HasLaw iIndepFun)

open scoped ENNReal

namespace Incognita.P009

/-- The raised boundary at a count `n ≥ 1`, for `ϑ ∈ [0, 1]` and `ℓ ≥ 0`:
`2ℓ ≤ B(ℓ, n)² ≤ 4ℓ`. -/
lemma raisedBoundary_sq_mem {ϑ ℓ : ℝ} (hϑ : 0 ≤ ϑ) (hϑ₁ : ϑ ≤ 1) (hℓ : 0 ≤ ℓ) {n : ℕ}
    (hn : 1 ≤ n) : √(2 * ℓ) ≤ √(2 * (ℓ + ϑ * Real.posLog (ℓ / n))) ∧
      √(2 * (ℓ + ϑ * Real.posLog (ℓ / n))) ^ 2 ≤ 4 * ℓ := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ ϑ * Real.posLog (ℓ / n) := mul_nonneg hϑ Real.posLog_nonneg
  have h1 : Real.posLog (ℓ / n) ≤ ℓ := by
    have h2 : ℓ / n ≤ ℓ := div_le_self hℓ hn1
    refine max_le hℓ ((Real.log_le_self (by positivity)).trans h2)
  refine ⟨Real.sqrt_le_sqrt (by linarith), ?_⟩
  rw [Real.sq_sqrt (by linarith)]
  nlinarith [mul_le_mul hϑ₁ h1 Real.posLog_nonneg zero_le_one]

section Failure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : ℕ → Ω → ℝ}

/-- [INC-P009, proof of Theorem `thm:anytime-upper`(i), Steps 3 to 5] The anytime failure of the
count `s` at a boundary `G(n) ≥ b > 0` with `G(s) ≤ B` and `G(s)² ≤ 2b²`: at most the probability of
a crossing with the drift `Δ/4` (region I), plus `Φ̄(√s Δ / 2)` (region II), plus
`32 b² p*(b, s) / (s Δ²)` (region III). -/
lemma lintegral_raised_anytime_failure_le (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hξind : iIndepFun ξ P) {b B Δ : ℝ} (hb : 0 < b)
    (hΔ : 0 < Δ) {G : ℕ → ℝ} (hG : ∀ n, 1 ≤ n → b ≤ G n) {s : ℕ} (hs : 1 ≤ s)
    (hG2 : G s ^ 2 ≤ 2 * b ^ 2) (hB : G s ≤ B) :
    ∫⁻ z, (Set.Iio (√(s : ℝ) * Δ - B)).indicator (fun z ↦
        P {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ s ∧ ∑ i ∈ range n, ξ i ω ≤
          -(Δ - (z + G s) / √(s : ℝ)) * n - G n * √(n : ℝ)}) z ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ ∑ i ∈ range n, ξ i ω ≤
          -(Δ / 4) * n - G n * √(n : ℝ)} +
        cdf (gaussianReal 0 1) (-(√(s : ℝ) * (Δ / 2) - 0)) +
        32 * b ^ 2 * (⨅ η : Set.Ioi (0 : ℝ),
          2 * (⌊Real.log s / Real.log (1 + (η : ℝ))⌋₊ + 1) *
            cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))) / (s * Δ ^ 2)) := by
  set p := ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log s / Real.log (1 + (η : ℝ))⌋₊ + 1) *
    cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))
  set E := {ω | ∃ n : ℕ, 1 ≤ n ∧ ∑ i ∈ range n, ξ i ω ≤ -(Δ / 4) * n - G n * √(n : ℝ)}
  have hp : 0 ≤ p := pstar_nonneg b s
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hrs : 0 < √(s : ℝ) := Real.sqrt_pos.2 hs0
  set D := 32 * b ^ 2 * p / (s * Δ ^ 2) with hD
  have hD0 : 0 ≤ D := by positivity
  refine (lintegral_mono (g := fun z ↦ ENNReal.ofReal (P.real E + D) +
    (Set.Ioi (√(s : ℝ) * (Δ / 2) - 0)).indicator (fun _ ↦ 1) z) fun z ↦ ?_).trans (le_of_eq ?_)
  · dsimp only
    by_cases hz : z ∈ Set.Iio (√(s : ℝ) * Δ - B)
    swap
    · rw [Set.indicator_of_notMem hz]; exact zero_le
    rw [Set.indicator_of_mem hz]
    have hzB := Set.mem_Iio.1 hz
    by_cases hII : z ∈ Set.Ioi (√(s : ℝ) * (Δ / 2) - 0)
    · -- region II
      rw [Set.indicator_of_mem hII]
      exact le_add_left prob_le_one
    rw [Set.indicator_of_notMem hII, add_zero]
    have hz2 : z ≤ √(s : ℝ) * (Δ / 2) := by simpa using hII
    set γ := Δ - (z + G s) / √(s : ℝ) with hγ
    have hγv : √(s : ℝ) * γ = √(s : ℝ) * Δ - z - G s := by rw [hγ]; field_simp; ring
    have hγ0 : 0 < γ := (mul_pos_iff_of_pos_left hrs).1 (by rw [hγv]; linarith)
    by_cases hI : G s ≤ √(s : ℝ) * (Δ / 4)
    · -- region I: the margin is at least `Δ / 4`
      have hγΔ : Δ / 4 ≤ γ := le_of_mul_le_mul_left (by rw [hγv]; linarith) hrs
      refine (measure_mono ?_).trans ((ofReal_measureReal (measure_ne_top P E)).symm.trans_le
        (ENNReal.ofReal_le_ofReal (by linarith)))
      rintro ω ⟨n, hn, -, hle⟩
      exact ⟨n, hn, hle.trans (by gcongr)⟩
    · -- region III: `√s Δ < 4 G(s)`, the maximal bound `p*`
      rw [not_le] at hI
      refine ((measure_mono ?_).trans (crossing_sqrt hξm hξ hξind hb hs)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      · rintro ω ⟨n, hn, hns, hle⟩
        refine ⟨n, hn, hns, hle.trans ?_⟩
        have h1 : 0 ≤ γ * n := by positivity
        linarith [mul_le_mul_of_nonneg_right (hG n hn) (Real.sqrt_nonneg (n : ℝ))]
      · have h1 : s * Δ ^ 2 ≤ 32 * b ^ 2 := by
          have h2 : (√(s : ℝ) * (Δ / 4)) ^ 2 ≤ G s ^ 2 := by gcongr
          rw [mul_pow, Real.sq_sqrt hs0.le] at h2
          linarith
        have h3 : p ≤ D := by
          rw [hD, le_div_iff₀ (by positivity), mul_comm]
          gcongr
        change p ≤ _
        linarith [measureReal_nonneg (μ := P) (s := E)]
  · have htail : gaussianReal 0 1 (Set.Ioi (√(s : ℝ) * (Δ / 2) - 0)) =
        ENNReal.ofReal (cdf (gaussianReal 0 1) (-(√(s : ℝ) * (Δ / 2) - 0))) := by
      rw [← ofReal_measureReal (measure_ne_top _ _),
        TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
      simp
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_indicator_const measurableSet_Ioi, one_mul, htail,
      ← ENNReal.ofReal_add (by positivity) (ProbabilityTheory.cdf_nonneg _ _), add_right_comm]

end Failure

/-- [INC-P009, proof of Theorem `thm:anytime-upper`(i), Step 1] The normal terms at the raised
boundary of a level `ℓ > 0`: `∑_{s < T} Φ̄(√s Δ - B(ℓ, s)) ≤ (ℓ + 5.2) (2 / Δ²)`. -/
lemma sum_cdf_raised_le {ϑ ℓ Δ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1) (hℓ : 0 < ℓ) (hΔ : 0 < Δ) (T : ℕ) :
    ∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1)
        (-(√(s : ℝ) * Δ - √(2 * (ℓ + ϑ * Real.posLog (ℓ / s))))) ≤ (ℓ + 5.2) * (2 / Δ ^ 2) := by
  obtain ⟨hsum, hle⟩ := normal_raised hϑ hϑ₁ hℓ hΔ
  have h1 : ∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1)
      (-(√(s : ℝ) * Δ - √(2 * (ℓ + ϑ * Real.posLog (ℓ / s))))) ≤
      ∑' s : ℕ, cdf (gaussianReal 0 1)
        (-(√((s : ℝ) + 1) * Δ - √(2 * (ℓ + ϑ * Real.posLog (ℓ / ((s : ℝ) + 1)))))) := by
    rw [sum_Ico_eq_sum_range]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
      (hsum.sum_le_tsum (range (T - 1)) fun _ _ ↦ ProbabilityTheory.cdf_nonneg _ _)
    push_cast
    rw [add_comm (1 : ℝ)]
  refine h1.trans ?_
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  linarith

/-- For a sub-optimal arm, `𝒦_inf (N - 1) ≤ X` gives `N ≤ X / 𝒦_inf + 1`. -/
private lemma le_div_kinf_add_one {α : Type*} [Finite α] {θ : α → ℝ} {a : α} (ha : θ a < ⨆ k, θ k)
    {N X : ℝ} (h : (StochasticBandits.expFamilyKinf (gaussianReal 0 1) θ a).toReal * (N - 1) ≤ X) :
    N ≤ X / (StochasticBandits.expFamilyKinf (gaussianReal 0 1) θ a).toReal + 1 := by
  have : 0 < (⨆ k, θ k) - θ a := sub_pos.2 ha
  rw [← sub_le_iff_le_add, le_div_iff₀ (by
    rw [StochasticBandits.expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity)]
    positivity), mul_comm]
  exact h

/-- [INC-P009, Theorem `thm:anytime-upper`(i)] `UCB-R` with `ϑ ∈ (0, 1]`, `κ ≥ 0` and
`ℓ_min ∈ [ϑ, 2]`: there is `C_R`, depending on these parameters only, such that for every Gaussian
instance, every sub-optimal arm `a` and every `t ≥ 3`,
`𝒦_inf (E N_a(t) - 1) ≤ log t - (1/2) log log t + C_R`; and the learner is in `𝒰_{-1/2}^any`. The
hypotheses `κ ≥ 0` and `ℓ_min ≤ 2` are not used. -/
@[nolint unusedArguments]
theorem anytime_upper_ucbR {ϑ : ℝ} (hϑ : 0 < ϑ) (hϑ₁ : ϑ ≤ 1)
    {κ : ℝ} (_hκ : 0 ≤ κ) {ℓmin : ℝ} (hℓmin : ℓmin ∈ Set.Icc ϑ 2) :
    ∃ CR : ℝ, ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.gaussianIndex
            (Incognita.StochasticBandits.raisedLevel (1 / 2) κ ℓmin ϑ)) →
      (∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k → ∀ t : ℕ, 3 ≤ t →
        (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
            a).toReal *
            (∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit
                (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                  θ))) - 1) ≤
          Real.log t - 1 / 2 * Real.log (Real.log t) + CR) ∧
      alg ∈ Incognita.StochasticBandits.uniformClassAnytime (ProbabilityTheory.gaussianReal 0 1)
        Set.univ (-1 / 2) := by
  have hℓmin0 : 0 < ℓmin := hϑ.trans_le hℓmin.1
  set ℓ : ℕ → ℝ := StochasticBandits.anytimeLevel (1 / 2) κ ℓmin
  have hℓ0 : ∀ t, 0 < ℓ t := fun t ↦ hℓmin0.trans_le (le_max_left _ _)
  have hb0 : ∀ t, 0 < √(2 * ℓ t) := fun t ↦ Real.sqrt_pos.2 (by linarith [hℓ0 t])
  have hb2 : ∀ t, √(2 * ℓ t) ^ 2 = 2 * ℓ t := fun t ↦ Real.sq_sqrt (by linarith [hℓ0 t])
  let Ψ₂neg : ℝ → ℝ := fun x ↦ ∫ z, max (z - x) 0 ^ 2 ∂gaussianReal 0 1
  let pstar : ℝ → ℕ → ℝ := fun x m ↦
    ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
      cdf (gaussianReal 0 1) (-(x / √(1 + (η : ℝ))))
  have hΨ0 : ∀ x, 0 ≤ Ψ₂neg x := fun x ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hp0 : ∀ x m, 0 ≤ pstar x m := fun x m ↦ pstar_nonneg x m
  -- a random walk with `𝒩(0, 1)` steps: the coordinates of the product measure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ x i
  have hξm : ∀ i, Measurable (ξ i) := fun i ↦ measurable_pi_apply i
  have hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P := fun i ↦
    ⟨(hξm i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hξind : iIndepFun ξ P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  -- the constants of the regions I and III and of the final failure
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    exists_sum_raised_crossing_le hξm hξ hξind (κ := κ) (ℓmin := ℓmin) hϑ hϑ₁
  set f : ℕ → ℝ := fun s ↦ (8 * √(2 * ℓ s) ^ 2 + 1.34) * pstar √(2 * ℓ s) s / s with hf
  have hfsum : Summable f :=
    summable_pstar_anytimeLevel (κ := κ) (ℓmin := ℓmin) (by norm_num) (by norm_num)
  have hf0 : ∀ s, 0 ≤ f s := fun s ↦ by have := hp0 √(2 * ℓ s) s; positivity
  obtain ⟨C₂, hC₂⟩ : BddAbove (Set.range fun T : ℕ ↦ 2 * T * Ψ₂neg √(2 * ℓ T) +
      2 * (2 * (√(2 * ℓ T) ^ 2 + 1) * pstar √(2 * ℓ T) (T - 1))) := by
    refine IsBoundedUnder.bddAbove_range ⟨10 * Real.exp κ + 2 * (480 * Real.exp κ), ?_⟩
    rw [eventually_map]
    filter_upwards [eventually_final_failure_le (κ := κ) (ℓmin := ℓmin)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)] with T ⟨h1, h2⟩
    exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 zero_le_two)
  set CR := max ℓmin (-κ) + 5.2 + (C₁ / 2 + 2 + 2 * ∑' s, f s) + C₂ with hCR
  refine ⟨CR, fun α _ _ _ _ _ alg halg ↦ (and_iff_left_of_imp fun hmain ↦ ⟨CR, 3, le_rfl,
    fun t ht θ _ _ a ha ↦ (le_div_kinf_add_one ha (hmain θ a ha t ht)).trans_eq ?_⟩).2 ?_⟩
  swap
  · congr 2
    ring
  · intro θ a ha T hT
    obtain ⟨⟨-, -, hGG⟩, -, hdec⟩ := decomp_raised hϑ hϑ₁ hℓmin0 hℓmin.1 hξm hξ hξind
      (by omega : 2 ≤ T) alg halg θ a ha
    set Δ := (⨆ k, θ k) - θ a with hΔdef
    have hΔ : 0 < Δ := sub_pos.2 ha
    set G : ℕ → ℕ → ℝ := fun t n ↦
      √(2 * StochasticBandits.raisedLevel (1 / 2) κ ℓmin ϑ t n) with hG
    have hGmem : ∀ t n : ℕ, 1 ≤ n → √(2 * ℓ t) ≤ G t n ∧ G t n ^ 2 ≤ 4 * ℓ t := fun t n hn ↦
      raisedBoundary_sq_mem hϑ.le hϑ₁ (hℓ0 t).le hn
    have hG0 : ∀ t n, 0 ≤ G t n := fun t n ↦ Real.sqrt_nonneg _
    -- the anytime failures
    have hany : ∑ s ∈ Ico 1 T, ∫⁻ z, (Set.Iio (√(s : ℝ) * Δ - G T s)).indicator (fun z ↦
          P {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ s ∧ ∑ i ∈ range n, ξ i ω ≤
            -(Δ - (z + G s s) / √(s : ℝ)) * n - G s n * √(n : ℝ)}) z ∂gaussianReal 0 1 ≤
        ENNReal.ofReal ((C₁ + 4 + 4 * ∑' s, f s) / Δ ^ 2) := by
      refine (sum_le_sum fun s hs ↦ lintegral_raised_anytime_failure_le hξm hξ hξind (hb0 s) hΔ
        (fun n hn ↦ (hGmem s n hn).1) (mem_Ico.1 hs).1
        ((hGmem s s (mem_Ico.1 hs).1).2.trans_eq (by rw [hb2]; ring))
        (hGG s (mem_Ico.1 hs).1 (by have := (mem_Ico.1 hs).2; omega))).trans ?_
      have hℓp : ∀ s, 0 ≤ 32 * √(2 * ℓ s) ^ 2 * pstar √(2 * ℓ s) s / (s * Δ ^ 2) := fun s ↦ by
        have := hp0 √(2 * ℓ s) s; positivity
      rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ add_nonneg
        (add_nonneg measureReal_nonneg (ProbabilityTheory.cdf_nonneg _ _)) (hℓp s)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sum_add_distrib, sum_add_distrib]
      have h1 := hC₁ Δ hΔ T
      have h2 := sum_cdf_normal_le 0 (half_pos hΔ) T
      have h3 : ∑ s ∈ Ico 1 T, 32 * √(2 * ℓ s) ^ 2 * pstar √(2 * ℓ s) s / (s * Δ ^ 2) ≤
          4 / Δ ^ 2 * ∑' s, f s := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hfsum.sum_le_tsum (Ico 1 T) fun s _ ↦ hf0 s)
          (by positivity))
        rw [mul_sum]
        refine sum_le_sum fun s _ ↦ ?_
        have hp := hp0 √(2 * ℓ s) s
        simp only [hf, hb2]
        generalize pstar √(2 * ℓ s) s = q at hp ⊢
        calc _ = 4 / Δ ^ 2 * (8 * (2 * ℓ s) * q / s) := by field_simp; ring
          _ ≤ _ := by gcongr; norm_num
      calc _ ≤ C₁ / Δ ^ 2 + (0 ^ 2 + 1) / (Δ / 2) ^ 2 + 4 / Δ ^ 2 * ∑' s, f s :=
            add_le_add (add_le_add h1 h2) h3
        _ = _ := by field_simp; ring
    -- the final failures
    have hG1 : ∀ n, 1 ≤ n → G T n ≤ √(4 * ℓ T) := fun n hn ↦
      Real.le_sqrt_of_sq_le (hGmem T n hn).2
    have hfail := sum_lintegral_final_failure_le_of_le hξm hξ hξind (hb0 T) hΔ (G := G T)
      (fun n hn ↦ (hGmem T n hn).1) hG1 (by omega : 2 ≤ T)
    rw [Real.sq_sqrt (by linarith [hℓ0 T])] at hfail
    set F : ℝ := (4 * T * Ψ₂neg √(2 * ℓ T) +
      4 * (4 * ℓ T + 1) * pstar √(2 * ℓ T) (T - 1)) / Δ ^ 2 with hF
    have hF0 : 0 ≤ F := by
      have := hΨ0 √(2 * ℓ T); have := hp0 √(2 * ℓ T) (T - 1); have := hℓ0 T; positivity
    set A : ℝ := (C₁ + 4 + 4 * ∑' s, f s) / Δ ^ 2 with hA
    have hA0 : 0 ≤ A := by have : 0 ≤ ∑' s, f s := tsum_nonneg hf0; positivity
    have hN0 : 0 ≤ (ℓ T + 5.2) * (2 / Δ ^ 2) := by have := hℓ0 T; positivity
    have hmeas : ∀ s : ℕ, Measurable fun z : ℝ ↦
        P {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ s ∧ ∑ i ∈ range n, ξ i ω ≤
          -(Δ - (z + G s s) / √(s : ℝ)) * n - G s n * √(n : ℝ)} := fun s ↦ by
      refine Monotone.measurable fun z z' hzz' ↦ measure_mono ?_
      rintro ω ⟨n, hn, hnm, hle⟩
      refine ⟨n, hn, hnm, hle.trans ?_⟩
      gcongr
    have hbound : ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit
          (StochasticBandits.expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
        ENNReal.ofReal ((ℓ T + 5.2) * (2 / Δ ^ 2) + (A + F)) := by
      refine hdec.trans ?_
      rw [sum_add_distrib, ENNReal.ofReal_add hN0 (by positivity), ENNReal.ofReal_add hA0 hF0]
      refine add_le_add ?_ ?_
      · rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ ProbabilityTheory.cdf_nonneg _ _]
        exact ENNReal.ofReal_le_ofReal (sum_cdf_raised_le hϑ hϑ₁ (hℓ0 T) hΔ T)
      · refine le_trans (le_of_eq ?_) (add_le_add hany hfail)
        rw [← sum_add_distrib]
        refine sum_congr rfl fun s _ ↦ ?_
        rw [← lintegral_add_left ((hmeas s).indicator measurableSet_Iio)]
        exact lintegral_congr fun z ↦ congrFun (Set.indicator_add _ _ _) z
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound
    have hlevel := anytimeLevel_le (κ := κ) (ℓmin := ℓmin) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) hT
    have hC₂T := hC₂ ⟨T, rfl⟩
    dsimp only at hC₂T
    rw [hb2] at hC₂T
    have hpT := hp0 √(2 * ℓ T) (T - 1)
    rw [StochasticBandits.expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity), ← hΔdef]
    calc Δ ^ 2 / 2 * _ ≤ Δ ^ 2 / 2 * ((ℓ T + 5.2) * (2 / Δ ^ 2) + (A + F)) :=
          mul_le_mul_of_nonneg_left hreal (by positivity)
      _ = ℓ T + 5.2 + (C₁ / 2 + 2 + 2 * ∑' s, f s) + (2 * T * Ψ₂neg √(2 * ℓ T) +
            2 * (4 * ℓ T + 1) * pstar √(2 * ℓ T) (T - 1)) := by
          rw [hA, hF]
          field_simp
          ring
      _ ≤ _ := by
          rw [hCR]
          nlinarith

/-- [INC-P009, Theorem `thm:main`(iii), upper bound, `𝒜 = ℝ`] `UCB-R` with the default parameters
(`β = 1/2`, `ϑ = 1`, `κ = 0`, `ℓ_min = 1`): there is `C₃` such that for every `K ≥ 2`, every
`θ ∈ ℝ^K`, every sub-optimal arm `a` and every round `t ≥ 3`,
`E_θ[N_a(t)] ≤ (log t - (1/2) log log t + C₃) / 𝒦_inf + 1`. A case of `anytime_upper_ucbR`. -/
theorem ucbR_upper_anytime :
    ∃ C₃ : ℝ, ∀ (α : Type*) [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ alg : Learning.Algorithm Unit α ℝ,
        Incognita.StochasticBandits.IsIndexPolicy alg
          (Incognita.StochasticBandits.gaussianIndex
            (Incognita.StochasticBandits.raisedLevel (1 / 2) 0 1 1)) →
      ∀ t : ℕ, 3 ≤ t → ∀ θ : α → ℝ, ∀ a, θ a < ⨆ k, θ k →
        ∫ ω, (Learning.pullCount Learning.IT.action a t ω : ℝ)
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit
              (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
                θ))) ≤
          (Real.log t - 1 / 2 * Real.log (Real.log t) + C₃) /
            (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ
              a).toReal + 1 := by
  obtain ⟨CR, hCR⟩ := anytime_upper_ucbR one_pos le_rfl le_rfl
    (⟨le_rfl, one_le_two⟩ : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2)
  exact ⟨CR, fun α _ _ _ _ _ alg halg t ht θ a ha ↦
    le_div_kinf_add_one ha ((hCR α alg halg).1 θ a ha t ht)⟩

end Incognita.P009
