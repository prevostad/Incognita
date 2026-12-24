/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.Crossing
public import Incognita.P009.NormalRaised
public import Incognita.StochasticBandits.SecondOrderIndices
public import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat
public import Mathlib.Topology.Instances.ENat

/-! # P009, `lem:ma3-normal`(ii): the normal cost of `MA-3`

* `ma3Plateau_pos`, `ma3Level_pos`, `ma3Level_le_of_le` ((M1)), `ma3Level_le_plateau`,
  `ma3Level_le_upper` and `lower_le_ma3Level` ((M2)): the level of `MA-3` is positive,
  non-increasing in the count, and between its envelopes [INC-P009, Appendix `sec:pf-ma3`];
* `ofReal_mul_lintegral_exit_sub_one_le`: for a Gaussian walk `S` and the exit time
  `τ = min {n ≥ 1 : S_n / n + b_n / √n < w}`,
  `(w² / 2) (E τ - 1) ≤ (w² / 2) ∑_{n ≥ 1} Φ̄(w √n - b_n)`;
* `ma3_normal_sum_le`: the sum of tails, times `w² / 2`, is at most `Ψ(w)`;
* `ma3_normal_cost`: the frozen statement of [INC-P009, Lemma `lem:ma3-normal`(ii)]. Its three
  bounds, proved in `ma3_normal_sum_le`, are `lem:normal-raised` at `ℓ_T`, `lem:ma3-normal`(i) at
  `z₀ = √(2 log log T)`, and `lem:crossing`(iv) at the boundary value of the count `⌈1 / w²⌉`.
-/

@[expose] public section

open MeasureTheory Real Set Incognita.StochasticBandits

open scoped ENNReal NNReal

namespace Incognita.P009

/-! ### The level of `MA-3` -/

section Level

variable {kM cM γ Y₀ y ϑ : ℝ} {K T : ℕ}

/-- The plateau of `MA-3` is positive. -/
lemma ma3Plateau_pos (hcM : 0 ≤ cM) (y : ℝ) (T : ℕ) : 0 < ma3Plateau cM y T :=
  lt_of_lt_of_le (by linarith) (le_max_left _ _)

/-- `log (1 + T / (k_M K n)) ≥ 0`. -/
lemma log_one_add_div_nonneg (hkM : 0 < kM) (K T n : ℕ) :
    0 ≤ log (1 + T / (kM * K * n)) :=
  log_nonneg (le_add_of_nonneg_right (by positivity))

/-- `log (1 + T / (k_M K n))` is non-increasing in the count `n ≥ 1`. -/
lemma log_one_add_div_le_of_le (hkM : 0 < kM) (hK : 1 ≤ K) {n n' : ℕ} (hn : 1 ≤ n)
    (hnn : n ≤ n') : log (1 + T / (kM * K * n')) ≤ log (1 + T / (kM * K * n)) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnn' : (n : ℝ) ≤ n' := by exact_mod_cast hnn
  exact log_le_log (by positivity) (by gcongr)

/-- (M2), below: `min {ℓ_T, c_M + log (1 + T / (k_M K n))} ≤ Λ_T(n)`. -/
lemma lower_le_ma3Level (hkM : 0 < kM) (hγ : 0 ≤ γ) (hY₀ : 0 ≤ Y₀) (hϑ : 0 ≤ ϑ) (n : ℕ) :
    min (ma3Plateau cM y T) (cM + log (1 + T / (kM * K * n))) ≤
      ma3Level kM cM γ Y₀ y ϑ K T n := by
  have hL := log_one_add_div_nonneg hkM K T n
  exact min_le_min (le_add_of_nonneg_right (mul_nonneg hϑ posLog_nonneg))
    (le_add_of_nonneg_right (mul_nonneg hγ
      (log_nonneg (le_add_of_nonneg_right (le_min hL hY₀)))))

/-- The level of `MA-3` is positive at every count `n ≥ 1`. -/
lemma ma3Level_pos (hkM : 0 < kM) (hcM : 0 ≤ cM) (hγ : 0 ≤ γ) (hY₀ : 0 ≤ Y₀) (hϑ : 0 ≤ ϑ)
    (hK : 1 ≤ K) (hT : 1 ≤ T) {n : ℕ} (hn : 1 ≤ n) : 0 < ma3Level kM cM γ Y₀ y ϑ K T n := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  refine lt_of_lt_of_le (lt_min (ma3Plateau_pos hcM y T) ?_)
    (lower_le_ma3Level hkM hγ hY₀ hϑ n)
  have : 0 < log (1 + T / (kM * K * n)) := log_pos (lt_add_of_pos_right _ (by positivity))
  linarith

/-- (M1): the level of `MA-3` is non-increasing in the count `n ≥ 1`. -/
lemma ma3Level_le_of_le (hkM : 0 < kM) (hcM : 0 ≤ cM) (hγ : 0 ≤ γ) (hY₀ : 0 ≤ Y₀) (hϑ : 0 ≤ ϑ)
    (hK : 1 ≤ K) {n n' : ℕ} (hn : 1 ≤ n) (hnn : n ≤ n') :
    ma3Level kM cM γ Y₀ y ϑ K T n' ≤ ma3Level kM cM γ Y₀ y ϑ K T n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnn' : (n : ℝ) ≤ n' := by exact_mod_cast hnn
  have hℓ := ma3Plateau_pos hcM y T
  have hL := log_one_add_div_le_of_le (T := T) hkM hK hn hnn
  have hL0 := log_one_add_div_nonneg hkM K T n'
  refine min_le_min ?_ ?_
  · have h : log⁺ (ma3Plateau cM y T / n') ≤ log⁺ (ma3Plateau cM y T / n) :=
      posLog_le_posLog (by have := div_nonneg hℓ.le (hn0.le.trans hnn'); linarith)
        (div_le_div_of_nonneg_left hℓ.le hn0 hnn')
    have := mul_le_mul_of_nonneg_left h hϑ
    linarith
  · have h : log (1 + min (log (1 + T / (kM * K * n'))) Y₀) ≤
        log (1 + min (log (1 + T / (kM * K * n))) Y₀) :=
      log_le_log (by have := le_min hL0 hY₀; linarith)
        (by have := min_le_min_right Y₀ hL; linarith)
    have := mul_le_mul_of_nonneg_left h hγ
    linarith

/-- (M2), above, the plateau: `Λ_T(n) ≤ ℓ_T + log₊(ℓ_T / n)` for `ϑ ≤ 1`. -/
lemma ma3Level_le_plateau (hϑ₁ : ϑ ≤ 1) (n : ℕ) :
    ma3Level kM cM γ Y₀ y ϑ K T n ≤
      ma3Plateau cM y T + 1 * log⁺ (ma3Plateau cM y T / n) := by
  have := mul_le_mul_of_nonneg_right hϑ₁ (posLog_nonneg (x := ma3Plateau cM y T / n))
  exact (min_le_left _ _).trans (by linarith)

/-- (M2), above, the branch: `Λ_T(n) ≤ c_M + γ log (1 + Y₀) + log (1 + T / (k_M K n))`. -/
lemma ma3Level_le_upper (hkM : 0 < kM) (hγ : 0 ≤ γ) (hY₀ : 0 ≤ Y₀) (n : ℕ) :
    ma3Level kM cM γ Y₀ y ϑ K T n ≤
      cM + γ * log (1 + Y₀) + log (1 + T / (kM * K * n)) := by
  have h : log (1 + min (log (1 + T / (kM * K * n))) Y₀) ≤ log (1 + Y₀) :=
    log_le_log (by have := le_min (log_one_add_div_nonneg hkM K T n) hY₀; linarith)
      (by have := min_le_right (log (1 + T / (kM * K * n))) Y₀; linarith)
  have := mul_le_mul_of_nonneg_left h hγ
  exact (min_le_right _ _).trans (by linarith)

end Level

/-! ### The exit time of a Gaussian index -/

section Exit

open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : ℕ → Ω → ℝ}

/-- `P(S_n / n + b / √n ≥ w) = Φ̄(w √n - b)` for a Gaussian walk `S` and `n ≥ 1`. -/
lemma measure_le_index_eq (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hξind : iIndepFun ξ P)
    {n : ℕ} (hn : n ≠ 0) (b w : ℝ) :
    P {ω | w ≤ (∑ i ∈ Finset.range n, ξ i ω) / n + b / √(n : ℝ)} =
      ENNReal.ofReal (cdf (gaussianReal 0 1) (-(w * √(n : ℝ) - b))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs : 0 < √(n : ℝ) := sqrt_pos.2 hn0
  have hs2 : √(n : ℝ) * √(n : ℝ) = n := mul_self_sqrt hn0.le
  have hset : {ω | w ≤ (∑ i ∈ Finset.range n, ξ i ω) / n + b / √(n : ℝ)} =
      {ω | (w * √(n : ℝ) - b) * √(n : ℝ) ≤ ∑ i ∈ Finset.range n, ξ i ω} := by
    ext ω
    simp only [mem_ofPred_eq]
    have h1 : b / √(n : ℝ) = b * √(n : ℝ) / n := by
      rw [div_eq_div_iff hs.ne' hn0.ne', mul_assoc, hs2]
    rw [h1, ← add_div, le_div_iff₀ hn0]
    have h2 : (w * √(n : ℝ) - b) * √(n : ℝ) = w * n - b * √(n : ℝ) := by
      linear_combination w * hs2
    rw [h2, sub_le_iff_le_add]
  have h := (hasLaw_sum_gaussian hξind hξ (Finset.range n)).measureReal_eq
    (p := fun z : ℝ ↦ (w * √(n : ℝ) - b) * √(n : ℝ) ≤ z) measurableSet_Ici
  rw [hset, ← ofReal_measureReal (measure_ne_top _ _), h, Finset.card_range]
  change ENNReal.ofReal ((gaussianReal 0 (n : ℝ≥0)).real (Ici _)) = _
  rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 (by exact_mod_cast hn)]
  congr 2
  simp only [NNReal.coe_natCast]
  rw [div_eq_iff hs.ne']
  ring

/-- The exit time `τ = min {n ≥ 1 : S_n / n + b_n / √n < w}` of a Gaussian index [INC-P009, proof
of Lemma `lem:ma3-normal`(ii), "A sum of tails"]: if `∑_{n ≥ 1} Φ̄(w √n - b_n)` converges,
`(w² / 2) (E τ - 1) ≤ (w² / 2) ∑_{n ≥ 1} Φ̄(w √n - b_n)`. -/
lemma ofReal_mul_lintegral_exit_sub_one_le (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (hξind : iIndepFun ξ P) (b : ℕ → ℝ) (w : ℝ)
    (hsum : Summable fun n : ℕ ↦
      cdf (gaussianReal 0 1) (-(w * √((n + 1 : ℕ) : ℝ) - b (n + 1)))) :
    ENNReal.ofReal (w ^ 2 / 2) * (∫⁻ ω, ((sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | 1 ≤ n ∧
        (∑ i ∈ Finset.range n, ξ i ω) / n + b n / √(n : ℝ) < w}) : ℕ∞) : ℝ≥0∞) ∂P - 1) ≤
      ENNReal.ofReal (w ^ 2 / 2 *
        ∑' n : ℕ, cdf (gaussianReal 0 1) (-(w * √((n + 1 : ℕ) : ℝ) - b (n + 1)))) := by
  set f : ℕ → Ω → ℝ := fun n ω ↦ (∑ i ∈ Finset.range n, ξ i ω) / n + b n / √(n : ℝ)
  have hfm : ∀ n, AEMeasurable (f n) P := fun n ↦
    ((Finset.aemeasurable_fun_sum _ fun i _ ↦ (hξ i).aemeasurable).div_const _).add_const _
  have hτ : AEMeasurable (fun ω ↦ sInf ((fun n : ℕ ↦ (n : ℕ∞)) ''
      {n : ℕ | 1 ≤ n ∧ f n ω < w})) P := by
    have hinf : (fun ω ↦ sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | 1 ≤ n ∧ f n ω < w})) =
        fun ω ↦ ⨅ n : ℕ, (fun x : ℝ ↦ if 1 ≤ n ∧ x < w then (n : ℕ∞) else ⊤) (f n ω) := by
      ext1 ω
      rw [sInf_image]
      refine iInf_congr fun n ↦ ?_
      by_cases h : 1 ≤ n ∧ f n ω < w <;> simp [h]
    rw [hinf]
    have : BorelSpace ℕ∞ := ⟨borel_eq_top_of_countable.symm⟩
    refine AEMeasurable.iInf fun n ↦ Measurable.comp_aemeasurable
      (g := fun x : ℝ ↦ if 1 ≤ n ∧ x < w then (n : ℕ∞) else ⊤) ?_ (hfm n)
    exact Measurable.ite ((MeasurableSet.const _).inter measurableSet_Iio) measurable_const
      measurable_const
  have hle := lintegral_toENNReal_le_add_tsum_measure_compl hτ
    (E := fun n ↦ {ω | f n ω < w}) (T₀ := 1) fun n hn ω hω ↦ sInf_le ⟨n, ⟨hn, hω⟩, rfl⟩
  have hterm : ∀ n : ℕ, P {ω | f (n + 1) ω < w}ᶜ = ENNReal.ofReal
      (cdf (gaussianReal 0 1) (-(w * √((n + 1 : ℕ) : ℝ) - b (n + 1)))) := by
    intro n
    rw [← measure_le_index_eq hξ hξind (Nat.succ_ne_zero n)]
    congr 1
    ext ω
    simp [f]
  simp_rw [hterm] at hle
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ cdf_nonneg _ _) hsum, Nat.cast_one] at hle
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr
  exact tsub_le_iff_left.2 hle

/-- [INC-P009, proof of Lemma `lem:ma3-normal`(ii), "The third term"] For `β` non-increasing on
`s ≥ 1`, `w > 0` and `n₀ = ⌈1 / w²⌉`, `(w² / 2) ∑_{n ≥ 1} Φ̄(w √n - β_n) ≤ 1 + β_{n₀}² / 2`: the
terms `n < n₀` are at most `1`, and `β_n ≤ β_{n₀}` for `n ≥ n₀`. -/
lemma mul_tsum_cdf_le_one_add {β : ℕ → ℝ} (hβmono : ∀ s s', 1 ≤ s → s ≤ s' → β s' ≤ β s) {w : ℝ}
    (hw : 0 < w)
    (hsum : Summable fun n : ℕ ↦
      cdf (gaussianReal 0 1) (-(w * √((n + 1 : ℕ) : ℝ) - β (n + 1)))) :
    w ^ 2 / 2 * ∑' n : ℕ, cdf (gaussianReal 0 1) (-(w * √((n + 1 : ℕ) : ℝ) - β (n + 1))) ≤
      1 + β ⌈1 / w ^ 2⌉₊ ^ 2 / 2 := by
  have hw2 : 0 < w ^ 2 := by positivity
  set n₀ := ⌈1 / w ^ 2⌉₊
  have hn₀ : 1 ≤ n₀ := Nat.ceil_pos.2 (by positivity)
  obtain ⟨hs, hle⟩ := tsum_cdf_sub_mul_sqrt_le_sq_add_one (β n₀) hw
  have hcard : ∑ n ∈ Finset.range (n₀ - 1), (if n < n₀ - 1 then (1 : ℝ) else 0) = n₀ - 1 := by
    rw [Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Finset.mem_range.1 hn)]
    simp [Nat.cast_sub hn₀]
  have hind : HasSum (fun n : ℕ ↦ if n < n₀ - 1 then (1 : ℝ) else 0) ((n₀ : ℝ) - 1) := by
    rw [← hcard]
    exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by simpa using hn
  have hterm : ∀ n : ℕ, cdf (gaussianReal 0 1) (-(w * √((n + 1 : ℕ) : ℝ) - β (n + 1))) ≤
      (if n < n₀ - 1 then (1 : ℝ) else 0) + cdf (gaussianReal 0 1) (β n₀ - w * √((n : ℝ) + 1)) := by
    intro n
    split_ifs with h
    · exact (cdf_le_one _ _).trans (le_add_of_nonneg_right (cdf_nonneg _ _))
    · rw [zero_add]
      refine monotone_cdf _ ?_
      have := hβmono n₀ (n + 1) hn₀ (by omega)
      push_cast
      linarith
  have h1 := (hsum.tsum_le_tsum hterm (hind.summable.add hs)).trans_eq
    (hind.summable.tsum_add hs)
  rw [hind.tsum_eq] at h1
  have h2 : w ^ 2 * ((n₀ : ℝ) - 1) ≤ 1 := by
    have h3 := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / w ^ 2)
    calc w ^ 2 * ((n₀ : ℝ) - 1) ≤ w ^ 2 * (1 / w ^ 2) := by gcongr; linarith
      _ = 1 := by field_simp
  calc _ ≤ w ^ 2 / 2 * ((n₀ - 1) + (β n₀ ^ 2 + 1) / w ^ 2) := by gcongr; linarith
    _ = w ^ 2 * ((n₀ : ℝ) - 1) / 2 + (β n₀ ^ 2 + 1) / 2 := by field_simp
    _ ≤ 1 + β n₀ ^ 2 / 2 := by linarith

end Exit

/-- [INC-P009, proof of Lemma `lem:ma3-normal`(ii)] The sum of tails behind the normal cost of
`MA-3`: with `b_n = √(2 Λ_T(n))`, for `w > 0` the series `∑_{n ≥ 1} Φ̄(w √n - b_n)` converges, and
`w² / 2` times its sum is at most `Ψ(w)`, the minimum of the three bounds of `ma3_normal_cost`. -/
lemma ma3_normal_sum_le {kM cM γ Y₀ y ϑ : ℝ} (hkM : 0 < kM) (hcM : 0 ≤ cM) (hγ : 0 ≤ γ)
    (hY₀ : 0 ≤ Y₀) (hϑ : ϑ ∈ Set.Icc 0 1) {K T : ℕ} (hK1 : 1 ≤ K) (hT : 1 ≤ T) {w : ℝ}
    (hw : 0 < w) :
    let Λ : ℕ → ℝ := fun n ↦ ma3Level kM cM γ Y₀ y ϑ K T n
    let b : ℕ → ℝ := fun n ↦ √(2 * Λ n)
    let Φbar : ℝ → ℝ := fun x ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-x)
    (Summable fun n : ℕ ↦ Φbar (w * √((n + 1 : ℕ) : ℝ) - b (n + 1))) ∧
      w ^ 2 / 2 * ∑' n : ℕ, Φbar (w * √((n + 1 : ℕ) : ℝ) - b (n + 1)) ≤
        min (min (ma3Plateau cM y T + 5.2) (1 / 2 +
          Λ (max {s : ℕ | 1 ≤ s ∧ w * √(s : ℝ) - b s < -√(2 * log (log T))}.ncard 1) +
            Λ 1 * Φbar (√(2 * log (log T)))))
          (1 + (cM + γ * log (1 + Y₀)) + log (1 + T * w ^ 2 / (kM * K))) := by
  intro Λ b Φbar
  set ℓT := ma3Plateau cM y T
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hℓT : 0 < ℓT := ma3Plateau_pos hcM y T
  have hΛ : ∀ n, 1 ≤ n → 0 < Λ n := fun n hn ↦ ma3Level_pos hkM hcM hγ hY₀ hϑ.1 hK1 hT hn
  have hΛmono : ∀ n n', 1 ≤ n → n ≤ n' → Λ n' ≤ Λ n := fun n n' hn hnn ↦
    ma3Level_le_of_le hkM hcM hγ hY₀ hϑ.1 hK1 hn hnn
  have hb : ∀ n, 1 ≤ n → 0 < b n := fun n hn ↦ sqrt_pos.2 (by linarith [hΛ n hn])
  have hbsq : ∀ n, 1 ≤ n → b n ^ 2 = 2 * Λ n := fun n hn ↦ sq_sqrt (by linarith [hΛ n hn])
  have hbmono : ∀ n n', 1 ≤ n → n ≤ n' → b n' ≤ b n := fun n n' hn hnn ↦
    sqrt_le_sqrt (by linarith [hΛmono n n' hn hnn])
  obtain ⟨hsum, -, h2⟩ := normal_cost_level b hb hbmono hw
  refine ⟨hsum, le_min (le_min ?_ ?_) ?_⟩
  · -- the plateau: `lem:normal-raised` at the level `ℓ_T`, with the slope `1 ≥ ϑ`
    obtain ⟨hs, hle⟩ := normal_raised one_pos le_rfl hℓT hw
    refine le_trans ?_ hle
    refine mul_le_mul_of_nonneg_left (hsum.tsum_le_tsum (fun n ↦
      ProbabilityTheory.monotone_cdf _ ?_) hs)
      (by positivity)
    have h : b (n + 1) ≤ √(2 * (ℓT + 1 * log⁺ (ℓT / ((n : ℝ) + 1)))) := by
      refine sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      simpa only [Nat.cast_add, Nat.cast_one] using ma3Level_le_plateau hϑ.2 (n + 1)
    rw [Nat.cast_add, Nat.cast_one, mul_comm w]
    linarith
  · -- the level at the exit count: `lem:ma3-normal`(i)
    refine (h2 _ (sqrt_nonneg (2 * log (log T)))).trans (le_of_eq ?_)
    rw [hbsq _ (le_max_right _ _), hbsq 1 le_rfl]
    ring
  · -- the branch: `lem:crossing`(iv) at the count `⌈1 / w²⌉`
    refine (mul_tsum_cdf_le_one_add hbmono hw hsum).trans ?_
    have hn₀ : 1 ≤ ⌈1 / w ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
    have hn₀' : (0 : ℝ) < ⌈1 / w ^ 2⌉₊ := by exact_mod_cast hn₀
    rw [hbsq _ hn₀]
    have h3 : Λ ⌈1 / w ^ 2⌉₊ ≤ cM + γ * log (1 + Y₀) + log (1 + T / (kM * K * ⌈1 / w ^ 2⌉₊)) :=
      ma3Level_le_upper hkM hγ hY₀ _
    have h4 : (T : ℝ) / (kM * K * ⌈1 / w ^ 2⌉₊) ≤ T * w ^ 2 / (kM * K) := by
      have h5 : 1 ≤ w ^ 2 * ⌈1 / w ^ 2⌉₊ := by
        have := mul_le_mul_of_nonneg_left (Nat.le_ceil (1 / w ^ 2)) (sq_nonneg w)
        rwa [mul_one_div_cancel (by positivity)] at this
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ T * (kM * K) := by positivity
      nlinarith
    have h6 : log (1 + T / (kM * K * ⌈1 / w ^ 2⌉₊)) ≤ log (1 + T * w ^ 2 / (kM * K)) :=
      log_le_log (by positivity) (by linarith)
    linarith

/-- [INC-P009, Lemma `lem:ma3-normal`(ii)] The cost function of `MA-3`: with
`τ(w) = min {n ≥ 1 : S_n / n + b_n / √n < w}`, `b_n = √(2 Λ_T(n))` and
`Ψ(w) = min {ℓ_T + 5.2, 1/2 + Λ_T(max {k̃(w), 1}) + Λ_T(1) Φ̄(√(2 log log T)),
1 + c̄ + log (1 + T w² / (k_M K))}`, for every `w > 0`, `(w²/2) (E τ(w) - 1) ≤ Ψ(w)`, and each of
the three terms of the minimum is non-decreasing in `w`. The hypothesis `e^y < 2 √π` is not used,
and only `K ≥ 1` and `T ≥ 1` are. -/
theorem ma3_normal_cost {kM cM γ Y₀ y ϑ : ℝ} (hkM : 0 < kM)
    (hcM : 0 ≤ cM) (hγ : 0 ≤ γ) (hY₀ : 0 ≤ Y₀) (hϑ : ϑ ∈ Set.Icc 0 1)
    (_hy : Real.exp y < 2 * √Real.pi) {K T : ℕ} (hK : 2 ≤ K) (hT : 3 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) :
    let ℓT := Incognita.StochasticBandits.ma3Plateau cM y T
    let Λ : ℕ → ℝ := fun n ↦ Incognita.StochasticBandits.ma3Level kM cM γ Y₀ y ϑ K T n
    let b : ℕ → ℝ := fun n ↦ √(2 * Λ n)
    let cbar := cM + γ * Real.log (1 + Y₀)
    let Φbar : ℝ → ℝ := fun x ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-x)
    let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, ξ i ω
    let τ : ℝ → Ω → ℕ∞ := fun w ω ↦ sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' {n : ℕ | 1 ≤ n ∧
      S n ω / n + b n / √(n : ℝ) < w})
    let kt : ℝ → ℕ := fun w ↦
      {s : ℕ | 1 ≤ s ∧ w * √(s : ℝ) - b s < -√(2 * Real.log (Real.log T))}.ncard
    let second : ℝ → ℝ := fun w ↦
      1 / 2 + Λ (max (kt w) 1) + Λ 1 * Φbar (√(2 * Real.log (Real.log T)))
    let third : ℝ → ℝ := fun w ↦ 1 + cbar + Real.log (1 + T * w ^ 2 / (kM * K))
    let Ψ : ℝ → ℝ := fun w ↦ min (min (ℓT + 5.2) (second w)) (third w)
    (∀ w : ℝ, 0 < w →
      ENNReal.ofReal (w ^ 2 / 2) * (∫⁻ ω, (τ w ω : ℝ≥0∞) ∂ℙ - 1) ≤ ENNReal.ofReal (Ψ w)) ∧
      MonotoneOn second (Set.Ioi 0) ∧ MonotoneOn third (Set.Ioi 0) := by
  intro ℓT Λ b cbar Φbar S τ kt second third Ψ
  have hK1 : 1 ≤ K := by omega
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hℓT : 0 < ℓT := ma3Plateau_pos hcM y T
  have hΛ : ∀ n, 1 ≤ n → 0 < Λ n := fun n hn ↦
    ma3Level_pos hkM hcM hγ hY₀ hϑ.1 hK1 (by omega) hn
  have hΛmono : ∀ n n', 1 ≤ n → n ≤ n' → Λ n' ≤ Λ n := fun n n' hn hnn ↦
    ma3Level_le_of_le hkM hcM hγ hY₀ hϑ.1 hK1 hn hnn
  have hb : ∀ n, 1 ≤ n → 0 < b n := fun n hn ↦ sqrt_pos.2 (by linarith [hΛ n hn])
  have hbsq : ∀ n, 1 ≤ n → b n ^ 2 = 2 * Λ n := fun n hn ↦ sq_sqrt (by linarith [hΛ n hn])
  have hbmono : ∀ n n', 1 ≤ n → n ≤ n' → b n' ≤ b n := fun n n' hn hnn ↦
    sqrt_le_sqrt (by linarith [hΛmono n n' hn hnn])
  refine ⟨fun w hw ↦ ?_, fun w hw w' hw' hww ↦ ?_, fun w hw w' hw' hww ↦ ?_⟩
  · obtain ⟨hsum, hle⟩ := ma3_normal_sum_le (y := y) hkM hcM hγ hY₀ hϑ hK1
      (by omega : 1 ≤ T) hw
    exact (ofReal_mul_lintegral_exit_sub_one_le hξ hξind b w hsum).trans
      (ENNReal.ofReal_le_ofReal hle)
  · -- the exit count `k̃` is non-increasing in `w`
    have hkt : kt w' ≤ kt w := by
      rcases Nat.eq_zero_or_pos (kt w') with h | h
      · rw [h]; exact Nat.zero_le _
      · have h1 := (le_ncard_iff_sub_lt hbmono hw' _ h).1 le_rfl
        refine (le_ncard_iff_sub_lt hbmono hw _ h).2 (lt_of_le_of_lt ?_ h1)
        have := mul_le_mul_of_nonneg_right hww (sqrt_nonneg (kt w' : ℝ))
        linarith
    have := hΛmono _ _ (le_max_right (kt w') 1) (max_le_max_right 1 hkt)
    simp only [second]
    linarith
  · have hw0 : (0 : ℝ) < w := hw
    have h : log (1 + T * w ^ 2 / (kM * K)) ≤ log (1 + T * w' ^ 2 / (kM * K)) :=
      log_le_log (by positivity) (by gcongr)
    simp only [third]
    linarith

end Incognita.P009
