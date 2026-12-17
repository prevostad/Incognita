/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.Tail
public import Incognita.P005.WeakDuality
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.TightNormed
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-! # P005, `lem:G`(c), `lem:lsc` and `prop:dual`(ii): the normalised class is weakly compact

Proofs of the frozen statements of [INC-P005, Lemma `lem:G`(c)], [INC-P005, Lemma `lem:lsc`] and
[INC-P005, Proposition `prop:dual`(ii)], following the paper's proofs.

* `mixture_mem_normalisedKurtosisLaws`: the three conditions defining `𝒢` are preserved by
  mixtures.
* `isTightMeasureSet_normalisedKurtosisLaws`: `Q([-M, M]ᶜ) ≤ 4 κ² / M⁴` on `𝒢` (`lem:tail`).
* `isClosed_normalisedKurtosisLaws`: `𝒢` is weakly closed. The paper's limits are written as
  closed conditions on bounded continuous functions: `∫ min (φ_κ + κ(κ - 1)) n ≤ κ(κ - 1)` for every
  `n` (monotone convergence then gives `∫ φ_κ ≤ 0` and the fourth moment), and
  `|∫ clip_N| ≤ 4 κ² / N³` for the clipping `clip_N y = max (-N) (min y N)`, which replaces the
  paper's uniform integrability of `y` (`|y - clip_N y| ≤ y⁴ / N³` and `∫ y⁴ ≤ 4 κ²`).
* `normalised_convex_compact` (`lem:G`(c)): Prokhorov's theorem
  (Mathlib's `isCompact_closure_of_isTightMeasureSet`).
* `normalisedKinf_lsc` (`lem:lsc`): `𝒦_𝒢(R)` is the infimum over the compact set `𝒢` of the jointly
  lower semicontinuous `KL` (TauCeti's `lowerSemicontinuous_klDiv_probabilityMeasure`, from the
  Donsker–Varadhan formula); the tube lemma (`IsCompact.eventually_forall_of_forall_eventually`)
  replaces the paper's extraction of subsequences, and the attainment is
  `LowerSemicontinuousOn.exists_isMinOn`.
* `normalised_class` (`prop:dual`(ii)): `lem:G`(a), (c) and `lem:lsc`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-! ### Convexity -/

/-- `φ_κ` is integrable for a law with a finite fourth moment. -/
lemma integrable_kurtQuartic {κ : ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (h4 : Integrable (fun y ↦ y ^ 4) Q) : Integrable (kurtQuartic κ) Q := by
  have h2 : Integrable (fun y : ℝ ↦ y ^ 2) Q := by
    simpa using integrable_sub_pow h4 0 (k := 2) (by norm_num)
  exact (h4.sub (h2.const_mul (2 * κ))).add (integrable_const κ)

/-- [INC-P005, proof of Lemma `lem:G`(c)] `𝒢` is convex: for `Q₁, Q₂ ∈ 𝒢` and `t ∈ [0, 1]`,
`t Q₁ + (1 - t) Q₂ ∈ 𝒢`, since the three conditions defining `𝒢` are preserved by mixtures. -/
lemma mixture_mem_normalisedKurtosisLaws {κ : ℝ} {Q₁ Q₂ : Measure ℝ}
    (h₁ : Q₁ ∈ normalisedKurtosisLaws κ) (h₂ : Q₂ ∈ normalisedKurtosisLaws κ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal t • Q₁ + ENNReal.ofReal (1 - t) • Q₂ ∈ normalisedKurtosisLaws κ := by
  obtain ⟨hp₁, h4₁, hm₁, hφ₁⟩ := h₁
  obtain ⟨hp₂, h4₂, hm₂, hφ₂⟩ := h₂
  obtain ⟨ht0, ht1⟩ := ht
  have hint {f : ℝ → ℝ} (hf₁ : Integrable f Q₁) (hf₂ : Integrable f Q₂) :
      ∫ y, f y ∂(ENNReal.ofReal t • Q₁ + ENNReal.ofReal (1 - t) • Q₂) =
        t * ∫ y, f y ∂Q₁ + (1 - t) * ∫ y, f y ∂Q₂ := by
    rw [integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
      (hf₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]
  have hy {Q : Measure ℝ} [IsProbabilityMeasure Q] (h4 : Integrable (fun y ↦ y ^ 4) Q) :
      Integrable (fun y : ℝ ↦ y) Q := by
    simpa using integrable_sub_pow h4 0 (k := 1) (by norm_num)
  refine ⟨⟨?_⟩, (h4₁.smul_measure ENNReal.ofReal_ne_top).add_measure
    (h4₂.smul_measure ENNReal.ofReal_ne_top), ?_, ?_⟩
  · rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add ht0 (by linarith),
      add_sub_cancel, ENNReal.ofReal_one]
  · rw [hint (hy h4₁) (hy h4₂), hm₁, hm₂]
    ring
  · rw [hint (integrable_kurtQuartic h4₁) (integrable_kurtQuartic h4₂)]
    nlinarith

/-! ### Tightness -/

/-- [INC-P005, proof of Lemma `lem:G`(c)] `𝒢` is tight: `Q([-M, M]ᶜ) ≤ 4 κ² / M⁴` for `Q ∈ 𝒢`
(`lem:tail`). -/
lemma isTightMeasureSet_normalisedKurtosisLaws {κ : ℝ} (hκ : 1 < κ) :
    IsTightMeasureSet (normalisedKurtosisLaws κ) := by
  refine isTightMeasureSet_of_tendsto_measure_compl_closedBall (x := (0 : ℝ)) ?_
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (4 * κ ^ 2 / r ^ 4)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
  exact (normalisedKinf_tail hκ).2 r hr

/-! ### Closedness -/

/-- `R ↦ ∫ f dR` is weakly continuous for a continuous `f` with bounded oscillation. -/
lemma continuous_integral_of_dist_le {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x y, dist (f x) (f y) ≤ C) :
    Continuous fun R : ProbabilityMeasure ℝ ↦ ∫ x, f x ∂(R : Measure ℝ) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ C hC)

/-- `y⁴ ≤ 2 φ_κ(y) + 4 κ²`, the paper's `φ_κ(y) ≥ y⁴/2 - 2κ²`. -/
lemma pow_four_le_kurtQuartic {κ : ℝ} (hκ : 0 ≤ κ) (y : ℝ) :
    y ^ 4 ≤ 2 * kurtQuartic κ y + 4 * κ ^ 2 := by
  unfold kurtQuartic
  nlinarith [sq_nonneg (y ^ 2 - 2 * κ)]

/-- `∫ y⁴ dQ ≤ 4 κ²` when `∫ φ_κ dQ ≤ 0`. -/
lemma integral_pow_four_le {κ : ℝ} (hκ : 0 ≤ κ) {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (h4 : Integrable (fun y ↦ y ^ 4) Q) (hφ : ∫ y, kurtQuartic κ y ∂Q ≤ 0) :
    ∫ y, y ^ 4 ∂Q ≤ 4 * κ ^ 2 := by
  have h := integral_mono (f := fun y ↦ y ^ 4) (g := fun y ↦ 2 * kurtQuartic κ y + 4 * κ ^ 2) h4
    (((integrable_kurtQuartic h4).const_mul 2).add (integrable_const _))
    (pow_four_le_kurtQuartic hκ)
  rw [integral_add ((integrable_kurtQuartic h4).const_mul 2) (integrable_const _),
    integral_const_mul] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
  linarith

/-- `|y - clip_N y| ≤ y⁴ / N³` for `N > 0`, with `clip_N y = max (-N) (min y N)`. -/
lemma abs_sub_clip_le {N : ℝ} (hN : 0 < N) (y : ℝ) :
    |y - max (-N) (min y N)| ≤ y ^ 4 / N ^ 3 := by
  rw [le_div_iff₀ (by positivity)]
  rcases le_total y N with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total (-N) y with h2 | h2
    · rw [max_eq_right h2, sub_self, abs_zero, zero_mul]
      positivity
    · rw [max_eq_left h2, abs_of_nonpos (by linarith)]
      have h3 : N ^ 3 ≤ (-y) ^ 3 := pow_le_pow_left₀ hN.le (by linarith) 3
      have h4 : y ^ 4 = (-y) * (-y) ^ 3 := by ring
      rw [h4]
      nlinarith [pow_pos hN 3]
  · rw [min_eq_right h1, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    have h3 : N ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hN.le h1 3
    have h4 : y ^ 4 = y * y ^ 3 := by ring
    rw [h4]
    nlinarith [pow_pos hN 3]

/-- `|∫ y dQ - ∫ clip_N dQ| ≤ ∫ y⁴ dQ / N³` for a law with a finite fourth moment. -/
lemma abs_integral_sub_integral_clip_le {N : ℝ} (hN : 0 < N) {Q : Measure ℝ}
    [IsProbabilityMeasure Q] (h4 : Integrable (fun y ↦ y ^ 4) Q) :
    |∫ y, y ∂Q - ∫ y, max (-N) (min y N) ∂Q| ≤ (∫ y, y ^ 4 ∂Q) / N ^ 3 := by
  have h1 : Integrable (fun y : ℝ ↦ y) Q := by
    simpa using integrable_sub_pow h4 0 (k := 1) (by norm_num)
  have hc : Integrable (fun y : ℝ ↦ max (-N) (min y N)) Q :=
    Integrable.of_bound (by fun_prop) N (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩)
  rw [← integral_sub h1 hc, ← integral_div]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono (h1.sub hc).abs (h4.div_const _) (abs_sub_clip_le hN))

/-- `min (φ_κ(y) + κ(κ - 1)) n`: continuous, with values in `[0, n]`. -/
lemma continuous_min_kurtQuartic (κ n : ℝ) :
    Continuous fun y ↦ min (kurtQuartic κ y + κ * (κ - 1)) n := by
  unfold kurtQuartic
  fun_prop

/-- `φ_κ(y) + κ(κ - 1) = (y² - κ)² ≥ 0`. -/
lemma kurtQuartic_add_nonneg (κ y : ℝ) : 0 ≤ kurtQuartic κ y + κ * (κ - 1) := by
  rw [kurtQuartic_eq]
  nlinarith [sq_nonneg (y ^ 2 - κ)]

/-- [INC-P005, proof of Lemma `lem:G`(c)] The laws of `𝒢`, as the probability measures satisfying
two families of closed conditions: `∫ min (φ_κ + κ(κ - 1)) n ≤ κ(κ - 1)` for every `n`, and
`|∫ clip_N| ≤ 4 κ² / N³` for every `N ≥ 1`. -/
lemma setOf_mem_normalisedKurtosisLaws_eq {κ : ℝ} (hκ : 1 < κ) :
    {R : ProbabilityMeasure ℝ | (R : Measure ℝ) ∈ normalisedKurtosisLaws κ} =
      {R : ProbabilityMeasure ℝ | ∀ n : ℕ,
        ∫ y, min (kurtQuartic κ y + κ * (κ - 1)) n ∂(R : Measure ℝ) ≤ κ * (κ - 1)} ∩
      {R : ProbabilityMeasure ℝ | ∀ N : ℕ, 0 < N →
        |∫ y, max (-(N : ℝ)) (min y N) ∂(R : Measure ℝ)| ≤ 4 * κ ^ 2 / (N : ℝ) ^ 3} := by
  have hκ0 : 0 ≤ κ := by linarith
  set a := κ * (κ - 1) with ha
  have ha0 : 0 ≤ a := mul_nonneg hκ0 (by linarith)
  set g : ℕ → ℝ → ℝ := fun n y ↦ min (kurtQuartic κ y + a) n with hg
  have hg0 (n : ℕ) (y : ℝ) : 0 ≤ g n y := le_min (kurtQuartic_add_nonneg κ y) (Nat.cast_nonneg n)
  have hgi (n : ℕ) {ν : Measure ℝ} [IsFiniteMeasure ν] : Integrable (g n) ν :=
    Integrable.of_bound (continuous_min_kurtQuartic κ n).aestronglyMeasurable n
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0 n y)]
        exact min_le_right _ _)
  ext R
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨-, h4, hm, hφ⟩
    refine ⟨fun n ↦ ?_, fun N hN ↦ ?_⟩
    · have hφi := (integrable_kurtQuartic (κ := κ) h4).add (integrable_const a)
      calc ∫ y, g n y ∂(R : Measure ℝ) ≤ ∫ y, (kurtQuartic κ y + a) ∂(R : Measure ℝ) :=
            integral_mono (hgi n) hφi fun y ↦ min_le_left _ _
        _ ≤ a := by
            rw [integral_add (integrable_kurtQuartic h4) (integrable_const a)]
            simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
            linarith
    · have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
      have h := abs_integral_sub_integral_clip_le hN' h4
      rw [hm, zero_sub, abs_neg] at h
      exact h.trans (div_le_div_of_nonneg_right (integral_pow_four_le hκ0 h4 hφ) (by positivity))
  · rintro ⟨hφn, hclip⟩
    -- monotone convergence: `∫⁻ (φ_κ + a) ≤ a`
    have hφm : Measurable fun y ↦ kurtQuartic κ y + a := by
      unfold kurtQuartic
      fun_prop
    have hlin : ∫⁻ y, ENNReal.ofReal (kurtQuartic κ y + a) ∂(R : Measure ℝ) ≤ ENNReal.ofReal a := by
      have hmono : Monotone fun n y ↦ ENNReal.ofReal (g n y) := fun n m hnm y ↦
        ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hnm))
      calc ∫⁻ y, ENNReal.ofReal (kurtQuartic κ y + a) ∂(R : Measure ℝ)
          = ∫⁻ y, ⨆ n : ℕ, ENNReal.ofReal (g n y) ∂(R : Measure ℝ) := by
            congr 1
            funext y
            rw [ofReal_eq_iSup_min, max_eq_left (kurtQuartic_add_nonneg κ y)]
        _ = ⨆ n : ℕ, ∫⁻ y, ENNReal.ofReal (g n y) ∂(R : Measure ℝ) :=
            lintegral_iSup (fun n ↦ (continuous_min_kurtQuartic κ n).measurable.ennreal_ofReal)
              hmono
        _ ≤ ENNReal.ofReal a := iSup_le fun n ↦ by
            rw [← ofReal_integral_eq_lintegral_ofReal (hgi n) (.of_forall (hg0 n))]
            exact ENNReal.ofReal_le_ofReal (hφn n)
    have hφa : Integrable (fun y ↦ kurtQuartic κ y + a) (R : Measure ℝ) := by
      refine ⟨hφm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y ↦ kurtQuartic_add_nonneg κ y)]
      exact hlin.trans_lt ENNReal.ofReal_lt_top
    have hφi : Integrable (kurtQuartic κ) (R : Measure ℝ) := by
      refine (hφa.sub (integrable_const a)).congr (.of_forall fun y ↦ ?_)
      simp
    have hφle : ∫ y, kurtQuartic κ y ∂(R : Measure ℝ) ≤ 0 := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
      rw [← ofReal_integral_eq_lintegral_ofReal hφa
        (.of_forall fun y ↦ kurtQuartic_add_nonneg κ y), ENNReal.toReal_ofReal ha0,
        ENNReal.toReal_ofReal (integral_nonneg fun y ↦ kurtQuartic_add_nonneg κ y),
        integral_add hφi (integrable_const a)] at h
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
      linarith
    have h4 : Integrable (fun y ↦ y ^ 4) (R : Measure ℝ) :=
      Integrable.mono' ((hφi.const_mul 2).add (integrable_const (4 * κ ^ 2))) (by fun_prop)
        (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact pow_four_le_kurtQuartic hκ0 y)
    refine ⟨inferInstance, h4, ?_, hφle⟩
    -- the mean: `|∫ y dR| ≤ 8 κ² / N` for every `N ≥ 1`
    have hbound : ∀ᶠ N : ℕ in atTop, |∫ y, y ∂(R : Measure ℝ)| ≤ 8 * κ ^ 2 / N := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
      have hN0 : (0 : ℝ) < N := by linarith
      have h1 := abs_integral_sub_integral_clip_le hN0 h4
      have h2 := hclip N hN
      have h3 := div_le_div_of_nonneg_right (integral_pow_four_le hκ0 h4 hφle)
        (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 3)
      have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := le_self_pow₀ hN' (by norm_num)
      have h5 : 8 * κ ^ 2 / (N : ℝ) ^ 3 ≤ 8 * κ ^ 2 / N :=
        div_le_div_of_nonneg_left (by positivity) hN0 hN3
      calc |∫ y, y ∂(R : Measure ℝ)|
          ≤ |∫ y, y ∂(R : Measure ℝ) - ∫ y, max (-(N : ℝ)) (min y N) ∂(R : Measure ℝ)| +
              |∫ y, max (-(N : ℝ)) (min y N) ∂(R : Measure ℝ)| := by
            linarith [abs_sub_abs_le_abs_sub (∫ y, y ∂(R : Measure ℝ))
              (∫ y, max (-(N : ℝ)) (min y N) ∂(R : Measure ℝ))]
        _ ≤ 4 * κ ^ 2 / (N : ℝ) ^ 3 + 4 * κ ^ 2 / (N : ℝ) ^ 3 := add_le_add (h1.trans h3) h2
        _ = 8 * κ ^ 2 / (N : ℝ) ^ 3 := by ring
        _ ≤ 8 * κ ^ 2 / N := h5
    exact abs_nonpos_iff.1 (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat _) hbound)

/-- [INC-P005, proof of Lemma `lem:G`(c)] `𝒢` is weakly closed. -/
lemma isClosed_normalisedKurtosisLaws {κ : ℝ} (hκ : 1 < κ) :
    IsClosed {R : ProbabilityMeasure ℝ | (R : Measure ℝ) ∈ normalisedKurtosisLaws κ} := by
  rw [setOf_mem_normalisedKurtosisLaws_eq hκ]
  refine IsClosed.inter ?_ ?_
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun n ↦ isClosed_le ?_ continuous_const
    refine continuous_integral_of_dist_le (continuous_min_kurtQuartic κ n) (C := n)
      fun x y ↦ ?_
    have hx := kurtQuartic_add_nonneg κ x
    have hy := kurtQuartic_add_nonneg κ y
    rw [Real.dist_eq, abs_le]
    constructor <;>
      linarith [min_le_right (kurtQuartic κ x + κ * (κ - 1)) n,
        min_le_right (kurtQuartic κ y + κ * (κ - 1)) n, le_min hx (Nat.cast_nonneg (α := ℝ) n),
        le_min hy (Nat.cast_nonneg (α := ℝ) n)]
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun N ↦ isClosed_iInter fun _ ↦ isClosed_le ?_ continuous_const
    refine (continuous_integral_of_dist_le (by fun_prop) (C := 2 * N) fun x y ↦ ?_).abs
    have hN : -(N : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) N]
    rw [Real.dist_eq, abs_le]
    constructor <;>
      linarith [le_max_left (-(N : ℝ)) (min x N), le_max_left (-(N : ℝ)) (min y N),
        max_le hN (min_le_right x (N : ℝ)), max_le hN (min_le_right y (N : ℝ))]

/-- [INC-P005, Lemma `lem:G`(c)] Let `κ > 1`. `𝒢` is convex and weakly compact: convexity is
`mixture_mem_normalisedKurtosisLaws`; `𝒢` is tight (`isTightMeasureSet_normalisedKurtosisLaws`) and
weakly closed (`isClosed_normalisedKurtosisLaws`), so Prokhorov's theorem (Mathlib's
`isCompact_closure_of_isTightMeasureSet`) shows that it is compact. -/
theorem normalised_convex_compact {κ : ℝ} (hκ : 1 < κ) :
    (∀ Q₁ ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ,
      ∀ Q₂ ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal t • Q₁ + ENNReal.ofReal (1 - t) • Q₂ ∈
          Incognita.StochasticBandits.normalisedKurtosisLaws κ) ∧
      IsCompact {R : MeasureTheory.ProbabilityMeasure ℝ |
        (R : MeasureTheory.Measure ℝ) ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ} := by
  refine ⟨fun Q₁ h₁ Q₂ h₂ t ht ↦ mixture_mem_normalisedKurtosisLaws h₁ h₂ ht, ?_⟩
  rw [← (isClosed_normalisedKurtosisLaws hκ).closure_eq]
  refine isCompact_closure_of_isTightMeasureSet
    ((isTightMeasureSet_normalisedKurtosisLaws hκ).subset ?_)
  rintro _ ⟨R, hR, rfl⟩
  exact hR

/-! ### Lower semicontinuity of `𝒦_𝒢` -/

/-- `𝒦_𝒢(R)` is the infimum of `KL(R, Q)` over the probability measures `Q` whose measure lies in
`𝒢`. -/
lemma normalisedKinf_eq_iInf (κ : ℝ) (R : Measure ℝ) :
    normalisedKinf κ R =
      ⨅ Q ∈ {Q : ProbabilityMeasure ℝ | (Q : Measure ℝ) ∈ normalisedKurtosisLaws κ},
        klDiv R (Q : Measure ℝ) := by
  unfold normalisedKinf
  refine le_antisymm (le_iInf₂ fun Q hQ ↦ iInf₂_le (f := fun Q _ ↦ klDiv R Q) (Q : Measure ℝ) hQ)
    (le_iInf₂ fun Q hQ ↦ ?_)
  exact iInf₂_le (f := fun (Q : ProbabilityMeasure ℝ) _ ↦ klDiv R (Q : Measure ℝ)) ⟨Q, hQ.1⟩ hQ

/-- [INC-P005, proof of Lemma `lem:lsc`] `R ↦ 𝒦_𝒢(R)` is weakly lower semicontinuous: if
`a < b < 𝒦_𝒢(R)`, then `b < KL(R, Q)` for every `Q ∈ 𝒢`, so by the joint lower semicontinuity of
`KL` (TauCeti's `lowerSemicontinuous_klDiv_probabilityMeasure`) and the tube lemma over the compact
`𝒢` (`lem:G`(c)), `b < KL(R', Q)` for every `Q ∈ 𝒢` and every `R'` near `R`. -/
lemma lowerSemicontinuous_normalisedKinf {κ : ℝ} (hκ : 1 < κ) :
    LowerSemicontinuous fun R : ProbabilityMeasure ℝ ↦ normalisedKinf κ (R : Measure ℝ) := by
  have hS := (normalised_convex_compact hκ).2
  intro R a ha
  obtain ⟨b, hab, hb⟩ := exists_between ha
  simp only at hb
  rw [normalisedKinf_eq_iInf] at hb
  have hev : ∀ Q ∈ {Q : ProbabilityMeasure ℝ | (Q : Measure ℝ) ∈ normalisedKurtosisLaws κ},
      ∀ᶠ z : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ in 𝓝 (R, Q),
        b < klDiv (z.1 : Measure ℝ) (z.2 : Measure ℝ) := fun Q hQ ↦
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure (R, Q) b
      (hb.trans_le (iInf₂_le Q hQ))
  filter_upwards [hS.eventually_forall_of_forall_eventually
    (P := fun (R' Q : ProbabilityMeasure ℝ) ↦ b < klDiv (R' : Measure ℝ) (Q : Measure ℝ)) hev]
    with R' hR'
  change a < normalisedKinf κ (R' : Measure ℝ)
  rw [normalisedKinf_eq_iInf]
  exact hab.trans_le (le_iInf₂ fun Q hQ ↦ (hR' Q hQ).le)

/-- [INC-P005, proof of Lemma `lem:lsc`] For every law `R`, the infimum defining `𝒦_𝒢(R)` is
attained: `Q ↦ KL(R, Q)` is weakly lower semicontinuous and `𝒢` is compact (`lem:G`(c)) and
nonempty (`twoPoint_mem_normalisedKurtosisLaws`). The paper's hypothesis `𝒦_𝒢(R) < ∞` is not
needed. -/
lemma exists_klDiv_eq_normalisedKinf {κ : ℝ} (hκ : 1 < κ) (R : Measure ℝ)
    [IsProbabilityMeasure R] :
    ∃ Q ∈ normalisedKurtosisLaws κ, klDiv R Q = normalisedKinf κ R := by
  have hS := (normalised_convex_compact hκ).2
  have h2 := twoPoint_mem_normalisedKurtosisLaws hκ.le
  have hne : {Q : ProbabilityMeasure ℝ | (Q : Measure ℝ) ∈ normalisedKurtosisLaws κ}.Nonempty :=
    ⟨⟨_, h2.1⟩, h2⟩
  let R' : ProbabilityMeasure ℝ := ⟨R, inferInstance⟩
  have hlsc : LowerSemicontinuous fun Q : ProbabilityMeasure ℝ ↦ klDiv R (Q : Measure ℝ) :=
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
      (continuous_const.prodMk continuous_id : Continuous fun Q : ProbabilityMeasure ℝ ↦ (R', Q))
  obtain ⟨Q, hQ, hmin⟩ := (hlsc.lowerSemicontinuousOn _).exists_isMinOn hne hS
  refine ⟨Q, hQ, le_antisymm ?_ ?_⟩
  · rw [normalisedKinf_eq_iInf]
    exact le_iInf₂ fun Q' hQ' ↦ isMinOn_iff.1 hmin Q' hQ'
  · rw [normalisedKinf_eq_iInf]
    exact iInf₂_le Q hQ

/-- [INC-P005, Lemma `lem:lsc`] Let `κ > 1`. `𝒦_𝒢 : 𝒫(ℝ) → [0, ∞]` is weakly lower semicontinuous,
and when `𝒦_𝒢(R) < ∞` there is `Q ∈ 𝒢` with `KL(R, Q) = 𝒦_𝒢(R)`
(`lowerSemicontinuous_normalisedKinf`, `exists_klDiv_eq_normalisedKinf`). -/
theorem normalisedKinf_lsc {κ : ℝ} (hκ : 1 < κ) :
    LowerSemicontinuous (fun R : MeasureTheory.ProbabilityMeasure ℝ ↦
        Incognita.StochasticBandits.normalisedKinf κ (R : MeasureTheory.Measure ℝ)) ∧
      ∀ R : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure R →
        Incognita.StochasticBandits.normalisedKinf κ R < ⊤ →
          ∃ Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ,
            InformationTheory.klDiv R Q = Incognita.StochasticBandits.normalisedKinf κ R :=
  ⟨lowerSemicontinuous_normalisedKinf hκ, fun R _ _ ↦ exists_klDiv_eq_normalisedKinf hκ R⟩

/-- [INC-P005, Proposition `prop:dual`(ii)] Let `κ > 1`. `𝒢` is a convex and weakly compact subset
of `𝓗_κ`; `𝒦_𝒢` is weakly lower semicontinuous on the laws, and when `𝒦_𝒢(R) < ∞` the infimum
defining it is attained: `lem:G`(a) (`normalised_moments`), `lem:G`(c)
(`normalised_convex_compact`) and `lem:lsc` (`normalisedKinf_lsc`). -/
theorem normalised_class {κ : ℝ} (hκ : 1 < κ) :
    (∀ Q₁ ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ,
      ∀ Q₂ ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal t • Q₁ + ENNReal.ofReal (1 - t) • Q₂ ∈
          Incognita.StochasticBandits.normalisedKurtosisLaws κ) ∧
      IsCompact {R : MeasureTheory.ProbabilityMeasure ℝ |
        (R : MeasureTheory.Measure ℝ) ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ} ∧
      Incognita.StochasticBandits.normalisedKurtosisLaws κ ⊆
        Incognita.StochasticBandits.kurtosisLaws κ ∧
      LowerSemicontinuous (fun R : MeasureTheory.ProbabilityMeasure ℝ ↦
        Incognita.StochasticBandits.normalisedKinf κ (R : MeasureTheory.Measure ℝ)) ∧
      ∀ R : MeasureTheory.Measure ℝ, MeasureTheory.IsProbabilityMeasure R →
        Incognita.StochasticBandits.normalisedKinf κ R < ⊤ →
          ∃ Q ∈ Incognita.StochasticBandits.normalisedKurtosisLaws κ,
            InformationTheory.klDiv R Q = Incognita.StochasticBandits.normalisedKinf κ R :=
  ⟨(normalised_convex_compact hκ).1, (normalised_convex_compact hκ).2, (normalised_moments hκ).1,
    (normalisedKinf_lsc hκ).1, (normalisedKinf_lsc hκ).2⟩

end Incognita.P005
