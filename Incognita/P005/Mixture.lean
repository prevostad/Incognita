/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.LargestAtom
public import Incognita.P007.KInf

/-! # P005, `prop:kinfty`(ii): mixing with a far atom

Proof of the frozen statement `Incognita.Statements.P005.kinf_le_kinfInfty` ([INC-P005, Proposition
`prop:kinfty`(ii)], which is [INC-P005, Lemma `lem:mixture`]), following the paper's proof: for
`p ∈ (1 - q_κ, 1/2)` and `x` far to the right, `Q_x = (1 - p) P + p δ_x` lies in `𝓗_κ`, has a mean
above `μ`, and `KL(P, Q_x) ≤ log (1/(1 - p))` (P007's `mix_dirac`); then `p ↓ 1 - q_κ`.

The paper's limit of the kurtosis as `x → ∞` is replaced by an explicit threshold: with `D = x - m`,
`κ σ⁴(Q_x) - ∫ (y - m(Q_x))⁴ dQ_x = c₄ D⁴ + c₂ D² + c₁ D + c₀` with
`c₄ = v (v (κ + 3) - 1) > 0`, `v = p (1 - p)` (`mixture_mem_kurtosisLaws`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- The integral against the mixture `(1 - p) P + p δ_x`, `p ∈ [0, 1]`, of a `P`-integrable `f`. -/
lemma integral_mixture_dirac {P : Measure ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℝ)
    {f : ℝ → ℝ} (hf : Integrable f P) :
    ∫ y, f y ∂(ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Measure.dirac x) =
      (1 - p) * ∫ y, f y ∂P + p * f x := by
  have hδ : Integrable f (ENNReal.ofReal p • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure (hf.smul_measure ENNReal.ofReal_ne_top) hδ, integral_smul_measure,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal hp0, smul_eq_mul, smul_eq_mul]

/-- The second and fourth moments of `Z - a`, `Z = X - m(P)`, in terms of the central moments
`σ² = ∫ Z²`, `M₃ = ∫ Z³` and `M₄ = ∫ Z⁴` (the first, `∫ Z`, vanishes). -/
lemma integral_sub_sub_pow {P : Measure ℝ} [IsProbabilityMeasure P]
    (h4 : Integrable (fun x ↦ x ^ 4) P) (a : ℝ) :
    ∫ y, (y - ∫ x, id x ∂P - a) ^ 2 ∂P = ∫ y, (y - ∫ x, id x ∂P) ^ 2 ∂P + a ^ 2 ∧
      ∫ y, (y - ∫ x, id x ∂P - a) ^ 4 ∂P = ∫ y, (y - ∫ x, id x ∂P) ^ 4 ∂P -
        4 * a * ∫ y, (y - ∫ x, id x ∂P) ^ 3 ∂P + 6 * a ^ 2 * ∫ y, (y - ∫ x, id x ∂P) ^ 2 ∂P +
          a ^ 4 := by
  set m := ∫ x, id x ∂P with hm
  have hi : ∀ k ≤ 4, Integrable (fun y ↦ (y - m) ^ k) P := fun k hk ↦ integrable_sub_pow h4 m hk
  have h1 : ∫ y, (y - m) ^ 1 ∂P = 0 := by
    simp only [pow_one]
    have hid : Integrable (fun x : ℝ ↦ x) P :=
      Incognita.P007.integrable_id_of_integrable_pow_four h4
    rw [integral_sub hid (integrable_const m)]
    simp [hm]
  have hc : ∀ (c : ℝ) (k : ℕ), k ≤ 4 → Integrable (fun y ↦ c * (y - m) ^ k) P :=
    fun c k hk ↦ (hi k hk).const_mul c
  constructor
  · have e : (fun y ↦ (y - m - a) ^ 2) =
        fun y ↦ ((y - m) ^ 2 - 2 * a * (y - m) ^ 1) + a ^ 2 := by
      ext y
      ring
    have hA : Integrable (fun y ↦ (y - m) ^ 2 - 2 * a * (y - m) ^ 1) P :=
      (hi 2 (by norm_num)).sub (hc _ 1 (by norm_num))
    rw [e, integral_add hA (integrable_const _), integral_sub (hi 2 (by norm_num))
      (hc _ 1 (by norm_num)), integral_const_mul, h1, integral_const]
    simp
  · have e : (fun y ↦ (y - m - a) ^ 4) = fun y ↦ (((y - m) ^ 4 - 4 * a * (y - m) ^ 3) +
        6 * a ^ 2 * (y - m) ^ 2 - 4 * a ^ 3 * (y - m) ^ 1) + a ^ 4 := by
      ext y
      ring
    have hA : Integrable (fun y ↦ (y - m) ^ 4 - 4 * a * (y - m) ^ 3) P :=
      (hi 4 le_rfl).sub (hc _ 3 (by norm_num))
    have hB : Integrable (fun y ↦ (y - m) ^ 4 - 4 * a * (y - m) ^ 3 +
        6 * a ^ 2 * (y - m) ^ 2) P := hA.add (hc _ 2 (by norm_num))
    have hC : Integrable (fun y ↦ (y - m) ^ 4 - 4 * a * (y - m) ^ 3 +
        6 * a ^ 2 * (y - m) ^ 2 - 4 * a ^ 3 * (y - m) ^ 1) P := hB.sub (hc _ 1 (by norm_num))
    rw [e, integral_add hC (integrable_const _), integral_sub hB (hc _ 1 (by norm_num)),
      integral_add hA (hc _ 2 (by norm_num)), integral_sub (hi 4 le_rfl) (hc _ 3 (by norm_num)),
      integral_const_mul, integral_const_mul, integral_const_mul, h1, integral_const]
    simp

/-- [INC-P005, proof of Lemma `lem:mixture`, Step 2] The algebra of the kurtosis of the mixture:
for `κ`, `p ∈ (0, 1/2]` with `v = p (1 - p)`, `v (κ + 3) > 1` and reals `s`, `M₃`, `M₄`, `a`,
some `D ≥ 1` with `|a| < p D` makes the fourth central moment
`(1 - p) (M₄ - 4 p D M₃ + 6 (p D)² s + (p D)⁴) + p ((1 - p) D)⁴` of the mixture at most `κ`
times the square of its variance `(1 - p) s + v D²`: the difference is
`c₄ D⁴ + c₂ D² + c₁ D + c₀` with `c₄ = v (v (κ + 3) - 1) > 0`, and `D` is taken beyond
`(|c₂| + |c₁| + |c₀|) / c₄`. -/
lemma exists_mixture_fourth_le {κ p s M₃ M₄ a : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (hpk : 1 < p * (1 - p) * (κ + 3)) :
    ∃ D : ℝ, 1 ≤ D ∧ |a| < p * D ∧
      (1 - p) * (M₄ - 4 * (p * D) * M₃ + 6 * (p * D) ^ 2 * s + (p * D) ^ 4) +
          p * ((1 - p) * D) ^ 4 ≤ κ * ((1 - p) * s + p * (1 - p) * D ^ 2) ^ 2 := by
  obtain ⟨v, hv⟩ : ∃ v, v = p * (1 - p) := ⟨_, rfl⟩
  rw [← hv] at hpk ⊢
  have hv0 : 0 < v := by rw [hv]; nlinarith
  obtain ⟨c₄, hc₄⟩ : ∃ c, c = v * (v * (κ + 3) - 1) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = 2 * κ * (1 - p) * s * v - 6 * p ^ 2 * (1 - p) * s := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = 4 * p * (1 - p) * M₃ := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c, c = κ * (1 - p) ^ 2 * s ^ 2 - (1 - p) * M₄ := ⟨_, rfl⟩
  have hc₄0 : 0 < c₄ := by rw [hc₄]; exact mul_pos hv0 (by linarith)
  obtain ⟨B, hB⟩ : ∃ B, B = |c₂| + |c₁| + |c₀| := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have ha0 : 0 ≤ |a| / p := by positivity
  have hBc : 0 ≤ B / c₄ := by positivity
  refine ⟨1 + |a| / p + B / c₄, by linarith, ?_, ?_⟩
  · have : p * (1 + |a| / p + B / c₄) = p + |a| + p * (B / c₄) := by field_simp
    rw [this]
    have : 0 ≤ p * (B / c₄) := by positivity
    linarith
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + |a| / p + B / c₄ := ⟨_, rfl⟩
  rw [← hD]
  have hD1 : 1 ≤ D := by linarith
  have hDD : D ≤ D ^ 2 := by nlinarith
  have hDB : B ≤ c₄ * D ^ 2 := by
    have := (div_le_iff₀ hc₄0).1 ((show B / c₄ ≤ D by linarith).trans hDD)
    linarith
  have e : κ * ((1 - p) * s + v * D ^ 2) ^ 2 -
      ((1 - p) * (M₄ - 4 * (p * D) * M₃ + 6 * (p * D) ^ 2 * s + (p * D) ^ 4) +
        p * ((1 - p) * D) ^ 4) = c₄ * D ^ 4 + c₂ * D ^ 2 + c₁ * D + c₀ := by
    rw [hc₄, hc₂, hc₁, hc₀, hv]
    ring
  have h2 : -(|c₂| * D ^ 2) ≤ c₂ * D ^ 2 := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le c₂) (sq_nonneg D)
    linarith
  have h1 : -(|c₁| * D ^ 2) ≤ c₁ * D := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le c₁) (by linarith : (0 : ℝ) ≤ D)
    have := mul_le_mul_of_nonneg_left hDD (abs_nonneg c₁)
    linarith
  have h0 : -(|c₀| * D ^ 2) ≤ c₀ := by
    have := neg_abs_le c₀
    have : |c₀| ≤ |c₀| * D ^ 2 := le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
    linarith
  have hlow : -(B * D ^ 2) ≤ c₂ * D ^ 2 + c₁ * D + c₀ := by
    rw [hB]
    linarith
  have hpos : 0 ≤ c₄ * D ^ 4 - B * D ^ 2 := by
    have : c₄ * D ^ 4 - B * D ^ 2 = D ^ 2 * (c₄ * D ^ 2 - B) := by ring
    rw [this]
    exact mul_nonneg (sq_nonneg D) (by linarith)
  linarith

/-- The moments of the mixture `Q_D = (1 - p) P + p δ_{m + D}`, `m = m(P)`, `p ∈ [0, 1)`, for a
law `P` with a finite fourth moment: `Q_D` is a probability measure with a finite fourth moment,
its mean is `m + p D`, its variance `(1 - p) σ²(P) + p (1 - p) D²`, and its fourth central moment
`(1 - p) (M₄ - 4 p D M₃ + 6 (p D)² σ²(P) + (p D)⁴) + p ((1 - p) D)⁴`, with
`M_k = ∫ (y - m)^k dP`. -/
lemma mixture_dirac_moments {P : Measure ℝ} [IsProbabilityMeasure P]
    (h4 : Integrable (fun x ↦ x ^ 4) P) {m : ℝ} (hm : m = ∫ x, id x ∂P) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p < 1) (D : ℝ) :
    IsProbabilityMeasure
        (ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Measure.dirac (m + D)) ∧
      Integrable (fun x ↦ x ^ 4)
        (ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Measure.dirac (m + D)) ∧
      ∫ y, id y ∂(ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Measure.dirac (m + D))
        = m + p * D ∧
      variance id (ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Measure.dirac (m + D)) =
        (1 - p) * ∫ y, (y - m) ^ 2 ∂P + p * (1 - p) * D ^ 2 ∧
      centralMoment id 4
        (ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Measure.dirac (m + D)) =
        (1 - p) * (∫ y, (y - m) ^ 4 ∂P - 4 * (p * D) * ∫ y, (y - m) ^ 3 ∂P +
          6 * (p * D) ^ 2 * ∫ y, (y - m) ^ 2 ∂P + (p * D) ^ 4) + p * ((1 - p) * D) ^ 4 := by
  have hmean : ∫ y, id y ∂(ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Measure.dirac (m + D))
      = m + p * D := by
    rw [integral_mixture_dirac hp0 hp1.le _
      (Incognita.P007.integrable_id_of_integrable_pow_four h4), ← hm]
    change (1 - p) * m + p * (m + D) = m + p * D
    ring
  have hprob := (Incognita.P007.mix_dirac (P := P) (m + D) (η := p) hp0 hp1).1
  have hint : Integrable (fun x ↦ x ^ 4)
      (ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Measure.dirac (m + D)) :=
    (h4.smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  obtain ⟨hm2, hm4⟩ := integral_sub_sub_pow h4 (p * D)
  rw [← hm] at hm2 hm4
  have hi : ∀ k ≤ 4, Integrable (fun y ↦ (y - m - p * D) ^ k) P := fun k hk ↦
    (integrable_sub_pow h4 (m + p * D) hk).congr (.of_forall fun y ↦ by ring)
  have e : ∀ k : ℕ, (fun y ↦ (y - (m + p * D)) ^ k) = fun y ↦ (y - m - p * D) ^ k := fun k ↦ by
    ext y
    ring
  refine ⟨hprob, hint, hmean, ?_, ?_⟩
  · rw [variance_eq_integral measurable_id.aemeasurable, hmean]
    change ∫ y, (y - (m + p * D)) ^ 2 ∂_ = _
    rw [e, integral_mixture_dirac hp0 hp1.le _ (hi 2 (by norm_num)), hm2]
    ring
  · simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq]
    rw [show (∫ x, x ∂(ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Measure.dirac (m + D)))
        = m + p * D from hmean]
    rw [e, integral_mixture_dirac hp0 hp1.le _ (hi 4 le_rfl), hm4]
    ring

/-- [INC-P005, proof of Lemma `lem:mixture`, Steps 1–2] Let `κ > 1`, `P` a law with a finite
fourth moment, `μ ∈ ℝ` and `p ∈ (0, 1/2]` with `p (1 - p) (κ + 3) > 1`. Some `x` makes
`Q_x = (1 - p) P + p δ_x` a law of `𝓗_κ` with mean above `μ`: with `D = x - m(P)`, its mean is
`m(P) + p D`, its variance `(1 - p) σ²(P) + p (1 - p) D²`, and its fourth central moment is that of
`exists_mixture_fourth_le` (`mixture_dirac_moments`). -/
lemma exists_mixture_mem_kurtosisLaws {κ : ℝ} {P : Measure ℝ}
    [IsProbabilityMeasure P] (h4 : Integrable (fun x ↦ x ^ 4) P) (μ : ℝ) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) (hpk : 1 < p * (1 - p) * (κ + 3)) :
    ∃ x : ℝ, ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Measure.dirac x ∈ kurtosisLaws κ ∧
      μ < ∫ y, id y ∂(ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Measure.dirac x) := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, id x ∂P := ⟨_, rfl⟩
  have hs0 : 0 ≤ ∫ y, (y - m) ^ 2 ∂P := integral_nonneg fun y ↦ sq_nonneg _
  obtain ⟨D, hD1, hDμ, hD4⟩ := exists_mixture_fourth_le (M₃ := ∫ y, (y - m) ^ 3 ∂P)
    (M₄ := ∫ y, (y - m) ^ 4 ∂P) (a := μ - m) (s := ∫ y, (y - m) ^ 2 ∂P) hp0 hp hpk
  obtain ⟨hprob, hint, hmean, hvar, hc4⟩ := mixture_dirac_moments h4 hm hp0.le (by linarith) D
  refine ⟨m + D, ?_, ?_⟩
  swap
  · rw [hmean]
    linarith [le_abs_self (μ - m)]
  have hvar0 : 0 < (1 - p) * ∫ y, (y - m) ^ 2 ∂P + p * (1 - p) * D ^ 2 := by
    have : 0 ≤ (1 - p) * ∫ y, (y - m) ^ 2 ∂P := mul_nonneg (by linarith) hs0
    have : 0 < p * (1 - p) * D ^ 2 := by
      have : 0 < 1 - p := by linarith
      have : 0 < D := by linarith
      positivity
    linarith
  refine ⟨hprob, hint, hvar ▸ hvar0, ?_⟩
  rw [kurtosis, hc4, hvar, div_le_iff₀ (by positivity)]
  exact hD4

/-- [INC-P005, Proposition `prop:kinfty`(ii)] Let `κ > 1`. For every law `P` with
`∫ x⁴ dP < ∞` and every `μ ∈ ℝ`, `𝒦(P, μ) ≤ 𝒦_∞(κ)`: for `p ∈ (1 - q_κ, 1/2)`,
`𝒦(P, μ) ≤ KL(P, Q_x) ≤ log (1/(1 - p))` (`exists_mixture_mem_kurtosisLaws`, P007's `mix_dirac`),
and `log (1/(1 - p)) → log (1/q_κ)` as `p ↓ 1 - q_κ`. -/
theorem kinf_le_kinfInfty {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P]
    (hP : MeasureTheory.Integrable (fun x ↦ x ^ 4) P) (μ : ℝ) :
    LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ ≤
      ENNReal.ofReal (Incognita.StochasticBandits.kurtKinfInfty κ) := by
  obtain ⟨hk1, hk2⟩ := kurtLargestAtom_mem_Ioo hκ
  have hkq := kurtLargestAtom_mul_one_sub hκ
  have h3 : 0 < κ + 3 := by linarith
  -- for `p ∈ (1 - q_κ, 1/2)`, `𝒦(P, μ) ≤ log (1/(1 - p))`
  have hbound : ∀ p, 1 - kurtLargestAtom κ < p → p < 1 / 2 →
      LMLExplore.Bandits.dInf (kurtosisLaws κ) P μ ≤ ENNReal.ofReal (Real.log (1 / (1 - p))) := by
    intro p hp₀ hp
    have hp0 : 0 < p := by linarith
    have hpk : 1 < p * (1 - p) * (κ + 3) := by
      have h0 : (1 - kurtLargestAtom κ) * (1 - (1 - kurtLargestAtom κ)) * (κ + 3) = 1 := by
        rw [sub_sub_cancel, mul_comm (1 - kurtLargestAtom κ), hkq]
        field_simp
      have : (1 - kurtLargestAtom κ) * (1 - (1 - kurtLargestAtom κ)) < p * (1 - p) := by
        nlinarith
      nlinarith
    obtain ⟨x, hmem, hmean⟩ := exists_mixture_mem_kurtosisLaws hP μ hp0 hp.le hpk
    exact (LMLExplore.Bandits.dInf_le hmem hmean).trans
      (Incognita.P007.mix_dirac (P := P) x hp0.le (by linarith)).2.1
  -- the limit `p ↓ 1 - q_κ`
  have hc : ContinuousAt (fun p : ℝ ↦ ENNReal.ofReal (Real.log (1 / (1 - p))))
      (1 - kurtLargestAtom κ) := by
    refine ENNReal.continuous_ofReal.continuousAt.comp (ContinuousAt.log ?_ ?_)
    · exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by
        rw [sub_sub_cancel]
        linarith)
    · rw [sub_sub_cancel]
      exact one_div_ne_zero (by linarith)
  have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 - kurtLargestAtom κ)))
  rw [sub_sub_cancel] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show 1 - kurtLargestAtom κ < 1 / 2 by linarith)] with p hp
  exact hbound p hp.1 hp.2

/-- [INC-P005, Lemma `lem:mixture`] Let `κ > 1`. For every law `P` with `∫ x⁴ dP < ∞` and every
`μ ∈ ℝ`, `𝒦(P, μ) ≤ 𝒦_∞(κ)`: the same claim as `prop:kinfty`(ii) (`kinf_le_kinfInfty`). -/
theorem kinf_le_far_atom {κ : ℝ} (hκ : 1 < κ)
    (P : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure P]
    (hP : MeasureTheory.Integrable (fun x ↦ x ^ 4) P) (μ : ℝ) :
    LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ ≤
      ENNReal.ofReal (Incognita.StochasticBandits.kurtKinfInfty κ) :=
  kinf_le_kinfInfty hκ P hP μ

end Incognita.P005
