/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.KurtosisDual

/-! # P005, `lem:lambda`: the dual set

Proof of the frozen statement `Incognita.Statements.P005.dual_set_structure` ([INC-P005, Lemma
`lem:lambda`]). Write `b = κ (κ - 1)`, so that `φ_κ(±√κ) = -b` (`kurtQuartic_sqrt`).

* (a) `Λ` is an intersection of closed half-planes (`isClosed_kurtDualSet`), convex because `h_λ(y)`
  is affine in `λ` (`convex_kurtDualSet`); evaluating `h_λ` at `±√κ` bounds it
  (`kurtDualSet_subset_Icc`).
* (b) For `0 ≤ λ₂ ≤ 1/b`, `h_λ(±y) ≥ 0` for `y > 0` is `∓λ₁ ≤ (1 + λ₂ φ_κ(y))/y` (`φ_κ` is even),
  and `h_λ(0) = 1 + λ₂ κ > 0` (`kurtDualSet_eq`); `L` is an infimum of affine functions of `λ₂`
  (`concaveOn_kurtDualHalfWidth`). The paper gets the positivity of `L` from a limit at `0` and
  at `∞`, and the interior from the continuity of the concave `L`; here an explicit bound
  `min ((1 - λ₂ b)/(2κ + 1)) (λ₂/4) ≤ L(λ₂)` (`min_le_kurtDualHalfWidth`) gives both, the second
  through an explicit open box inside `Λ`.
* (c) For `λ ∈ int Λ`, `(λ₁, λ₂ - r/2) ∈ Λ` gives `λ₂ > 0`. The paper proves `h_λ > 0` by moving
  `λ` along `-γ(y₀)` at a zero `y₀`, then takes the minimum of the coercive `h_λ`; here
  `(1 + δ) λ ∈ Λ` for a small `δ > 0` gives directly `h_λ = (δ + h_{(1+δ)λ}) / (1 + δ) ≥ δ/(1 + δ)`
  (`le_kurtDualIntegrand_of_mem_interior`).
* (d) `h_λ(y) ≤ 1 + |y| + (y⁴ + κ)/b ≤ (2 + (1 + κ)/b)(1 + y⁴)`.
-/

@[expose] public section

open Set

namespace Incognita.P005

open Incognita.StochasticBandits

/-- `φ_κ` is even. -/
lemma kurtQuartic_neg (κ y : ℝ) : kurtQuartic κ (-y) = kurtQuartic κ y := by
  unfold kurtQuartic
  ring

/-- `φ_κ(√κ) = -κ (κ - 1)`, the minimum of `φ_κ`. -/
lemma kurtQuartic_sqrt {κ : ℝ} (hκ : 0 ≤ κ) : kurtQuartic κ √κ = -(κ * (κ - 1)) := by
  rw [kurtQuartic_eq, Real.sq_sqrt hκ]
  ring

/-- For `0 ≤ λ₂ ≤ 1/(κ (κ - 1))`, `1 + λ₂ φ_κ(y) = (1 - λ₂ κ (κ - 1)) + λ₂ (y² - κ)² ≥ 0`. -/
lemma one_add_mul_kurtQuartic_nonneg {κ t : ℝ} (hκ : 1 < κ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1 / (κ * (κ - 1))) (y : ℝ) : 0 ≤ 1 + t * kurtQuartic κ y := by
  have hb : 0 < κ * (κ - 1) := mul_pos (by linarith) (by linarith)
  have htb : t * (κ * (κ - 1)) ≤ 1 := (le_div_iff₀ hb).1 ht1
  rw [kurtQuartic_eq]
  nlinarith [mul_nonneg ht0 (sq_nonneg (y ^ 2 - κ))]

/-- For `0 ≤ λ₂ ≤ 1/(κ (κ - 1))`, the function `y ↦ (1 + λ₂ φ_κ(y))/y` is bounded below by `0` on
`(0, ∞)`, so that `L(λ₂)` is the paper's infimum. -/
lemma bddBelow_kurtDualHalfWidth {κ t : ℝ} (hκ : 1 < κ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1 / (κ * (κ - 1))) :
    BddBelow (range fun y : Ioi (0 : ℝ) ↦ (1 + t * kurtQuartic κ y) / y) :=
  ⟨0, by
    rintro _ ⟨y, rfl⟩
    exact div_nonneg (one_add_mul_kurtQuartic_nonneg hκ ht0 ht1 y) (le_of_lt y.property)⟩

/-- For `0 ≤ λ₂ ≤ 1/(κ (κ - 1))` and `y > 0`, `L(λ₂) ≤ (1 + λ₂ φ_κ(y))/y`. -/
lemma kurtDualHalfWidth_le {κ t : ℝ} (hκ : 1 < κ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1 / (κ * (κ - 1))) {y : ℝ} (hy : 0 < y) :
    kurtDualHalfWidth κ t ≤ (1 + t * kurtQuartic κ y) / y :=
  ciInf_le (bddBelow_kurtDualHalfWidth hκ ht0 ht1) (⟨y, hy⟩ : Ioi (0 : ℝ))

/-- The **explicit lower bound** on the half-width: for `0 ≤ λ₂ ≤ 1/b`, `b = κ (κ - 1)`,
`min ((1 - λ₂ b)/(2κ + 1)) (λ₂/4) ≤ L(λ₂)`: below `y = 2κ + 1` the numerator is at least `1 - λ₂ b`,
above it `(y² - κ)² ≥ y⁴/4 ≥ y/4`. -/
lemma min_le_kurtDualHalfWidth {κ t : ℝ} (hκ : 1 < κ) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1 / (κ * (κ - 1))) :
    min ((1 - t * (κ * (κ - 1))) / (2 * κ + 1)) (t / 4) ≤ kurtDualHalfWidth κ t := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  have hb : 0 < κ * (κ - 1) := mul_pos (by linarith) (by linarith)
  have htb : t * (κ * (κ - 1)) ≤ 1 := (le_div_iff₀ hb).1 ht1
  refine le_ciInf fun ⟨y, hy⟩ ↦ ?_
  have hy : 0 < y := hy
  have hsq : 0 ≤ t * (y ^ 2 - κ) ^ 2 := mul_nonneg ht0 (sq_nonneg _)
  have hnum : 1 + t * kurtQuartic κ y = (1 - t * (κ * (κ - 1))) + t * (y ^ 2 - κ) ^ 2 := by
    rw [kurtQuartic_eq]
    ring
  simp only [hnum]
  rcases le_or_gt y (2 * κ + 1) with hyM | hyM
  · refine (min_le_left _ _).trans ?_
    calc (1 - t * (κ * (κ - 1))) / (2 * κ + 1) ≤ (1 - t * (κ * (κ - 1))) / y :=
          div_le_div_of_nonneg_left (by linarith) hy hyM
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hy.le
  · refine (min_le_right _ _).trans ?_
    rw [le_div_iff₀ hy]
    -- `y² - κ ≥ y²/2 ≥ 0` and `y ≥ 1`, so `(y² - κ)² ≥ y⁴/4 ≥ y/4`
    have h1 : 1 ≤ y := by linarith
    have h2 : y ^ 2 / 2 ≤ y ^ 2 - κ := by nlinarith
    have h3 : y / 4 ≤ (y ^ 2 - κ) ^ 2 := by
      have h4 : y ≤ y ^ 4 := by
        have := pow_le_pow_right₀ h1 (show 1 ≤ 4 by norm_num)
        simpa using this
      nlinarith [sq_nonneg (y ^ 2 / 2), mul_le_mul h2 h2 (by positivity) (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left h3 ht0]

/-- `Λ` is the intersection of the closed half-plane `λ₂ ≥ 0` with the closed half-planes
`h_λ(y) ≥ 0`. -/
lemma isClosed_kurtDualSet (κ : ℝ) : IsClosed (kurtDualSet κ) := by
  have : kurtDualSet κ =
      {lam : ℝ × ℝ | 0 ≤ lam.2} ∩ ⋂ y, {lam | 0 ≤ kurtDualIntegrand κ lam y} := by
    ext lam
    simp [kurtDualSet]
  rw [this]
  refine (isClosed_le continuous_const continuous_snd).inter (isClosed_iInter fun y ↦ ?_)
  exact isClosed_le continuous_const (by unfold kurtDualIntegrand; fun_prop)

/-- `Λ` is convex: `h_λ(y)` is affine in `λ`. -/
lemma convex_kurtDualSet (κ : ℝ) : Convex ℝ (kurtDualSet κ) := by
  rintro x ⟨hx0, hx⟩ z ⟨hz0, hz⟩ a c ha hc hac
  refine ⟨by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; positivity, fun y ↦ ?_⟩
  have : kurtDualIntegrand κ (a • x + c • z) y =
      a * kurtDualIntegrand κ x y + c * kurtDualIntegrand κ z y := by
    simp only [kurtDualIntegrand, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    linear_combination (-1 : ℝ) * hac
  rw [this]
  exact add_nonneg (mul_nonneg ha (hx y)) (mul_nonneg hc (hz y))

/-- Evaluating `h_λ` at `±√κ`: `1 ± λ₁ √κ - λ₂ κ (κ - 1) ≥ 0`. -/
lemma kurtDualSet_subset_Icc {κ : ℝ} (hκ : 1 < κ) :
    kurtDualSet κ ⊆ Icc (-(√κ)⁻¹) (√κ)⁻¹ ×ˢ Icc 0 (1 / (κ * (κ - 1))) := by
  rintro lam ⟨h0, hy⟩
  have hs : 0 < √κ := Real.sqrt_pos.2 (by linarith)
  have hb : 0 < κ * (κ - 1) := mul_pos (by linarith) (by linarith)
  have hp := hy √κ
  have hm := hy (-√κ)
  simp only [kurtDualIntegrand, kurtQuartic_neg, kurtQuartic_sqrt (by linarith : 0 ≤ κ)] at hp hm
  have hle : lam.2 * (κ * (κ - 1)) ≤ 1 := by linarith
  refine ⟨⟨?_, ?_⟩, h0, (le_div_iff₀ hb).2 hle⟩
  · rw [neg_le, inv_eq_one_div, le_div_iff₀ hs]
    nlinarith [mul_nonneg h0 hb.le]
  · rw [inv_eq_one_div, le_div_iff₀ hs]
    nlinarith [mul_nonneg h0 hb.le]

/-- [INC-P005, Lemma `lem:lambda`(b), the description of `Λ`] For `κ > 1`,
`Λ = {λ : 0 ≤ λ₂ ≤ 1/(κ (κ - 1)), |λ₁| ≤ L(λ₂)}`. -/
lemma kurtDualSet_eq {κ : ℝ} (hκ : 1 < κ) :
    kurtDualSet κ = {lam : ℝ × ℝ | 0 ≤ lam.2 ∧ lam.2 ≤ 1 / (κ * (κ - 1)) ∧
      |lam.1| ≤ kurtDualHalfWidth κ lam.2} := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  ext lam
  constructor
  · intro hlam
    have h1 := (kurtDualSet_subset_Icc hκ hlam).2.2
    obtain ⟨h0, hy⟩ := hlam
    refine ⟨h0, h1, le_ciInf fun y ↦ ?_⟩
    have hy0 : 0 < (y : ℝ) := y.property
    have hp := hy y
    have hm := hy (-y)
    simp only [kurtDualIntegrand, kurtQuartic_neg] at hp hm
    rw [abs_le]
    constructor
    · rw [neg_le, le_div_iff₀ hy0]
      nlinarith
    · rw [le_div_iff₀ hy0]
      nlinarith
  · rintro ⟨h0, h1, hL⟩
    refine ⟨h0, fun y ↦ ?_⟩
    -- the inequality at `|y| > 0`, from `|λ₁| ≤ L(λ₂)`
    have key : ∀ y : ℝ, 0 < y → |lam.1| * y ≤ 1 + lam.2 * kurtQuartic κ y := fun y hy ↦
      (le_div_iff₀ hy).1 (hL.trans (kurtDualHalfWidth_le hκ h0 h1 hy))
    simp only [kurtDualIntegrand]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have := key (-y) (by linarith)
      rw [kurtQuartic_neg] at this
      nlinarith [neg_abs_le lam.1, le_abs_self lam.1]
    · simp only [mul_zero, add_zero, kurtQuartic]
      nlinarith
    · have := key y hy
      nlinarith [neg_abs_le lam.1, le_abs_self lam.1]

/-- [INC-P005, Lemma `lem:lambda`(b), concavity] `L` is concave on `(0, 1/(κ (κ - 1)))`: an
infimum of the affine functions `λ₂ ↦ (1 + λ₂ φ_κ(y))/y`. -/
lemma concaveOn_kurtDualHalfWidth {κ : ℝ} (hκ : 1 < κ) :
    ConcaveOn ℝ (Ioo 0 (1 / (κ * (κ - 1)))) (kurtDualHalfWidth κ) := by
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  refine ⟨convex_Ioo _ _, fun x hx z hz a c ha hc hac ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_ciInf fun y ↦ ?_
  have hy : 0 < (y : ℝ) := y.property
  have hxL := kurtDualHalfWidth_le hκ hx.1.le hx.2.le hy
  have hzL := kurtDualHalfWidth_le hκ hz.1.le hz.2.le hy
  calc a * kurtDualHalfWidth κ x + c * kurtDualHalfWidth κ z
      ≤ a * ((1 + x * kurtQuartic κ y) / y) + c * ((1 + z * kurtQuartic κ y) / y) := by gcongr
    _ = (1 + (a * x + c * z) * kurtQuartic κ y) / y := by
      field_simp
      linear_combination hac

/-- [INC-P005, Lemma `lem:lambda`(b), positivity] `L > 0` on `(0, 1/(κ (κ - 1)))`. -/
lemma kurtDualHalfWidth_pos {κ t : ℝ} (hκ : 1 < κ) (ht : t ∈ Ioo 0 (1 / (κ * (κ - 1)))) :
    0 < kurtDualHalfWidth κ t := by
  have hb : 0 < κ * (κ - 1) := mul_pos (by linarith) (by linarith)
  have htb : t * (κ * (κ - 1)) < 1 := (lt_div_iff₀ hb).1 ht.2
  refine lt_of_lt_of_le (lt_min ?_ ?_) (min_le_kurtDualHalfWidth hκ ht.1.le ht.2.le)
  · exact div_pos (by linarith) (by linarith)
  · linarith [ht.1]

/-- [INC-P005, Lemma `lem:lambda`(b), the interior] `Λ` contains the open box
`{1/(4b) < λ₂ < 3/(4b), |λ₁| < min (1/(4 (2κ + 1))) (1/(16 b))}`, `b = κ (κ - 1)`, which contains
`(0, 1/(2b))`: the interior of `Λ` is non-empty. -/
lemma interior_kurtDualSet_nonempty {κ : ℝ} (hκ : 1 < κ) :
    (interior (kurtDualSet κ)).Nonempty := by
  set b := κ * (κ - 1) with hb_def
  have hb : 0 < b := mul_pos (by linarith) (by linarith)
  set m := min (1 / (4 * (2 * κ + 1))) (1 / (16 * b)) with hm_def
  have hm : 0 < m := lt_min (by positivity) (by positivity)
  let B : Set (ℝ × ℝ) := {lam | 1 / (4 * b) < lam.2} ∩ {lam | lam.2 < 3 / (4 * b)} ∩
    {lam | |lam.1| < m}
  have hBopen : IsOpen B :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const)).inter
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const)
  have hBsub : B ⊆ kurtDualSet κ := by
    rintro lam ⟨⟨hl, hu⟩, hlm⟩
    have hl : 1 / (4 * b) < lam.2 := hl
    have hu : lam.2 < 3 / (4 * b) := hu
    have hlm : |lam.1| < m := hlm
    have hlb : 1 / 4 < lam.2 * b := by rwa [div_lt_iff₀ (by positivity), mul_comm 4, ← mul_assoc,
      ← div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)] at hl
    have hub : lam.2 * b < 3 / 4 := by rwa [lt_div_iff₀ (by positivity), mul_comm 4, ← mul_assoc,
      ← lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)] at hu
    have h0 : 0 ≤ lam.2 := le_of_lt (lt_trans (by positivity) hl)
    have h1 : lam.2 ≤ 1 / b := by rw [le_div_iff₀ hb]; linarith
    rw [kurtDualSet_eq hκ]
    refine ⟨h0, h1, hlm.le.trans ((min_le_min ?_ ?_).trans (min_le_kurtDualHalfWidth hκ h0 h1))⟩
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
  refine ⟨(0, 1 / (2 * b)), interior_maximal hBsub hBopen ⟨⟨?_, ?_⟩, ?_⟩⟩
  · change 1 / (4 * b) < 1 / (2 * b)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · change 1 / (2 * b) < 3 / (4 * b)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · change |(0 : ℝ)| < m
    simpa using hm

/-- [INC-P005, Lemma `lem:lambda`(c)] For `λ ∈ int Λ`, `λ₂ > 0` and `h_λ ≥ ε` on `ℝ` for some
`ε > 0`: `(λ₁, λ₂ - r/2) ∈ Λ`, and `(1 + δ) λ ∈ Λ` for a small `δ > 0`, so that
`h_λ = (δ + h_{(1+δ)λ}) / (1 + δ) ≥ δ / (1 + δ)`. -/
lemma le_kurtDualIntegrand_of_mem_interior {κ : ℝ} {lam : ℝ × ℝ}
    (hlam : lam ∈ interior (kurtDualSet κ)) :
    0 < lam.2 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℝ, ε ≤ kurtDualIntegrand κ lam y := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hlam)
  refine ⟨?_, ?_⟩
  · have hmem : (lam.1, lam.2 - r / 2) ∈ kurtDualSet κ := hball (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      rw [show lam.2 - r / 2 - lam.2 = -(r / 2) by ring, abs_neg, abs_of_pos (by positivity)]
      exact max_lt hr (by linarith))
    have := hmem.1
    simp only at this
    linarith
  · set δ := r / (2 * (‖lam‖ + 1)) with hδ_def
    have hn : 0 ≤ ‖lam‖ := norm_nonneg _
    have hδ : 0 < δ := by positivity
    have hmem : (1 + δ) • lam ∈ kurtDualSet κ := hball (by
      rw [Metric.mem_ball, dist_eq_norm, show (1 + δ) • lam - lam = δ • lam by module, norm_smul,
        Real.norm_eq_abs, abs_of_pos hδ, hδ_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith)
    refine ⟨δ / (1 + δ), by positivity, fun y ↦ ?_⟩
    have h := hmem.2 y
    simp only [kurtDualIntegrand, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h ⊢
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- [INC-P005, Lemma `lem:lambda`(d)] `h_λ(y)/(1 + y⁴) ≤ 2 + (1 + κ)/(κ (κ - 1))` for `λ ∈ Λ`:
`|λ₁| ≤ 1`, `0 ≤ λ₂ ≤ 1/(κ (κ - 1))` and `φ_κ(y) ≤ y⁴ + κ`. -/
lemma kurtDualIntegrand_div_le {κ : ℝ} (hκ : 1 < κ) {lam : ℝ × ℝ} (hlam : lam ∈ kurtDualSet κ)
    (y : ℝ) :
    kurtDualIntegrand κ lam y / (1 + y ^ 4) ≤ 2 + (1 + κ) / (κ * (κ - 1)) := by
  have hb : 0 < κ * (κ - 1) := mul_pos (by linarith) (by linarith)
  obtain ⟨⟨hl1, hu1⟩, hl2, hu2⟩ := kurtDualSet_subset_Icc hκ hlam
  have hs : (√κ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hκ.le)
  have habs : |lam.1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  -- `λ₁ y ≤ |y| ≤ 1 + y⁴`
  have hy1 : lam.1 * y ≤ 1 + y ^ 4 := by
    have h1 : lam.1 * y ≤ |y| := by
      calc lam.1 * y ≤ |lam.1 * y| := le_abs_self _
        _ = |lam.1| * |y| := abs_mul _ _
        _ ≤ 1 * |y| := by gcongr
        _ = |y| := one_mul _
    nlinarith [sq_nonneg (|y| - 1), sq_nonneg (y ^ 2 - 1), sq_abs y, abs_nonneg y]
  -- `λ₂ φ_κ(y) ≤ (1 + κ)/b · (1 + y⁴)`
  have hy2 : lam.2 * kurtQuartic κ y ≤ (1 + κ) / (κ * (κ - 1)) * (1 + y ^ 4) := by
    have hφ : kurtQuartic κ y ≤ (1 + κ) * (1 + y ^ 4) := by
      unfold kurtQuartic
      nlinarith [sq_nonneg y, pow_nonneg (sq_nonneg y) 2]
    have hφ0 : 0 ≤ (1 + κ) * (1 + y ^ 4) := by positivity
    calc lam.2 * kurtQuartic κ y ≤ lam.2 * ((1 + κ) * (1 + y ^ 4)) :=
          mul_le_mul_of_nonneg_left hφ hl2
      _ ≤ 1 / (κ * (κ - 1)) * ((1 + κ) * (1 + y ^ 4)) := mul_le_mul_of_nonneg_right hu2 hφ0
      _ = (1 + κ) / (κ * (κ - 1)) * (1 + y ^ 4) := by ring
  rw [div_le_iff₀ (by positivity)]
  simp only [kurtDualIntegrand]
  nlinarith [pow_nonneg (sq_nonneg y) 2]

/-- [INC-P005, Lemma `lem:lambda`(a); Lemma `lem:lambda`(b); Lemma `lem:lambda`(c);
Lemma `lem:lambda`(d)] Let `κ > 1`.
(a) `Λ` is closed and convex, and it is contained in the rectangle
`[-κ^{-1/2}, κ^{-1/2}] × [0, 1/(κ(κ - 1))]`; hence it is compact.
(b) `Λ = {(λ₁, λ₂) : 0 ≤ λ₂ ≤ 1/(κ(κ - 1)), |λ₁| ≤ L(λ₂)}`, and `L` is concave and positive on
`(0, 1/(κ(κ - 1)))`; hence `Λ` has non-empty interior.
(c) For every `λ ∈ int Λ`: `λ₂ > 0` and `inf_{y ∈ ℝ} h_λ(y) > 0`.
(d) `C_Λ := sup_{λ ∈ Λ, y ∈ ℝ} h_λ(y)/(1 + y⁴) < ∞`. -/
theorem dual_set_structure {κ : ℝ} (hκ : 1 < κ) :
    (IsClosed (Incognita.StochasticBandits.kurtDualSet κ) ∧
      Convex ℝ (Incognita.StochasticBandits.kurtDualSet κ) ∧
      Incognita.StochasticBandits.kurtDualSet κ ⊆
        Set.Icc (-(√κ)⁻¹) (√κ)⁻¹ ×ˢ Set.Icc 0 (1 / (κ * (κ - 1))) ∧
      IsCompact (Incognita.StochasticBandits.kurtDualSet κ)) ∧
    (Incognita.StochasticBandits.kurtDualSet κ =
        {lam : ℝ × ℝ | 0 ≤ lam.2 ∧ lam.2 ≤ 1 / (κ * (κ - 1)) ∧
          |lam.1| ≤ Incognita.StochasticBandits.kurtDualHalfWidth κ lam.2} ∧
      ConcaveOn ℝ (Set.Ioo 0 (1 / (κ * (κ - 1))))
        (Incognita.StochasticBandits.kurtDualHalfWidth κ) ∧
      (∀ t ∈ Set.Ioo 0 (1 / (κ * (κ - 1))), 0 < Incognita.StochasticBandits.kurtDualHalfWidth κ t) ∧
      (interior (Incognita.StochasticBandits.kurtDualSet κ)).Nonempty) ∧
    (∀ lam ∈ interior (Incognita.StochasticBandits.kurtDualSet κ), 0 < lam.2 ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ y : ℝ, ε ≤ Incognita.StochasticBandits.kurtDualIntegrand κ lam y) ∧
    ∃ C : ℝ, ∀ lam ∈ Incognita.StochasticBandits.kurtDualSet κ, ∀ y : ℝ,
      Incognita.StochasticBandits.kurtDualIntegrand κ lam y / (1 + y ^ 4) ≤ C :=
  ⟨⟨isClosed_kurtDualSet κ, convex_kurtDualSet κ, kurtDualSet_subset_Icc hκ,
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_kurtDualSet κ)
        (kurtDualSet_subset_Icc hκ)⟩,
    ⟨kurtDualSet_eq hκ, concaveOn_kurtDualHalfWidth hκ, fun _ ht ↦ kurtDualHalfWidth_pos hκ ht,
      interior_kurtDualSet_nonempty hκ⟩,
    fun _ hlam ↦ le_kurtDualIntegrand_of_mem_interior hlam,
    ⟨_, fun _ hlam y ↦ kurtDualIntegrand_div_le hκ hlam y⟩⟩

/-- [INC-P005, Proposition `prop:dual`(iii)] Let `κ > 1`. `Λ` is a compact convex subset of
`[-κ^{-1/2}, κ^{-1/2}] × [0, 1/(κ(κ - 1))]` with non-empty interior, and
`Λ = {(λ₁, λ₂) : 0 ≤ λ₂ ≤ 1/(κ(κ - 1)), |λ₁| ≤ L(λ₂)}`: items (a) and (b) of `lem:lambda`
(`dual_set_structure`). -/
theorem dual_set {κ : ℝ} (hκ : 1 < κ) :
    IsCompact (Incognita.StochasticBandits.kurtDualSet κ) ∧
      Convex ℝ (Incognita.StochasticBandits.kurtDualSet κ) ∧
      Incognita.StochasticBandits.kurtDualSet κ ⊆
        Set.Icc (-(√κ)⁻¹) (√κ)⁻¹ ×ˢ Set.Icc 0 (1 / (κ * (κ - 1))) ∧
      (interior (Incognita.StochasticBandits.kurtDualSet κ)).Nonempty ∧
      Incognita.StochasticBandits.kurtDualSet κ =
        {lam : ℝ × ℝ | 0 ≤ lam.2 ∧ lam.2 ≤ 1 / (κ * (κ - 1)) ∧
          |lam.1| ≤ Incognita.StochasticBandits.kurtDualHalfWidth κ lam.2} := by
  obtain ⟨⟨-, hconv, hsub, hcpt⟩, ⟨heq, -, -, hint⟩, -⟩ := dual_set_structure hκ
  exact ⟨hcpt, hconv, hsub, hint, heq⟩

end Incognita.P005
