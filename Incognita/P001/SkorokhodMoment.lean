/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.Skorokhod
public import Incognita.ForTauCeti.Probability.BrownianMotion.Quartic

/-! # P001, `lem:skor`(ii): the second moment of the exit time

The bound `E ρ² ≤ (5/3 + 2 √(2/3)) E[W_ρ⁴]` for the exit time `ρ` of a Brownian motion `W` from an
interval `(a, b)` with `ℱ_0`-measurable endpoints `a ≤ 0 ≤ b` [INC-P001, Lemma `lem:skor`(ii)],
hence `E ρ_1² ≤ v̄` for the first stopping time of the embedding (`exists_exit_embedding_moment`).

The paper stops the martingale `W⁴ - 6 t W² + 3 t²` at `ρ ∧ n`, applies Cauchy–Schwarz to
`E[(ρ ∧ n) W²]`, solves the quadratic inequality, and bounds `E[W_{ρ ∧ n}⁴] ≤ E[W_ρ⁴]` by Jensen's
inequality for the closed martingale `W_{· ∧ ρ}`. Here, on `G_n = {|a|, |b| ≤ n}`:

* the quadratic step is the pointwise inequality
  `r² ≤ κ (w⁴ - 6 r w² + 3 r²) + c w⁴` with `κ = (1 + s)/(3 s)`, `c = (1 + s)² = 5/3 + 2 s`,
  `s = √(2/3)` (`sq_le_quartic`: the difference is `(r - (1 + s) w²)² / s`);
* Jensen's step is the chord bound `w⁴ ≤ a⁴ + (w - a)(a + b)(a² + b²)` for `w ∈ [a, b]`, an
  affine function of `w` with `ℱ_0`-measurable coefficients, equal to `w⁴` at `w ∈ {a, b}`; its
  mean is the same at `ρ ∧ n` and at `ρ` by optional sampling of `W` (`integral_mul_exit_eq_zero`).

Then monotone convergence in `n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability

open scoped NNReal ENNReal Topology

namespace Incognita.P001

/-- The quadratic step of the second moment bound: with `s = √(2/3)`,
`r² ≤ (1 + s)/(3 s) (w⁴ - 6 r w² + 3 r²) + (1 + s)² w⁴`, the difference being
`(r - (1 + s) w²)² / s`. -/
lemma sq_le_quartic (r w : ℝ) :
    r ^ 2 ≤ (1 + √(2 / 3)) / (3 * √(2 / 3)) * (w ^ 4 - 6 * r * w ^ 2 + 3 * r ^ 2) +
      (1 + √(2 / 3)) ^ 2 * w ^ 4 := by
  set s := √(2 / 3) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hs2 : s ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have key : (1 + s) / (3 * s) * (w ^ 4 - 6 * r * w ^ 2 + 3 * r ^ 2) + (1 + s) ^ 2 * w ^ 4 -
      r ^ 2 = (r - (1 + s) * w ^ 2) ^ 2 / s := by
    field_simp
    linear_combination (3 * w ^ 4 * (1 + s)) * hs2
  have : 0 ≤ (r - (1 + s) * w ^ 2) ^ 2 / s := div_nonneg (sq_nonneg _) hs0.le
  linarith

/-- The chord bound: for `w ∈ [a, b]`, `w⁴ ≤ a⁴ + (w - a)(a + b)(a² + b²)`, with equality at
`w ∈ {a, b}`. -/
lemma pow_four_le_chord {a b w : ℝ} (haw : a ≤ w) (hwb : w ≤ b) :
    w ^ 4 ≤ a ^ 4 + (w - a) * ((a + b) * (a ^ 2 + b ^ 2)) := by
  have hQ : 0 ≤ w ^ 2 + (a + b) * w + (a ^ 2 + a * b + b ^ 2) := by
    nlinarith [sq_nonneg (2 * w + a + b), sq_nonneg (a + b), sq_nonneg (a - b)]
  have h := mul_nonneg (mul_nonneg (sub_nonneg.2 haw) (sub_nonneg.2 hwb)) hQ
  nlinarith [h]

/-- The chord of `w ↦ w⁴` on `[a, b]` meets it at the endpoints. -/
lemma pow_four_eq_chord {a b w : ℝ} (h : w = a ∨ w = b) :
    w ^ 4 = a ^ 4 + (w - a) * ((a + b) * (a ^ 2 + b ^ 2)) := by
  rcases h with rfl | rfl <;> ring

section Moment

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {a b : Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

omit [IsProbabilityMeasure P] in
/-- A variable `h p(F)` with `h` the indicator of `G` and `p` continuous is integrable when `F`
lies almost surely in a box `[-n, n]⁴` on `G`. -/
lemma integrable_indicator_mul_comp [IsFiniteMeasure P] {G : Set Ω} (hG : MeasurableSet G)
    {F : Ω → ℝ × ℝ × ℝ × ℝ} (hF : Measurable F) {n : ℝ}
    (hFn : ∀ᵐ ω ∂P, ω ∈ G → F ω ∈ Icc (-n) n ×ˢ Icc (-n) n ×ˢ Icc (-n) n ×ˢ Icc (-n) n)
    {p : ℝ × ℝ × ℝ × ℝ → ℝ} (hp : Continuous p) :
    Integrable (fun ω ↦ G.indicator 1 ω * p (F ω)) P := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    isCompact_Icc))).exists_bound_of_continuousOn hp.continuousOn
  refine Integrable.of_bound (C := max C 0)
    (((measurable_one.indicator hG).mul (hp.measurable.comp hF)).aestronglyMeasurable) ?_
  filter_upwards [hFn] with ω hω
  by_cases hωG : ω ∈ G
  · rw [indicator_of_mem hωG, Pi.one_apply, one_mul]
    exact (hC _ (hω hωG)).trans (le_max_left _ _)
  · rw [indicator_of_notMem hωG, zero_mul, norm_zero]
    exact le_max_right _ _

/-- The second moment of `ρ ∧ n` on `G_n = {|a|, |b| ≤ n}`:
`E[1_{G_n} (ρ ∧ n)²] ≤ (5/3 + 2 √(2/3)) E[1_{G_n} W_ρ⁴]`. -/
lemma integral_indicator_mul_min_sq_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (ha : Measurable[ℱ 0] a) (hb : Measurable[ℱ 0] b)
    (hab : ∀ ω, a ω ≤ 0 ∧ 0 ≤ b ω)
    (hτ : τ = hittingAfter (fun t ω ↦ max (a ω - W t ω) (W t ω - b ω)) (Ici 0) 0) (n : ℕ) :
    ∫ ω, {ω | |a ω| ≤ n ∧ |b ω| ≤ n}.indicator 1 ω *
        ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) ^ 2 ∂P ≤
      (5 / 3 + 2 * √(2 / 3)) *
        ∫ ω, {ω | |a ω| ≤ n ∧ |b ω| ≤ n}.indicator 1 ω * stoppedValue W τ ω ^ 4 ∂P := by
  set G : Set Ω := {ω | |a ω| ≤ n ∧ |b ω| ≤ n} with hG
  set s := √(2 / 3) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hs2 : s ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hc : (5 / 3 + 2 * s) = (1 + s) ^ 2 := by linear_combination -hs2
  rw [hc]
  have hGm : MeasurableSet[ℱ 0] G :=
    (measurableSet_le (continuous_abs.measurable.comp ha) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp hb) measurable_const)
  have hGm' : MeasurableSet G := ℱ.le 0 _ hGm
  have ha' : Measurable a := ha.mono (ℱ.le 0) le_rfl
  have hb' : Measurable b := hb.mono (ℱ.le 0) le_rfl
  have hτs : IsStoppingTime ℱ τ := hτ ▸ isStoppingTime_exit hW.adapted hWc ha hb
  have hρ := hτs.min_const (n : ℝ≥0)
  have hprog := hW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hWc
  have hWτ : Measurable (stoppedValue W τ) :=
    (measurable_stoppedValue hprog hτs).mono hτs.measurableSpace_le le_rfl
  have hWρ : Measurable (stoppedValue W fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) :=
    (measurable_stoppedValue hprog hρ).mono hρ.measurableSpace_le le_rfl
  have hr := measurable_untopA_real hρ
  have hrb : ∀ ω, 0 ≤ ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) ∧
      ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) ≤ n := fun ω ↦
    ⟨NNReal.coe_nonneg _, by exact_mod_cast WithTop.untopA_le (min_le_right _ _)⟩
  have hval : ∀ᵐ ω ∂P, stoppedValue W τ ω = a ω ∨ stoppedValue W τ ω = b ω := by
    filter_upwards [ae_exit_ne_top (P := P) hW hWc ha hb hab hτ,
      ae_exit_value (P := P) hW hWc hab hτ] with ω h1 h2 using h2 h1
  have hbd := ae_exit_bounds (P := P) hW hWc hab hτ
  set h : Ω → ℝ := G.indicator 1 with hh
  have hhm : StronglyMeasurable[ℱ 0] h := stronglyMeasurable_const.indicator hGm
  have hK1 : ∀ ω, |h ω| ≤ 1 := fun ω ↦ by by_cases hω : ω ∈ G <;> simp [h, hω]
  -- the slope `L = (a + b)(a² + b²)` of the chord, bounded on `G`
  have hL : ∀ ω, |h ω * ((a ω + b ω) * (a ω ^ 2 + b ω ^ 2))| ≤ 4 * (n : ℝ) ^ 3 := by
    intro ω
    by_cases hω : ω ∈ G
    · simp only [h, indicator_of_mem hω, Pi.one_apply, one_mul, abs_mul]
      have h1 := hω.1
      have h2 := hω.2
      have e1 : |a ω + b ω| ≤ 2 * n := (abs_add_le _ _).trans (by linarith)
      have e2 : |a ω ^ 2 + b ω ^ 2| ≤ 2 * (n : ℝ) ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
        have := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
        linarith
      calc |a ω + b ω| * |a ω ^ 2 + b ω ^ 2| ≤ (2 * n) * (2 * (n : ℝ) ^ 2) :=
            mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
        _ = 4 * (n : ℝ) ^ 3 := by ring
    · simp [h, hω]
  have hLm : StronglyMeasurable[ℱ 0] fun ω ↦ h ω * ((a ω + b ω) * (a ω ^ 2 + b ω ^ 2)) :=
    hhm.mul (((ha.add hb).mul ((ha.pow_const 2).add (hb.pow_const 2))).stronglyMeasurable)
  -- the box `[-n, n]⁴` on `G`
  have hbox : ∀ ω, ω ∈ G → ∀ x r : ℝ, a ω ≤ x → x ≤ b ω → 0 ≤ r → r ≤ n →
      (a ω, b ω, x, r) ∈ Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n ×ˢ
        Icc (-(n : ℝ)) n := by
    intro ω hω x r h1 h2 h3 h4
    have e1 := abs_le.1 hω.1
    have e2 := abs_le.1 hω.2
    refine ⟨e1, e2, ⟨by linarith, by linarith⟩, ⟨by linarith, h4⟩⟩
  -- the stopped value `w = W_{ρ ∧ n}` and the time `r = ρ ∧ n`
  set w := stoppedValue W fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) with hw
  set r : Ω → ℝ := fun ω ↦ ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) with hrdef
  have hFm : Measurable fun ω ↦ (a ω, b ω, w ω, r ω) :=
    ha'.prodMk (hb'.prodMk (hWρ.prodMk hr))
  have hFn : ∀ᵐ ω ∂P, ω ∈ G → (a ω, b ω, w ω, r ω) ∈
      Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n := by
    filter_upwards [hbd] with ω hω hωG
    exact hbox ω hωG _ _ (hω n).1 (hω n).2 (hrb ω).1 (hrb ω).2
  have hFτm : Measurable fun ω ↦ (a ω, b ω, stoppedValue W τ ω, (0 : ℝ)) :=
    ha'.prodMk (hb'.prodMk (hWτ.prodMk measurable_const))
  have hFτn : ∀ᵐ ω ∂P, ω ∈ G → (a ω, b ω, stoppedValue W τ ω, (0 : ℝ)) ∈
      Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n ×ˢ Icc (-(n : ℝ)) n := by
    filter_upwards [hval] with ω hω hωG
    have h0 := hab ω
    refine hbox ω hωG _ _ ?_ ?_ le_rfl (Nat.cast_nonneg n) <;>
      rcases hω with e | e <;> rw [e] <;> linarith
  -- integrability
  have i_r : Integrable (fun ω ↦ h ω * r ω ^ 2) P :=
    integrable_indicator_mul_comp hGm' hFm hFn (p := fun x ↦ x.2.2.2 ^ 2) (by fun_prop)
  have i_q : Integrable (fun ω ↦ h ω * (a ω ^ 4 - a ω * ((a ω + b ω) * (a ω ^ 2 + b ω ^ 2))))
      P := integrable_indicator_mul_comp hGm' hFm hFn
        (p := fun x ↦ x.1 ^ 4 - x.1 * ((x.1 + x.2.1) * (x.1 ^ 2 + x.2.1 ^ 2))) (by fun_prop)
  have i_Lw : Integrable (fun ω ↦ h ω * ((a ω + b ω) * (a ω ^ 2 + b ω ^ 2)) * w ω) P := by
    have := integrable_indicator_mul_comp hGm' hFm hFn
      (p := fun x ↦ (x.1 + x.2.1) * (x.1 ^ 2 + x.2.1 ^ 2) * x.2.2.1) (by fun_prop)
    refine this.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [h]
    ring
  have i_LW : Integrable (fun ω ↦ h ω * ((a ω + b ω) * (a ω ^ 2 + b ω ^ 2)) *
      stoppedValue W τ ω) P := by
    have := integrable_indicator_mul_comp hGm' hFτm hFτn
      (p := fun x ↦ (x.1 + x.2.1) * (x.1 ^ 2 + x.2.1 ^ 2) * x.2.2.1) (by fun_prop)
    refine this.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [h]
    ring
  -- the quartic martingale at `ρ ∧ n`
  have hNc : ∀ ω, Continuous fun t : ℝ≥0 ↦
      W t ω ^ 4 - 6 * (t : ℝ) * W t ω ^ 2 + 3 * (t : ℝ) ^ 2 := fun ω ↦ by
    have := hWc ω
    fun_prop
  have hNmart := hW.martingale_quartic
  have hN0 : ∫ ω, h ω * stoppedValue (fun t ω ↦
      W t ω ^ 4 - 6 * (t : ℝ) * W t ω ^ 2 + 3 * (t : ℝ) ^ 2)
        (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω ∂P = 0 := by
    rw [integral_mul_stoppedValue_eq hNmart hNc hρ (T := n) (fun ω ↦ min_le_right _ _) hhm hK1]
    refine (integral_congr_ae
      (hW.toIsPreBrownianReal.eval_zero_ae_eq_zero.mono fun ω hω ↦ ?_)).trans (integral_zero _ _)
    simp [hω]
  have i_N : Integrable (fun ω ↦ h ω * stoppedValue (fun t ω ↦
      W t ω ^ 4 - 6 * (t : ℝ) * W t ω ^ 2 + 3 * (t : ℝ) ^ 2)
        (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) ω) P :=
    (integral_stoppedValue_eq hNmart hNc hρ (T := n) (fun ω ↦ min_le_right _ _)).1.bdd_mul
      (hhm.mono (ℱ.le 0)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hK1 ω)
  have hsv : stoppedValue (fun t ω ↦ W t ω ^ 4 - 6 * (t : ℝ) * W t ω ^ 2 + 3 * (t : ℝ) ^ 2)
      (fun ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)) =
      fun ω ↦ w ω ^ 4 - 6 * r ω * w ω ^ 2 + 3 * r ω ^ 2 := rfl
  rw [hsv] at hN0 i_N
  -- optional sampling of `W` against the slope
  have hLw0 : ∫ ω, h ω * ((a ω + b ω) * (a ω ^ 2 + b ω ^ 2)) * w ω ∂P = 0 :=
    (integral_mul_stoppedValue_brownian hW hWc hρ (T := n) (fun ω ↦ min_le_right _ _) hLm
      hL).1
  have hLW0 : ∫ ω, h ω * ((a ω + b ω) * (a ω ^ 2 + b ω ^ 2)) * stoppedValue W τ ω ∂P = 0 := by
    refine integral_mul_exit_eq_zero hW hWc ha hb hab hτ hLm hL (Nat.cast_nonneg n)
      (fun ω hω ↦ ?_)
    by_cases hωG : ω ∈ G
    · exact hωG
    · simp [h, hωG] at hω
  -- the pointwise bound, integrated
  have hpt : ∀ᵐ ω ∂P, h ω * r ω ^ 2 ≤
      (1 + s) / (3 * s) * (h ω * (w ω ^ 4 - 6 * r ω * w ω ^ 2 + 3 * r ω ^ 2)) +
        (1 + s) ^ 2 * (h ω * (a ω ^ 4 - a ω * ((a ω + b ω) * (a ω ^ 2 + b ω ^ 2)))) +
          (1 + s) ^ 2 * (h ω * ((a ω + b ω) * (a ω ^ 2 + b ω ^ 2)) * w ω) := by
    filter_upwards [hbd] with ω hω
    by_cases hωG : ω ∈ G
    · simp only [h, indicator_of_mem hωG, Pi.one_apply, one_mul]
      have h1 := sq_le_quartic (r ω) (w ω)
      have h2 := pow_four_le_chord (hω n).1 (hω n).2
      have h3 : 0 ≤ (1 + s) ^ 2 := sq_nonneg _
      rw [← hs] at h1
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    · simp [h, hωG]
  have hint := integral_mono_ae i_r (((i_N.const_mul _).fun_add (i_q.const_mul _)).fun_add
    (i_Lw.const_mul _)) hpt
  rw [integral_add ((i_N.const_mul _).fun_add (i_q.const_mul _)) (i_Lw.const_mul _),
    integral_add (i_N.const_mul _) (i_q.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, hN0, hLw0] at hint
  -- the mean of `W_ρ⁴` on `G`
  have hW4 : ∫ ω, h ω * stoppedValue W τ ω ^ 4 ∂P =
      ∫ ω, h ω * (a ω ^ 4 - a ω * ((a ω + b ω) * (a ω ^ 2 + b ω ^ 2))) ∂P := by
    calc _ = ∫ ω, (h ω * (a ω ^ 4 - a ω * ((a ω + b ω) * (a ω ^ 2 + b ω ^ 2))) +
          h ω * ((a ω + b ω) * (a ω ^ 2 + b ω ^ 2)) * stoppedValue W τ ω) ∂P := by
          refine integral_congr_ae (hval.mono fun ω hω ↦ ?_)
          dsimp only
          rw [pow_four_eq_chord hω]
          ring
      _ = _ := by rw [integral_add i_q i_LW, hLW0, add_zero]
  rw [hW4]
  simp only [mul_zero, zero_add, add_zero] at hint
  exact hint

/-- [INC-P001, Lemma `lem:skor`(ii), the bound] **The second moment of the exit time**:
`E ρ² ≤ (5/3 + 2 √(2/3)) E[W_ρ⁴]` in `[0, ∞]`, from `integral_indicator_mul_min_sq_le` and monotone
convergence along `1_{G_n} (ρ ∧ n)²`. -/
lemma lintegral_exit_sq_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (ha : Measurable[ℱ 0] a) (hb : Measurable[ℱ 0] b)
    (hab : ∀ ω, a ω ≤ 0 ∧ 0 ≤ b ω)
    (hτ : τ = hittingAfter (fun t ω ↦ max (a ω - W t ω) (W t ω - b ω)) (Ici 0) 0) :
    ∫⁻ ω, ((τ ω).untopA : ℝ≥0∞) ^ 2 ∂P ≤
      ENNReal.ofReal (5 / 3 + 2 * √(2 / 3)) *
        ∫⁻ ω, ENNReal.ofReal (stoppedValue W τ ω ^ 4) ∂P := by
  set G : ℕ → Set Ω := fun n ↦ {ω | |a ω| ≤ n ∧ |b ω| ≤ n} with hG
  have hGm : ∀ n, MeasurableSet (G n) := fun n ↦ ℱ.le 0 _
    ((measurableSet_le (continuous_abs.measurable.comp ha) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp hb) measurable_const))
  have hτs : IsStoppingTime ℱ τ := hτ ▸ isStoppingTime_exit hW.adapted hWc ha hb
  have hfin := ae_exit_ne_top (P := P) hW hWc ha hb hab hτ
  have hprog := hW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hWc
  have hWτ : Measurable (stoppedValue W τ) :=
    (measurable_stoppedValue hprog hτs).mono hτs.measurableSpace_le le_rfl
  set f : ℕ → Ω → ℝ≥0∞ := fun n ↦ (G n).indicator fun ω ↦
    (((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ≥0) : ℝ≥0∞) ^ 2 with hf
  -- each term is bounded
  have hbound : ∀ n, ∫⁻ ω, f n ω ∂P ≤ ENNReal.ofReal (5 / 3 + 2 * √(2 / 3)) *
      ∫⁻ ω, ENNReal.ofReal (stoppedValue W τ ω ^ 4) ∂P := by
    intro n
    have hconv : ∀ g : Ω → ℝ, (∀ ω, 0 ≤ g ω) →
        Integrable (fun ω ↦ (G n).indicator 1 ω * g ω) P →
        ENNReal.ofReal (∫ ω, (G n).indicator 1 ω * g ω ∂P) =
          ∫⁻ ω, (G n).indicator (fun ω ↦ ENNReal.ofReal (g ω)) ω ∂P := by
      intro g hg hi
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω ↦ by
        by_cases hω : ω ∈ G n <;> simp [hω, hg ω])]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ G n <;> simp [hω]
    have hρ := hτs.min_const (n : ℝ≥0)
    have hr := measurable_untopA_real hρ
    have hi_r : Integrable (fun ω ↦ (G n).indicator 1 ω *
        ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) ^ 2) P := by
      refine Integrable.of_bound (C := (n : ℝ) ^ 2)
        (((measurable_one.indicator (hGm n)).mul (hr.pow_const 2)).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      have h0 : (0 : ℝ) ≤ ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) :=
        NNReal.coe_nonneg _
      have h1 : ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) ≤ n := by
        exact_mod_cast WithTop.untopA_le (min_le_right _ _)
      by_cases hω : ω ∈ G n
      · simp only [indicator_of_mem hω, Pi.one_apply, one_mul, Real.norm_eq_abs]
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ h0 h1 2
      · simp only [indicator_of_notMem hω, zero_mul, norm_zero]
        positivity
    have hval : ∀ᵐ ω ∂P, stoppedValue W τ ω = a ω ∨ stoppedValue W τ ω = b ω := by
      filter_upwards [hfin, ae_exit_value (P := P) hW hWc hab hτ] with ω h1 h2 using h2 h1
    have hi_W : Integrable (fun ω ↦ (G n).indicator 1 ω * stoppedValue W τ ω ^ 4) P := by
      refine Integrable.of_bound (C := (n : ℝ) ^ 4)
        (((measurable_one.indicator (hGm n)).mul (hWτ.pow_const 4)).aestronglyMeasurable) ?_
      filter_upwards [hval] with ω hω
      by_cases hωG : ω ∈ G n
      · simp only [indicator_of_mem hωG, Pi.one_apply, one_mul, norm_pow, Real.norm_eq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
        rcases hω with e | e <;> rw [e]
        exacts [hωG.1, hωG.2]
      · simp only [indicator_of_notMem hωG, zero_mul, norm_zero]
        positivity
    have hmain := integral_indicator_mul_min_sq_le (P := P) hW hWc ha hb hab hτ n
    calc ∫⁻ ω, f n ω ∂P
        = ENNReal.ofReal (∫ ω, (G n).indicator 1 ω *
            ((min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) ^ 2 ∂P) := by
          rw [hconv _ (fun ω ↦ sq_nonneg _) hi_r]
          refine lintegral_congr fun ω ↦ ?_
          by_cases hω : ω ∈ G n
          · simp only [hf, indicator_of_mem hω]
            rw [ENNReal.ofReal_pow NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
          · simp only [hf, indicator_of_notMem hω]
      _ ≤ ENNReal.ofReal ((5 / 3 + 2 * √(2 / 3)) *
            ∫ ω, (G n).indicator 1 ω * stoppedValue W τ ω ^ 4 ∂P) :=
          ENNReal.ofReal_le_ofReal hmain
      _ = ENNReal.ofReal (5 / 3 + 2 * √(2 / 3)) *
            ∫⁻ ω, (G n).indicator (fun ω ↦ ENNReal.ofReal (stoppedValue W τ ω ^ 4)) ω ∂P := by
          rw [ENNReal.ofReal_mul (by positivity),
            hconv _ (fun ω ↦ by positivity) hi_W]
      _ ≤ _ := by
          gcongr with ω
          exact indicator_le_self _ _ ω
  -- monotone convergence
  have hlim : Tendsto (fun n ↦ ∫⁻ ω, f n ω ∂P) atTop
      (𝓝 (∫⁻ ω, ((τ ω).untopA : ℝ≥0∞) ^ 2 ∂P)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ ?_) ?_ ?_
    · exact ((((WithTop.measurable_untopA.comp
        (hτs.min_const (n : ℝ≥0)).measurable').coe_nnreal_ennreal).pow_const 2).indicator
        (hGm n)).aemeasurable
    · filter_upwards [hfin] with ω hω n n' hnn'
      have hsub : G n ⊆ G n' := fun ω' hω' ↦
        ⟨hω'.1.trans (by exact_mod_cast hnn'), hω'.2.trans (by exact_mod_cast hnn')⟩
      refine (indicator_le_indicator ?_).trans (indicator_le_indicator_of_subset hsub
        (fun _ ↦ zero_le) ω)
      refine pow_le_pow_left₀ zero_le (ENNReal.coe_le_coe.2 (WithTop.untopA_mono ?_ ?_)) 2
      · exact ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
      · exact min_le_min_left _ (WithTop.coe_le_coe.2 (by exact_mod_cast hnn'))
    · filter_upwards [hfin] with ω hω
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨C, hC⟩ := exists_nat_ge (max |a ω| |b ω|)
      filter_upwards [eventually_min_natCast_eq hω, eventually_ge_atTop C] with n hmin hn
      have hmem : ω ∈ G n := ⟨(le_max_left _ _).trans (hC.trans (by exact_mod_cast hn)),
        (le_max_right _ _).trans (hC.trans (by exact_mod_cast hn))⟩
      simp only [hf, indicator_of_mem hmem, hmin]
  exact le_of_tendsto' hlim hbound

end Moment

/-- [INC-P001, Lemma `lem:skor`, the first stopping time] **Skorokhod's randomized embedding, with
its second moment**: `exists_exit_embedding`, and, when `ν` has a finite fourth moment
`m₄ = ∫ y⁴ dν`, `E ρ² ≤ (5/3 + 2 √(2/3)) m₄` (`lintegral_exit_sq_le`, with `W_ρ ∼ ν`). -/
theorem exists_exit_embedding_moment {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h1 : ∫ y, y ∂ν = 0) (h2 : ∫ y, y ^ 2 ∂ν = 1) (h4 : Integrable (fun y ↦ y ^ 4) ν) :
    ∃ G : ℝ → ℝ × ℝ, Measurable G ∧ (∀ x, (G x).1 ≤ 0 ∧ 0 ≤ (G x).2) ∧
      ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}, IsFilteredPreBrownianReal ℱ W P →
        (∀ ω, Continuous fun t ↦ W t ω) → ∀ {V : Ω → ℝ}, Measurable[ℱ 0] V →
        pdf.IsUniform V (Icc 0 1) P →
        IsStoppingTime ℱ (hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0) ∧
        (∀ᵐ ω ∂P, hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0 ω ≠ ⊤) ∧
        HasLaw (stoppedValue W (hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0)) ν P ∧
        ∫⁻ ω, ((hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0 ω).untopA : ℝ≥0∞) ∂P = 1 ∧
        ∫⁻ ω, ((hittingAfter (fun t ω ↦
          max ((G (V ω)).1 - W t ω) (W t ω - (G (V ω)).2)) (Ici 0) 0 ω).untopA : ℝ≥0∞) ^ 2 ∂P ≤
          ENNReal.ofReal ((5 / 3 + 2 * √(2 / 3)) * ∫ y, y ^ 4 ∂ν) := by
  obtain ⟨G, hG, hGb, hGe⟩ := exists_exit_embedding h1 h2
  refine ⟨G, hG, hGb, fun {Ω mΩ P _ ℱ W} hW hWc {V} hV hu ↦ ?_⟩
  obtain ⟨hτs, hfin, hlaw, hmean⟩ := hGe hW hWc hV hu
  refine ⟨hτs, hfin, hlaw, hmean, ?_⟩
  have ha : Measurable[ℱ 0] fun ω ↦ (G (V ω)).1 := measurable_fst.comp (hG.comp hV)
  have hb : Measurable[ℱ 0] fun ω ↦ (G (V ω)).2 := measurable_snd.comp (hG.comp hV)
  refine (lintegral_exit_sq_le hW hWc ha hb (fun ω ↦ hGb (V ω)) rfl).trans_eq ?_
  rw [hlaw.lintegral_comp (f := fun y ↦ ENNReal.ofReal (y ^ 4)) (by fun_prop),
    ← ofReal_integral_eq_lintegral_ofReal h4 (ae_of_all _ fun y ↦ by positivity),
    ← ENNReal.ofReal_mul (by positivity)]

end Incognita.P001
