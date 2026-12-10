/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.Girsanov
public import Incognita.P001.TwoArmRisk
public import TauCeti.Probability.BrownianMotion.Girsanov

/-! # P001, `lem:K2-lip` (first claim): the risk of test-then-commit is Lipschitz in the gap

The proof of the frozen statement `Incognita.Statements.P001.twoArm_tc_lipschitz`.

The paper changes the measure at the commitment clock `H ∧ S` (Girsanov's theorem with the
stopped exponential martingale) and bounds the derivative by optional stopping. Here the change of
measure is at the fixed clock `S`, by Tau Ceti's Girsanov theorem for a constant drift
(`IsFilteredPreBrownianReal.sub_mul_min_tilted_mul_eval`): under `P` tilted by `μ B_S` (density
`exp(μ B_S - μ² S/2)`), `B_s - μ (s ∧ S)` is a Brownian motion, so the statistic `μ s + B_s` of
drift `μ` has, on `[0, S]`, the law of the statistic `B_s` without drift under `P`
(`tcRisk_eq_tilted`). Hence `r_TC(v) = 2v G(2v)` with `G(μ) = E_P[F exp(μ B_S - μ² S/2)]`, where
`F ∈ [0, 1]` is the time on the worse arm of the test without drift. Differentiating under the
integral (`hasDerivAt_integral_tilted`), `G'(μ) = E_μ[F (B_S - μS)]`, and `B_S - μS` is `N(0, S)`
under the tilted measure, so `|G'(μ)| ≤ √S` (`abs_integral_mul_sub_le`). Then
`|r_TC'(v)| = |2G(2v) + 4v G'(2v)| ≤ 2 + 4v√S`.

## Main statements

* `Incognita.P001.twoArm_tc_lipschitz` [INC-P001, Lemma `lem:K2-lip`, first claim].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability

open scoped NNReal ENNReal

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.TwoArm

section Congr

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The clock `H ∧ S` depends only on the statistic `U_s = μs + B_s` for `s ≤ S`. -/
lemma tcClock_congr {Ω' : Type*} {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ} {μ μ' b : ℝ}
    {S : ℝ≥0} {ω : Ω} {ω' : Ω'} (h : ∀ s ≤ S, μ * s + B s ω = μ' * s + B' s ω') :
    tcClock B μ b S ω = tcClock B' μ' b S ω' := by
  have h' : ∀ s ∈ Set.Icc (0 : ℝ≥0) S, (b ≤ |μ * s + B s ω| ↔ b ≤ |μ' * s + B' s ω'|) :=
    fun s hs ↦ by rw [h s hs.2]
  simp only [tcClock, hittingBtwn, Set.mem_ofPred_eq]
  split_ifs with h1 h2 h2
  · congr 1
    ext i
    exact ⟨fun hi ↦ ⟨hi.1, (h' i hi.1).1 hi.2⟩, fun hi ↦ ⟨hi.1, (h' i hi.1).2 hi.2⟩⟩
  · exact absurd (h1.imp fun j hj ↦ ⟨hj.1, (h' j hj.1).1 hj.2⟩) h2
  · exact absurd (h2.imp fun j hj ↦ ⟨hj.1, (h' j hj.1).2 hj.2⟩) h1
  · rfl

/-- The three terms of `(eq:K2-rho)` depend only on the statistic `U_s = μs + B_s` for `s ≤ S`. -/
lemma tcTerms_congr {P : Measure Ω} {B B' : ℝ≥0 → Ω → ℝ} {μ μ' b : ℝ} {S : ℝ≥0}
    (h : ∀ ω, ∀ s ≤ S, μ * s + B s ω = μ' * s + B' s ω) :
    (∫ ω, (tcClock B μ b S ω : ℝ) ∂P) = ∫ ω, (tcClock B' μ' b S ω : ℝ) ∂P ∧
      tcWrongExit P B μ b S = tcWrongExit P B' μ' b S ∧
      tcWrongEnd P B μ b S = tcWrongEnd P B' μ' b S := by
  have hc : ∀ ω, tcClock B μ b S ω = tcClock B' μ' b S ω := fun ω ↦ tcClock_congr (h ω)
  have hhit : ∀ ω, (∃ s ≤ S, b ≤ |μ * s + B s ω|) ↔ ∃ s ≤ S, b ≤ |μ' * s + B' s ω| :=
    fun ω ↦ exists_congr fun s ↦ and_congr_right fun hs ↦ by rw [h ω s hs]
  refine ⟨by simp_rw [hc], ?_, ?_⟩
  · have hset : {ω | (∃ s ≤ S, b ≤ |μ * s + B s ω|) ∧
        μ * tcClock B μ b S ω + B (tcClock B μ b S ω) ω = -b} =
        {ω | (∃ s ≤ S, b ≤ |μ' * s + B' s ω|) ∧
          μ' * tcClock B' μ' b S ω + B' (tcClock B' μ' b S ω) ω = -b} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h ω _ (tcClock_le B μ b S ω), hhit ω, hc ω]
    have hfun : (fun ω ↦ 1 - 4 * (tcClock B μ b S ω : ℝ)) =
        fun ω ↦ 1 - 4 * (tcClock B' μ' b S ω : ℝ) := funext fun ω ↦ by rw [hc ω]
    unfold tcWrongExit
    rw [hset, hfun]
  · unfold tcWrongEnd
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, hhit ω, h ω S le_rfl]

end Congr

section Tilt

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Girsanov at the clock limit `S`**: the formula `(eq:K2-rho)` with drift `μ = 2v` is `2v`
times the same terms without drift, under `P` tilted by `2v B_S` (density
`exp(2v B_S - 2v² S)`). -/
lemma tcRisk_eq_tilted (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (b : ℝ) (S : ℝ≥0) (v : ℝ) :
    tcRisk P B b S v = 2 * v *
      (2 * ∫ ω, (tcClock B 0 b S ω : ℝ) ∂(P.tilted fun ω ↦ 2 * v * B S ω) +
        tcWrongExit (P.tilted fun ω ↦ 2 * v * B S ω) B 0 b S +
        (1 - 4 * S) * tcWrongEnd (P.tilted fun ω ↦ 2 * v * B S ω) B 0 b S) := by
  have hF := hB.isFilteredPreBrownianReal_natural fun t ↦ (hBm t).stronglyMeasurable
  have hW := hF.sub_mul_min_tilted_mul_eval (2 * v) S
  rw [tcRisk_eq_of_isPreBrownianReal hB hBm hBc hW.toIsPreBrownianReal
    (fun t ↦ (hBm t).sub measurable_const) (fun ω ↦ by have := hBc ω; fun_prop) b S v]
  obtain ⟨h1, h2, h3⟩ := tcTerms_congr (P := P.tilted fun ω ↦ 2 * v * B S ω)
    (B := fun t ω ↦ B t ω - 2 * v * ((min t S : ℝ≥0) : ℝ)) (μ := 2 * v) (B' := B) (μ' := 0)
    (b := b) (S := S) fun ω s hs ↦ by rw [min_eq_left hs]; ring
  rw [tcRisk, h1, h2, h3]

/-- A mean under `P` tilted by `μ B_S` is the mean under `P` against the density
`exp(μ B_S - μ² S/2)`. -/
lemma integral_tilted_eq (hB : IsPreBrownianReal B P) (hBm : ∀ t, Measurable (B t)) (μ : ℝ)
    (S : ℝ≥0) (g : Ω → ℝ) :
    ∫ ω, g ω ∂(P.tilted fun ω ↦ μ * B S ω) =
      ∫ ω, g ω * exponentialMartingale μ B S ω ∂P := by
  have hm : Measurable (exponentialMartingale μ B S) := by
    have := hBm S
    rw [show exponentialMartingale μ B S = fun ω ↦ Real.exp (μ * B S ω - μ ^ 2 * S / 2) from
      funext fun ω ↦ exponentialMartingale_def μ B S ω]
    fun_prop
  rw [hB.tilted_mul_eval_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    hm.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  ext ω
  rw [ENNReal.toReal_ofReal (exponentialMartingale_pos μ B S ω).le, smul_eq_mul, mul_comm]

/-- The domination of the derivative in `θ` of `F exp(θ x - θ² S/2)` for `|θ - μ| < 1`, `|F| ≤ C`:
`C (1 + (|μ| + 1)S) (e^{(|μ| + 2)x} + e^{-(|μ| + 2)x})`. -/
lemma abs_deriv_tilt_le {F x C μ θ s : ℝ} (hF : |F| ≤ C) (hs : 0 ≤ s) (hθ : |θ - μ| < 1) :
    |F * (x - θ * s) * Real.exp (θ * x - θ ^ 2 * s / 2)| ≤
      C * (1 + (|μ| + 1) * s) *
        (Real.exp ((|μ| + 2) * x) + Real.exp (-(|μ| + 2) * x)) := by
  have hθ' : |θ| ≤ |μ| + 1 := by
    have := abs_sub_abs_le_abs_sub θ μ
    linarith
  have hC : 0 ≤ C := (abs_nonneg F).trans hF
  have hK : 0 ≤ (|μ| + 1) * s := by positivity
  have h1 : |x - θ * s| ≤ |x| + (|μ| + 1) * s := by
    calc |x - θ * s| ≤ |x| + |θ * s| := abs_sub _ _
      _ = |x| + |θ| * s := by rw [abs_mul, abs_of_nonneg hs]
      _ ≤ |x| + (|μ| + 1) * s := by gcongr
  have h2 : Real.exp (θ * x - θ ^ 2 * s / 2) ≤ Real.exp ((|μ| + 1) * |x|) := by
    refine Real.exp_le_exp.2 ?_
    have : θ * x ≤ |θ| * |x| := by rw [← abs_mul]; exact le_abs_self _
    have : |θ| * |x| ≤ (|μ| + 1) * |x| := by gcongr
    nlinarith [sq_nonneg θ]
  have h3 : |x| + (|μ| + 1) * s ≤ (1 + (|μ| + 1) * s) * Real.exp |x| := abs_add_le_mul_exp x hK
  have h4 : Real.exp |x| * Real.exp ((|μ| + 1) * |x|) ≤
      Real.exp ((|μ| + 2) * x) + Real.exp (-(|μ| + 2) * x) := by
    rw [← Real.exp_add]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      have : |x| + (|μ| + 1) * |x| = (|μ| + 2) * x := by rw [abs_of_nonneg hx]; ring
      rw [abs_of_nonneg hx] at this
      rw [this]
      linarith [Real.exp_pos (-(|μ| + 2) * x)]
    · have : |x| + (|μ| + 1) * |x| = -(|μ| + 2) * x := by rw [abs_of_nonpos hx]; ring
      rw [this]
      linarith [Real.exp_pos ((|μ| + 2) * x)]
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |F| * |x - θ * s| * Real.exp (θ * x - θ ^ 2 * s / 2)
      ≤ C * ((1 + (|μ| + 1) * s) * Real.exp |x|) * Real.exp ((|μ| + 1) * |x|) := by
        gcongr
        exact h1.trans h3
    _ = C * (1 + (|μ| + 1) * s) * (Real.exp |x| * Real.exp ((|μ| + 1) * |x|)) := by ring
    _ ≤ C * (1 + (|μ| + 1) * s) *
        (Real.exp ((|μ| + 2) * x) + Real.exp (-(|μ| + 2) * x)) := by
        gcongr

/-- **The derivative of a tilted mean.** For a bounded measurable `F`, the mean of `F` under `P`
tilted by `θ B_S` has derivative `E_θ[F (B_S - θ S)]` in `θ` (differentiation under the integral,
dominated by `C (1 + (|μ| + 1)S)(e^{(|μ| + 2)B_S} + e^{-(|μ| + 2)B_S})`). -/
lemma hasDerivAt_integral_tilted (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (S : ℝ≥0) {F : Ω → ℝ} (hFm : Measurable F) {C : ℝ}
    (hF : ∀ ω, |F ω| ≤ C) (μ : ℝ) :
    HasDerivAt (fun θ ↦ ∫ ω, F ω ∂(P.tilted fun ω ↦ θ * B S ω))
      (∫ ω, F ω * (B S ω - μ * S) ∂(P.tilted fun ω ↦ μ * B S ω)) μ := by
  have hfun : (fun θ ↦ ∫ ω, F ω ∂(P.tilted fun ω ↦ θ * B S ω)) =
      fun θ ↦ ∫ ω, F ω * exponentialMartingale θ B S ω ∂P :=
    funext fun θ ↦ integral_tilted_eq hB hBm θ S F
  rw [hfun, integral_tilted_eq hB hBm μ S]
  have hSm := hBm S
  have hm : ∀ θ, Measurable (exponentialMartingale θ B S) := fun θ ↦ by
    rw [show exponentialMartingale θ B S = fun ω ↦ Real.exp (θ * B S ω - θ ^ 2 * S / 2) from
      funext fun ω ↦ exponentialMartingale_def θ B S ω]
    fun_prop
  have hint : Integrable (fun ω ↦ F ω * exponentialMartingale μ B S ω) P := by
    refine ((hB.integrable_exponentialMartingale μ S).const_mul C).mono'
      (hFm.mul (hm μ)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exponentialMartingale_pos μ B S ω)]
    exact mul_le_mul_of_nonneg_right (hF ω) (exponentialMartingale_pos μ B S ω).le
  have hbound : Integrable (fun ω ↦ C * (1 + (|μ| + 1) * S) *
      (Real.exp ((|μ| + 2) * B S ω) + Real.exp (-(|μ| + 2) * B S ω))) P :=
    ((hB.integrable_exp_mul_eval _ S).add (hB.integrable_exp_mul_eval _ S)).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (x₀ := μ)
    (F := fun θ ω ↦ F ω * exponentialMartingale θ B S ω)
    (F' := fun θ ω ↦ F ω * (B S ω - θ * S) * exponentialMartingale θ B S ω)
    (Metric.ball_mem_nhds μ one_pos)
    (Eventually.of_forall fun θ ↦ (hFm.mul (hm θ)).aestronglyMeasurable) hint
    ((hFm.mul (hSm.sub measurable_const)).mul (hm μ)).aestronglyMeasurable
    (ae_of_all _ fun ω θ hθ ↦ ?_) hbound (ae_of_all _ fun ω θ _ ↦ ?_)).2
  · rw [Real.norm_eq_abs, exponentialMartingale_def]
    exact abs_deriv_tilt_le (hF ω) S.coe_nonneg (by simpa [Real.dist_eq] using hθ)
  · have hd : HasDerivAt (fun θ : ℝ ↦ θ * B S ω - θ ^ 2 * S / 2) (B S ω - θ * S) θ := by
      have := ((hasDerivAt_id θ).mul_const (B S ω)).sub
        (((hasDerivAt_pow 2 θ).mul_const (S : ℝ)).div_const 2)
      exact this.congr_deriv (by norm_num; ring)
    convert (hd.exp.const_mul (F ω)) using 1
    · simp only [exponentialMartingale_def]
    · simp only [exponentialMartingale_def]
      ring

/-- Under `P` tilted by `μ B_S`, `B_S - μS` is `N(0, S)` (Girsanov), so for `|F| ≤ C`,
`|E_μ[F (B_S - μS)]| ≤ C E_μ|B_S - μS| ≤ C √S`. -/
lemma abs_integral_mul_sub_le [IsProbabilityMeasure P] (hB : IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) {S : ℝ≥0} (hS : 0 < S) {F : Ω → ℝ} {C : ℝ}
    (hF : ∀ ω, |F ω| ≤ C) (μ : ℝ) :
    |∫ ω, F ω * (B S ω - μ * S) ∂(P.tilted fun ω ↦ μ * B S ω)| ≤ C * Real.sqrt S := by
  have hW := ((hB.isFilteredPreBrownianReal_natural fun t ↦
    (hBm t).stronglyMeasurable).sub_mul_min_tilted_mul_eval μ S).toIsPreBrownianReal
  have := isProbabilityMeasure_tilted (hB.integrable_exp_mul_eval μ S)
  have hsq : ∫ ω, (B S ω - μ * S) ^ 2 ∂(P.tilted fun ω ↦ μ * B S ω) = S := by
    simpa using hW.integral_sq_eval S
  have hint : Integrable (fun ω ↦ (B S ω - μ * S) ^ 2) (P.tilted fun ω ↦ μ * B S ω) := by
    simpa using hW.integrable_pow_eval S 2
  have hS': 0 < Real.sqrt S := Real.sqrt_pos.2 (by exact_mod_cast hS)
  have hss := Real.sq_sqrt (NNReal.coe_nonneg S)
  calc |∫ ω, F ω * (B S ω - μ * S) ∂(P.tilted fun ω ↦ μ * B S ω)|
      ≤ ∫ ω, |F ω * (B S ω - μ * S)| ∂(P.tilted fun ω ↦ μ * B S ω) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, C / (2 * Real.sqrt S) * ((B S ω - μ * S) ^ 2 + S)
          ∂(P.tilted fun ω ↦ μ * B S ω) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          ((hint.add (integrable_const _)).const_mul _) (ae_of_all _ fun ω ↦ ?_)
        set w := B S ω - μ * S
        have hC : 0 ≤ C := (abs_nonneg _).trans (hF ω)
        have h1 : 2 * Real.sqrt S * |w| ≤ w ^ 2 + S := by
          nlinarith [sq_nonneg (|w| - Real.sqrt S), sq_abs w]
        change |F ω * w| ≤ C / (2 * Real.sqrt S) * (w ^ 2 + S)
        rw [abs_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        calc |F ω| * |w| * (2 * Real.sqrt S) ≤ C * (2 * Real.sqrt S * |w|) := by
              rw [show |F ω| * |w| * (2 * Real.sqrt S) = |F ω| * (2 * Real.sqrt S * |w|) by ring]
              exact mul_le_mul_of_nonneg_right (hF ω) (by positivity)
          _ ≤ C * (w ^ 2 + S) := by gcongr
    _ = C * Real.sqrt S := by
        rw [integral_const_mul, integral_add hint (integrable_const _), hsq, integral_const,
          probReal_univ, one_smul, div_mul_eq_mul_div, div_eq_iff (by positivity)]
        linear_combination (-2 * C) * hss

end Tilt

/-- [INC-P001, Lemma `lem:K2-lip`, first claim] Let `b > 0` and `S ∈ (0, 1/4]`. For `v ≥ 0`,
the risk `r_TC` of test-then-commit (formula `(eq:K2-rho)`) is differentiable within `[0, ∞)` at
`v`, with `|r_TC'(v)| ≤ 2 + 4v√S`.

The proof changes the measure at the fixed clock `S` instead of at the commitment clock
`H ∧ S`: `r_TC(v) = 2v G(2v)` with `G(μ)` the mean, under `P` tilted by `μ B_S`, of the time on the
worse arm of the test without drift, `F ∈ [0, 1]` (`tcRisk_eq_tilted`); `G'(μ) = E_μ[F (B_S - μS)]`
(`hasDerivAt_integral_tilted`) and `|G'(μ)| ≤ √S` (`abs_integral_mul_sub_le`). The derivative
exists at every real `v`. The hypothesis `b > 0` is not used (`nolint unusedArguments`: the
signature is fixed by the frozen statement); `S ≤ 1/4` gives `F ∈ [0, 1]`. -/
@[nolint unusedArguments]
theorem twoArm_tc_lipschitz
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P]
    (B : NNReal → Ω → ℝ) (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (b : ℝ) (_hb : 0 < b) (S : NNReal) (hS : 0 < S) (hS' : (S : ℝ) ≤ 1 / 4) :
    ∀ v : ℝ, 0 ≤ v → ∃ r' : ℝ,
      HasDerivWithinAt (Incognita.StochasticBandits.TwoArm.tcRisk P B b S) r' (Set.Ici 0) v ∧
        |r'| ≤ 2 + 4 * v * Real.sqrt S := by
  intro v hv
  -- the time on the worse arm of the test without drift
  set F : Ω → ℝ := fun ω ↦ 2 * (tcClock B 0 b S ω : ℝ) +
    {ω | (∃ s ≤ S, b ≤ |0 * s + B s ω|) ∧
        0 * tcClock B 0 b S ω + B (tcClock B 0 b S ω) ω = -b}.indicator
      (fun ω ↦ 1 - 4 * (tcClock B 0 b S ω : ℝ)) ω +
    (1 - 4 * S) * {ω | (¬ ∃ s ≤ S, b ≤ |0 * s + B s ω|) ∧ 0 * S + B S ω < 0}.indicator 1 ω
    with hFdef
  have hc := measurable_tcClock hBm hBc 0 b S
  have hval := measurable_tcValue hBm hBc 0 b S
  have hhit := measurableSet_tcHit hBm hBc 0 b S
  have hE : MeasurableSet {ω | (¬ ∃ s ≤ S, b ≤ |0 * s + B s ω|) ∧ 0 * S + B S ω < 0} :=
    hhit.compl.inter (measurableSet_lt ((hBm S).const_add _) measurable_const)
  have hX : MeasurableSet {ω | (∃ s ≤ S, b ≤ |0 * s + B s ω|) ∧
      0 * tcClock B 0 b S ω + B (tcClock B 0 b S ω) ω = -b} :=
    hhit.inter (measurableSet_eq_fun hval measurable_const)
  have hm1 : Measurable fun ω ↦ 2 * (tcClock B 0 b S ω : ℝ) :=
    measurable_const.mul hc.coe_nnreal_real
  have hm2 : Measurable ({ω | (∃ s ≤ S, b ≤ |0 * s + B s ω|) ∧
      0 * tcClock B 0 b S ω + B (tcClock B 0 b S ω) ω = -b}.indicator
      fun ω ↦ 1 - 4 * (tcClock B 0 b S ω : ℝ)) :=
    (measurable_const.sub (measurable_const.mul hc.coe_nnreal_real)).indicator hX
  have hm3 : Measurable fun ω ↦ (1 - 4 * (S : ℝ)) *
      {ω | (¬ ∃ s ≤ S, b ≤ |0 * s + B s ω|) ∧ 0 * S + B S ω < 0}.indicator (1 : Ω → ℝ) ω :=
    measurable_const.mul (measurable_one.indicator hE)
  have hFm : Measurable F := (hm1.add hm2).add hm3
  have hF : ∀ ω, |F ω| ≤ 1 := by
    intro ω
    have hc0 : (0 : ℝ) ≤ tcClock B 0 b S ω := NNReal.coe_nonneg _
    have hcS : (tcClock B 0 b S ω : ℝ) ≤ S := tcClock_le B 0 b S ω
    rw [abs_le]
    by_cases hit : ∃ s ≤ S, b ≤ |0 * s + B s ω|
    · have h3 : ω ∉ {ω | (¬ ∃ s ≤ S, b ≤ |0 * s + B s ω|) ∧ 0 * S + B S ω < 0} :=
        fun h ↦ h.1 hit
      simp only [hFdef, Set.indicator_of_notMem h3, mul_zero, add_zero]
      by_cases h2 : ω ∈ {ω | (∃ s ≤ S, b ≤ |0 * s + B s ω|) ∧
          0 * tcClock B 0 b S ω + B (tcClock B 0 b S ω) ω = -b}
      · rw [Set.indicator_of_mem h2]
        constructor <;> linarith
      · rw [Set.indicator_of_notMem h2]
        constructor <;> linarith
    · have h2 : ω ∉ {ω | (∃ s ≤ S, b ≤ |0 * s + B s ω|) ∧
          0 * tcClock B 0 b S ω + B (tcClock B 0 b S ω) ω = -b} :=
        fun h ↦ hit h.1
      have hcl : (tcClock B 0 b S ω : ℝ) = S := by rw [tcClock_eq_of_not_hit hit]
      simp only [hFdef, Set.indicator_of_notMem h2, add_zero, hcl]
      by_cases h3 : ω ∈ {ω | (¬ ∃ s ≤ S, b ≤ |0 * s + B s ω|) ∧ 0 * S + B S ω < 0}
      · rw [Set.indicator_of_mem h3]
        simp only [Pi.one_apply]
        constructor <;> linarith
      · rw [Set.indicator_of_notMem h3]
        constructor <;> linarith
  -- `r_TC(v') = 2v' G(2v')`
  have hG : ∀ v' : ℝ, tcRisk P B b S v' = 2 * v' * ∫ ω, F ω ∂(P.tilted fun ω ↦ 2 * v' * B S ω) := by
    intro v'
    have := isProbabilityMeasure_tilted (hB.integrable_exp_mul_eval (2 * v') S)
    have hi1 : Integrable (fun ω ↦ 2 * (tcClock B 0 b S ω : ℝ))
        (P.tilted fun ω ↦ 2 * v' * B S ω) := by
      refine (integrable_const (2 * (S : ℝ))).mono' hm1.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : (tcClock B 0 b S ω : ℝ) ≤ S := tcClock_le B 0 b S ω
      linarith
    have hi2 : Integrable ({ω | (∃ s ≤ S, b ≤ |0 * s + B s ω|) ∧
        0 * tcClock B 0 b S ω + B (tcClock B 0 b S ω) ω = -b}.indicator
        fun ω ↦ 1 - 4 * (tcClock B 0 b S ω : ℝ)) (P.tilted fun ω ↦ 2 * v' * B S ω) := by
      refine (integrable_const (1 : ℝ)).mono' hm2.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      have hc0 : (0 : ℝ) ≤ tcClock B 0 b S ω := NNReal.coe_nonneg _
      have hcS : (tcClock B 0 b S ω : ℝ) ≤ S := tcClock_le B 0 b S ω
      rw [Real.norm_eq_abs, abs_le]
      by_cases h : ω ∈ {ω | (∃ s ≤ S, b ≤ |0 * s + B s ω|) ∧
          0 * tcClock B 0 b S ω + B (tcClock B 0 b S ω) ω = -b}
      · rw [Set.indicator_of_mem h]
        constructor <;> linarith
      · rw [Set.indicator_of_notMem h]
        constructor <;> linarith
    have hi3 : Integrable (fun ω ↦ (1 - 4 * (S : ℝ)) *
        {ω | (¬ ∃ s ≤ S, b ≤ |0 * s + B s ω|) ∧ 0 * S + B S ω < 0}.indicator (1 : Ω → ℝ) ω)
        (P.tilted fun ω ↦ 2 * v' * B S ω) :=
      ((integrable_const (1 : ℝ)).indicator hE).const_mul _
    have hi12 : Integrable (fun ω ↦ 2 * (tcClock B 0 b S ω : ℝ) +
        {ω | (∃ s ≤ S, b ≤ |0 * s + B s ω|) ∧
          0 * tcClock B 0 b S ω + B (tcClock B 0 b S ω) ω = -b}.indicator
        (fun ω ↦ 1 - 4 * (tcClock B 0 b S ω : ℝ)) ω) (P.tilted fun ω ↦ 2 * v' * B S ω) :=
      hi1.add hi2
    rw [tcRisk_eq_tilted hB hBm hBc b S v']
    congr 1
    simp only [hFdef]
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      integral_indicator_one hE]
    rfl
  -- `G(μ) = E_μ[F]`, `G'(μ) = E_μ[F (B_S - μS)]`
  set G : ℝ → ℝ := fun θ ↦ ∫ ω, F ω ∂(P.tilted fun ω ↦ θ * B S ω) with hGdef
  set G' : ℝ → ℝ := fun θ ↦ ∫ ω, F ω * (B S ω - θ * S) ∂(P.tilted fun ω ↦ θ * B S ω)
    with hG'def
  have hGd : HasDerivAt G (G' (2 * v)) (2 * v) :=
    hasDerivAt_integral_tilted hB hBm S hFm hF (2 * v)
  have hGb : |G (2 * v)| ≤ 1 := by
    have := isProbabilityMeasure_tilted (hB.integrable_exp_mul_eval (2 * v) S)
    have h := norm_integral_le_of_norm_le_const (μ := P.tilted fun ω ↦ 2 * v * B S ω)
      (f := F) (C := 1) (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hF ω)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact h
  have hG'b : |G' (2 * v)| ≤ Real.sqrt S := by
    simpa using abs_integral_mul_sub_le hB hBm hS hF (2 * v)
  have hd : HasDerivAt (fun v' ↦ 2 * v' * G (2 * v')) (2 * G (2 * v) + 2 * v * (G' (2 * v) * 2))
      v := by
    have h2 : HasDerivAt (fun v' : ℝ ↦ 2 * v') 2 v := by
      simpa using (hasDerivAt_id v).const_mul (2 : ℝ)
    exact h2.mul (hGd.comp v h2)
  have hfun : tcRisk P B b S = fun v' ↦ 2 * v' * G (2 * v') := funext hG
  refine ⟨2 * G (2 * v) + 2 * v * (G' (2 * v) * 2), hfun ▸ hd.hasDerivWithinAt, ?_⟩
  calc |2 * G (2 * v) + 2 * v * (G' (2 * v) * 2)|
      ≤ |2 * G (2 * v)| + |2 * v * (G' (2 * v) * 2)| := abs_add_le _ _
    _ = 2 * |G (2 * v)| + 4 * v * |G' (2 * v)| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg hv]
        ring
    _ ≤ 2 * 1 + 4 * v * Real.sqrt S := by gcongr
    _ = 2 + 4 * v * Real.sqrt S := by ring

end Incognita.P001
