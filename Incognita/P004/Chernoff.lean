/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.DualMax
public import Incognita.P004.KInfEmpirical
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-! # P004, Lemmas `lem:subopt` and `lem:pa-assumptions`(b): Chernoff bounds at the dual maximiser

For `P ∈ 𝒮` (`semiBoundedLaws`) and `m(P) < μ < 1`, let `λ⋆ = dualMaximiser P μ`,
`V(x) = log (1 - λ⋆ (x - μ))` and `M(η) = E_P e^{η V}`, so that the rate is
`Λ̃(P, μ, u) = sup_{η ∈ [-1, 0]} (η u - log M(η))` (`chernoffRate`).

* `dualMaximiser_mem`, `dualMaximiser_le`: `λ⋆` is a maximiser of the dual function on
  `[0, 1/(1-μ)]` ([INC-P004, Lemma `lem:optimizer`(a)] and the definition of `dualMaximiser`).
* `integrable_exp_mul_log_dualMaximiser`: `e^{η V}` is integrable for `η ∈ [-1, 0]`, being at most
  `1 + e^{-V}` and `E e^{-V} ≤ 1` ([INC-P004, Lemma `lem:optimizer`(c)]).
* `integral_rpow_dualMaximiser`: `E_P[(1 - λ⋆ (X - μ))^η] = M(η)`.
* `measure_kinf_le_le_of_mem_Icc`: the Chernoff bound at one `η ∈ [-1, 0]`, from the weak duality
  `s 𝒦_inf(P̂_s, μ) ≥ ∑_l V(X_l)` ([INC-P004, Lemma `lem:dualfacts`(c)]), Markov's inequality and
  independence.
* `devConst_lt_top`, `devConst_pos`: the constant `C = E[V² e^{V⁻/2}]` of
  [INC-P004, Lemma `lem:pa-assumptions`(b)] is positive and finite, from the pointwise bound
  `V² e^{V⁻/2} ≤ 4 e^V + 8 e^{-V}` (instead of the paper's `λ⋆ |X - μ| + 16/e²`).
* `log_integral_exp_mul_le`: `log M(η) ≤ η 𝒦_inf(P, μ) + η² C/2` for `η ∈ [-1/2, 0]` (Step 6).
* `le_chernoffRate`: `d²/(2C) ≤ Λ̃(P, μ, u)` for `u ≤ 𝒦_inf(P, μ) - d` and `0 < d ≤ C/2`.
* `Incognita.P004.subopt_chernoff` ([INC-P004, Lemma `lem:subopt`]) and
  `Incognita.P004.kinf_lower_deviation` ([INC-P004, Lemma `lem:pa-assumptions`(b)]).

The positivity of the rate in `lem:subopt` is proved by the quadratic bound of Step 6 of the proof
of `lem:pa-assumptions`(b), at `η = -d/C` with `d = min(𝒦_inf(P, μ) - u, C/2)`, instead of the
dominated convergence of Step 4 of the paper's proof; it needs only `P ∈ 𝒮`, since a finite mean
makes `C` finite.
-/

@[expose] public section

open MeasureTheory Set
open Real (exp)

open scoped ENNReal

namespace Incognita.P004

open Incognita.StochasticBandits

variable {P : Measure ℝ} {μ : ℝ}

/-- `λ⋆(P, μ)` lies in `[0, 1/(1-μ)]` and maximises the dual function there, for `P ∈ 𝒮` and
`m(P) < μ < 1` ([INC-P004, Lemma `lem:optimizer`(a)] gives a maximiser). -/
lemma dualMaximiser_spec (hP : P ∈ semiBoundedLaws) (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1) :
    dualMaximiser P μ ∈ Icc 0 (1 / (1 - μ)) ∧
      ∀ lam ∈ Icc 0 (1 / (1 - μ)),
        dualObjective P μ lam ≤ dualObjective P μ (dualMaximiser P μ) := by
  obtain ⟨⟨l, hl, heq⟩, hub⟩ := (dual_max hP hPμ hμ).2.2.2.2.1
  have h : ∃ lam ∈ Icc 0 (1 / (1 - μ)),
      ∀ lam' ∈ Icc 0 (1 / (1 - μ)), dualObjective P μ lam' ≤ dualObjective P μ lam :=
    ⟨l, hl, fun l' hl' ↦ heq ▸ hub ⟨l', hl', rfl⟩⟩
  simp only [dualMaximiser, h, ↓reduceDIte]
  exact h.choose_spec

/-- For `η ∈ [-1, 0]`, `e^{η v} ≤ 1 + e^{-v}`. -/
lemma exp_mul_le_one_add_exp_neg {η v : ℝ} (h1 : -1 ≤ η) (h0 : η ≤ 0) :
    exp (η * v) ≤ 1 + exp (-v) := by
  rcases le_total 0 v with hv | hv
  · have : exp (η * v) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg h0 hv)
    linarith [Real.exp_pos (-v)]
  · have : exp (η * v) ≤ exp (-v) := Real.exp_le_exp.mpr (by nlinarith)
    linarith

/-- `e^{-V}` is integrable at the dual maximiser: `E e^{-V} ≤ 1` ([INC-P004, Lemma
`lem:optimizer`(c)]). -/
lemma integrable_exp_neg_log_dualMaximiser (hP : P ∈ semiBoundedLaws) (hPμ : ∫ x, id x ∂P < μ)
    (hμ : μ < 1) :
    Integrable (fun x ↦ exp (-Real.log (1 - dualMaximiser P μ * (x - μ)))) P := by
  have h1 := (dual_log_integrable hP hPμ hμ (dualMaximiser_spec hP hPμ hμ).1
    (dualMaximiser_spec hP hPμ hμ).2).1
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
  exact h1.trans_lt ENNReal.one_lt_top

/-- `e^{η V}` is integrable at the dual maximiser for `η ∈ [-1, 0]`. -/
lemma integrable_exp_mul_log_dualMaximiser (hP : P ∈ semiBoundedLaws)
    (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1) {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 0) :
    Integrable (fun x ↦ exp (η * Real.log (1 - dualMaximiser P μ * (x - μ)))) P := by
  have := hP.1
  refine Integrable.mono' ((integrable_const 1).add
    (integrable_exp_neg_log_dualMaximiser hP hPμ hμ))
    (by fun_prop : Measurable _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_mul_le_one_add_exp_neg hη.1 hη.2

/-- The expectation in the rate is `M(η) = E_P e^{η V}`: the base `1 - λ⋆ (x - μ)` is positive
`P`-almost surely ([INC-P004, Lemma `lem:optimizer`(b)]). -/
lemma integral_rpow_dualMaximiser (hP : P ∈ semiBoundedLaws) (hPμ : ∫ x, id x ∂P < μ)
    (hμ : μ < 1) (η : ℝ) :
    ∫ x, (1 - dualMaximiser P μ * (x - μ)) ^ η ∂P =
      ∫ x, exp (η * Real.log (1 - dualMaximiser P μ * (x - μ))) ∂P := by
  have hpos := (dual_maximiser hP hPμ hμ (dualMaximiser_spec hP hPμ hμ).1
    (dualMaximiser_spec hP hPμ hμ).2).2.2.1
  refine integral_congr_ae ?_
  filter_upwards [hpos] with x hx
  rw [Real.rpow_def_of_pos hx, mul_comm]

section Chernoff

open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]

/-- **The Chernoff bound at one `η ∈ [-1, 0]`** [INC-P004, proof of Lemma `lem:subopt`, Step 2]: for
`X_0, X_1, …` independent of law `P ∈ 𝒮`, `m(P) < μ < 1` and `s ≥ 1`,
`Pr(𝒦_inf(P̂_s, μ) ≤ u) ≤ e^{-s (η u - log M(η))}`. Almost surely the samples are at most `1` and
the factors `1 - λ⋆ (X_l - μ)` positive, and then `∑_{l < s} V(X_l) ≤ s 𝒦_inf(P̂_s, μ)` by
[INC-P004, Lemma `lem:dualfacts`(c)] at `λ⋆`; Markov's inequality for `e^{η ∑ V(X_l)}` and
independence conclude. The samples are replaced by measurable versions (`HasLaw` gives only
almost everywhere measurability). -/
lemma measure_kinf_le_le_of_mem_Icc (hP : P ∈ semiBoundedLaws) {X : ℕ → Ω → ℝ}
    (hX : ∀ n, HasLaw (X n) P Pr) (hind : iIndepFun X Pr) (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1)
    {s : ℕ} (hs : 1 ≤ s) (u : ℝ) {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 0) :
    Pr {ω | ((LMLExplore.Bandits.dInf semiBoundedLaws
          ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (X l ω)) μ : ℝ≥0∞) : EReal) ≤
          (u : EReal)} ≤
      ENNReal.ofReal (exp (-(s * (η * u -
        Real.log (∫ x, exp (η * Real.log (1 - dualMaximiser P μ * (x - μ))) ∂P))))) := by
  set lam := dualMaximiser P μ with hlam
  set V : ℝ → ℝ := fun x ↦ Real.log (1 - lam * (x - μ)) with hV
  have hVm : Measurable V := by fun_prop
  -- measurable versions of the samples
  set Y : ℕ → Ω → ℝ := fun l ↦ (hX l).aemeasurable.mk (X l) with hY
  have hYm : ∀ l, Measurable (Y l) := fun l ↦ (hX l).aemeasurable.measurable_mk
  have hXY : ∀ l, X l =ᵐ[Pr] Y l := fun l ↦ (hX l).aemeasurable.ae_eq_mk
  have hYlaw : ∀ l, HasLaw (Y l) P Pr := fun l ↦ (hX l).congr (hXY l).symm
  have hYind : iIndepFun Y Pr := (iIndepFun_congr hXY).1 hind
  set W : ℕ → Ω → ℝ := fun l ω ↦ V (Y l ω) with hW
  have hWm : ∀ l, Measurable (W l) := fun l ↦ hVm.comp (hYm l)
  have hWind : iIndepFun W Pr := hYind.comp (fun _ y ↦ V y) fun _ ↦ hVm
  have hspec := dualMaximiser_spec hP hPμ hμ
  have hpos := (dual_maximiser hP hPμ hμ hspec.1 hspec.2).2.2.1
  -- almost surely, `X = Y`, the samples are at most `1` and the factors are positive
  have hgood : ∀ᵐ ω ∂Pr, ∀ l, X l ω = Y l ω ∧ Y l ω ≤ 1 ∧ 0 < 1 - lam * (Y l ω - μ) := by
    rw [ae_all_iff]
    intro l
    have h1' : ∀ᵐ x ∂(Pr.map (Y l)), x ≤ 1 := by rw [(hYlaw l).map_eq]; exact hP.2.1
    have h2' : ∀ᵐ x ∂(Pr.map (Y l)), 0 < 1 - lam * (x - μ) := by
      rw [(hYlaw l).map_eq]; exact hpos
    have h1 : ∀ᵐ ω ∂Pr, Y l ω ≤ 1 := ae_of_ae_map (hYm l).aemeasurable h1'
    have h2 : ∀ᵐ ω ∂Pr, 0 < 1 - lam * (Y l ω - μ) := ae_of_ae_map (hYm l).aemeasurable h2'
    filter_upwards [hXY l, h1, h2] with ω h0 h1 h2
    exact ⟨h0, h1, h2⟩
  -- weak duality on the event
  have hsub : {ω | ((LMLExplore.Bandits.dInf semiBoundedLaws
          ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (X l ω)) μ : ℝ≥0∞) : EReal) ≤
          (u : EReal)} ≤ᵐ[Pr] {ω | ∑ l ∈ Finset.range s, W l ω ≤ s * u} := by
    filter_upwards [hgood] with ω hω hE
    rw [Finset.sum_congr rfl fun l _ ↦ by rw [(hω l).1]] at hE
    obtain ⟨hfin, hgr⟩ := kinf_empirical_dual hμ hs (x := fun l ↦ Y l ω) fun l _ ↦ (hω l).2.1
    have hprod := hgr.2 ⟨lam, hspec.1, rfl⟩
    rw [← EReal.coe_ennreal_toReal hfin, EReal.coe_le_coe_iff] at hE
    have hpp : 0 < ∏ l ∈ Finset.range s, (1 - lam * (Y l ω - μ)) :=
      Finset.prod_pos fun l _ ↦ (hω l).2.2
    calc ∑ l ∈ Finset.range s, W l ω
        = Real.log (∏ l ∈ Finset.range s, (1 - lam * (Y l ω - μ))) :=
          (Real.log_prod fun l _ ↦ (hω l).2.2.ne').symm
      _ ≤ Real.log (exp (s * (LMLExplore.Bandits.dInf semiBoundedLaws
            ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (Y l ω)) μ).toReal)) :=
          Real.log_le_log hpp hprod
      _ ≤ s * u := by
          rw [Real.log_exp]
          exact mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg s)
  refine (measure_mono_ae hsub).trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Markov's inequality and independence
  have hint : ∀ l ∈ Finset.range s, Integrable (fun ω ↦ exp (η * W l ω)) Pr := fun l _ ↦
    (hYlaw l).integrable_comp (integrable_exp_mul_log_dualMaximiser hP hPμ hμ hη)
  have hsumint := hWind.integrable_exp_mul_sum hWm hint
  simp only [Finset.sum_apply] at hsumint
  have hch := measure_le_le_exp_mul_mgf (X := fun ω ↦ ∑ l ∈ Finset.range s, W l ω) (μ := Pr)
    (s * u) hη.2 hsumint
  have hfun : (fun ω ↦ ∑ l ∈ Finset.range s, W l ω) = ∑ l ∈ Finset.range s, W l := by
    ext ω
    simp
  rw [hfun, hWind.mgf_sum hWm] at hch
  have hmgf : ∀ l, mgf (W l) Pr η = ∫ x, exp (η * V x) ∂P := fun l ↦
    (hYlaw l).integral_comp (f := fun x ↦ exp (η * V x)) (by fun_prop)
  simp only [hmgf, Finset.prod_const, Finset.card_range] at hch
  refine hch.trans (le_of_eq ?_)
  have hM : 0 < ∫ x, exp (η * V x) ∂P := by
    have := hP.1
    exact integral_exp_pos (integrable_exp_mul_log_dualMaximiser hP hPμ hμ hη)
  have hpow : (∫ x, exp (η * V x) ∂P) ^ s = exp (s * Real.log (∫ x, exp (η * V x) ∂P)) := by
    rw [Real.exp_natCast_mul, Real.exp_log hM]
  rw [hpow, ← Real.exp_add]
  congr 1
  ring

/-- **The Chernoff bound** [INC-P004, proof of Lemma `lem:subopt`, Step 2]:
`ℙ(𝒦_inf(P̂_s, μ) ≤ u) ≤ e^{-s Λ̃(P, μ, u)}`, the infimum over `η ∈ [-1, 0]` of the bounds of
`measure_kinf_le_le_of_mem_Icc`. -/
lemma measure_kinf_le_le_chernoffRate (hP : P ∈ semiBoundedLaws) {X : ℕ → Ω → ℝ}
    (hX : ∀ n, HasLaw (X n) P Pr) (hind : iIndepFun X Pr) (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1)
    {s : ℕ} (hs : 1 ≤ s) (u : ℝ) :
    Pr {ω | ((LMLExplore.Bandits.dInf semiBoundedLaws
          ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (X l ω)) μ : ℝ≥0∞) : EReal) ≤
          (u : EReal)} ≤
      ENNReal.ofReal (exp (-(s * chernoffRate P μ u))) := by
  set E := {ω | ((LMLExplore.Bandits.dInf semiBoundedLaws
          ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range s, Measure.dirac (X l ω)) μ : ℝ≥0∞) : EReal) ≤
          (u : EReal)} with hE
  have hpt : Pr E ≠ ⊤ := measure_ne_top _ _
  rcases eq_or_ne (Pr E) 0 with h0 | h0
  · rw [h0]
    exact bot_le
  have hp0 : 0 < (Pr E).toReal := ENNReal.toReal_pos h0 hpt
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  rw [ENNReal.le_ofReal_iff_toReal_le hpt (Real.exp_pos _).le]
  have hbound : chernoffRate P μ u * s ≤ -Real.log (Pr E).toReal := by
    rw [← le_div_iff₀ hs0]
    unfold chernoffRate
    have : Nonempty (Icc (-1 : ℝ) 0) := ⟨⟨0, by norm_num, le_rfl⟩⟩
    refine ciSup_le fun η ↦ ?_
    rw [integral_rpow_dualMaximiser hP hPμ hμ, le_div_iff₀ hs0]
    have h := ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
      (measure_kinf_le_le_of_mem_Icc hP hX hind hPμ hμ hs u η.property)
    have h' := Real.log_le_log hp0 h
    rw [Real.log_exp] at h'
    linarith
  calc (Pr E).toReal = exp (Real.log (Pr E).toReal) := (Real.exp_log hp0).symm
    _ ≤ exp (-(s * chernoffRate P μ u)) := by
      rw [Real.exp_le_exp]
      linarith

end Chernoff

/-! ### The constant `C` and the quadratic bound on the log-moment -/

/-- For `y > 0`, `(log y)² e^{(log y)⁻/2} ≤ 4 y + 8/y`: for `y ≥ 1`, `log y ≤ 2 √y`; for `y < 1`,
with `w = -log y > 0`, `w² ≤ 8 e^{w/2}` and `e^w = 1/y`. -/
lemma sq_log_mul_exp_le {y : ℝ} (hy : 0 < y) :
    Real.log y ^ 2 * exp (max (-Real.log y) 0 / 2) ≤ 4 * y + 8 * y⁻¹ := by
  have hyi : 0 < y⁻¹ := inv_pos.mpr hy
  rcases le_total 1 y with h1 | h1
  · have hl : 0 ≤ Real.log y := Real.log_nonneg h1
    have hmax : max (-Real.log y) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, zero_div, Real.exp_zero, mul_one]
    have h := Real.log_le_rpow_div hy.le (by norm_num : (0 : ℝ) < 1 / 2)
    have hsq : (y ^ (1 / 2 : ℝ)) ^ 2 = y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
      norm_num
    have h2 : Real.log y ^ 2 ≤ (y ^ (1 / 2 : ℝ) / (1 / 2)) ^ 2 := pow_le_pow_left₀ hl h 2
    rw [div_pow, hsq] at h2
    nlinarith
  · have hl : Real.log y ≤ 0 := Real.log_nonpos hy.le h1
    set w := -Real.log y with hw
    have hw0 : 0 ≤ w := by linarith
    have hmax : max w 0 = w := max_eq_left hw0
    rw [hmax, show Real.log y ^ 2 = w ^ 2 by rw [hw]; ring]
    have hq := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ w / 2)
    have he : exp (w / 2) * exp (w / 2) = y⁻¹ := by
      rw [← Real.exp_add, add_halves, hw, Real.exp_neg, Real.exp_log hy]
    have hw2 : w ^ 2 ≤ 8 * exp (w / 2) := by nlinarith
    have hpos := Real.exp_pos (w / 2)
    nlinarith

/-- For `η ∈ [-1/2, 0]`, `e^{η v} ≤ 1 + η v + η²/2 · v² e^{v⁻/2}` [INC-P004, proof of Lemma
`lem:pa-assumptions`, Step 6], from `e^y ≤ 1 + y + y²/2` for `y ≤ 0` and
`e^y ≤ 1 + y + y²/2 · e^{|y|}`, with `|η v| ≤ v⁻/2` when `v ≤ 0`. -/
lemma exp_mul_le_one_add_add_sq {η v : ℝ} (h1 : -1 / 2 ≤ η) (h0 : η ≤ 0) :
    exp (η * v) ≤ 1 + η * v + η ^ 2 / 2 * (v ^ 2 * exp (max (-v) 0 / 2)) := by
  rcases le_total 0 v with hv | hv
  · have h := Real.exp_le_one_add_add_sq_div_two_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h0 hv)
    have he : 1 ≤ exp (max (-v) 0 / 2) := Real.one_le_exp (by positivity)
    have hsq : 0 ≤ η ^ 2 / 2 * v ^ 2 := by positivity
    nlinarith
  · have h := Real.exp_le_one_add_add_sq_div_two_mul_exp_abs (η * v)
    have hab : |η * v| ≤ max (-v) 0 / 2 := by
      rw [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos h0 hv), max_eq_left (by linarith)]
      nlinarith
    have he := Real.exp_le_exp.mpr hab
    have hsq : 0 ≤ (η * v) ^ 2 / 2 := by positivity
    calc exp (η * v) ≤ 1 + η * v + (η * v) ^ 2 / 2 * exp |η * v| := h
      _ ≤ 1 + η * v + (η * v) ^ 2 / 2 * exp (max (-v) 0 / 2) := by gcongr
      _ = _ := by ring

/-- The constant `C = E[V² e^{V⁻/2}]` of [INC-P004, Lemma `lem:pa-assumptions`(b)] is finite for
`P ∈ 𝒮` and `m(P) < μ < 1`: `V² e^{V⁻/2} ≤ 4 e^V + 8 e^{-V}` (`sq_log_mul_exp_le`), and
`e^V = 1 - λ⋆ (X - μ)` and `e^{-V}` are integrable. -/
lemma devConst_lt_top (hP : P ∈ semiBoundedLaws) (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1) :
    ∫⁻ x, ENNReal.ofReal (Real.log (1 - dualMaximiser P μ * (x - μ)) ^ 2 *
      exp (max (-Real.log (1 - dualMaximiser P μ * (x - μ))) 0 / 2)) ∂P < ⊤ := by
  set lam := dualMaximiser P μ with hlam
  have hspec := dualMaximiser_spec hP hPμ hμ
  have hpos := (dual_maximiser hP hPμ hμ hspec.1 hspec.2).2.2.1
  have hY : Integrable (fun x ↦ 1 - lam * (x - μ)) P := by
    have := hP.1
    exact (integrable_const 1).sub ((hP.2.2.sub (integrable_const μ)).const_mul lam)
  have hg : Integrable (fun x ↦ 4 * (1 - lam * (x - μ)) +
      8 * exp (-Real.log (1 - lam * (x - μ)))) P :=
    (hY.const_mul 4).add ((integrable_exp_neg_log_dualMaximiser hP hPμ hμ).const_mul 8)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hg.lintegral_lt_top
  filter_upwards [hpos] with x hx
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_neg, Real.exp_log hx]
  exact sq_log_mul_exp_le hx

/-- The constant `C` is positive [INC-P004, proof of Lemma `lem:pa-assumptions`, Step 5]: otherwise
`V = 0` almost surely and `𝒦_inf(P, μ) = E V = 0`, against [INC-P004, Lemma
`lem:optimizer`(a)]. -/
lemma devConst_pos (hP : P ∈ semiBoundedLaws) (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1) :
    0 < ∫⁻ x, ENNReal.ofReal (Real.log (1 - dualMaximiser P μ * (x - μ)) ^ 2 *
      exp (max (-Real.log (1 - dualMaximiser P μ * (x - μ))) 0 / 2)) ∂P := by
  have hspec := dualMaximiser_spec hP hPμ hμ
  obtain ⟨-, -, hV⟩ := dual_log_integrable hP hPμ hμ hspec.1 hspec.2
  have hmax := dual_max hP hPμ hμ
  have hK : 0 < (LMLExplore.Bandits.dInf semiBoundedLaws P μ).toReal :=
    ENNReal.toReal_pos hmax.2.2.2.2.2.1.ne' hmax.2.2.2.2.2.2.ne
  rw [pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff (by fun_prop)] at h0
  have hz : (fun x ↦ Real.log (1 - dualMaximiser P μ * (x - μ))) =ᵐ[P] 0 := by
    filter_upwards [h0] with x hx
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx ⊢
    have he := Real.exp_pos (max (-Real.log (1 - dualMaximiser P μ * (x - μ))) 0 / 2)
    have hsq : Real.log (1 - dualMaximiser P μ * (x - μ)) ^ 2 ≤ 0 := by
      by_contra hc
      push Not at hc
      linarith [mul_pos hc he]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm hsq (sq_nonneg _))
  rw [integral_congr_ae hz] at hV
  simp only [Pi.zero_apply, integral_zero] at hV
  linarith

/-- **A quadratic bound on the log-moment** [INC-P004, proof of Lemma `lem:pa-assumptions`, Step 6]:
for `η ∈ [-1/2, 0]`, `log M(η) ≤ η 𝒦_inf(P, μ) + η² C/2`, by `exp_mul_le_one_add_add_sq`,
`E V = 𝒦_inf(P, μ)` ([INC-P004, Lemma `lem:optimizer`(c)]) and `log z ≤ z - 1`. -/
lemma log_integral_exp_mul_le (hP : P ∈ semiBoundedLaws) (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1)
    {η : ℝ} (h1 : -1 / 2 ≤ η) (h0 : η ≤ 0) :
    Real.log (∫ x, exp (η * Real.log (1 - dualMaximiser P μ * (x - μ))) ∂P) ≤
      η * (LMLExplore.Bandits.dInf semiBoundedLaws P μ).toReal + η ^ 2 / 2 *
        (∫⁻ x, ENNReal.ofReal (Real.log (1 - dualMaximiser P μ * (x - μ)) ^ 2 *
          exp (max (-Real.log (1 - dualMaximiser P μ * (x - μ))) 0 / 2)) ∂P).toReal := by
  have := hP.1
  set V : ℝ → ℝ := fun x ↦ Real.log (1 - dualMaximiser P μ * (x - μ)) with hV
  have hspec := dualMaximiser_spec hP hPμ hμ
  obtain ⟨-, hVi, hVK⟩ := dual_log_integrable hP hPμ hμ hspec.1 hspec.2
  have hη : η ∈ Icc (-1 : ℝ) 0 := ⟨by linarith, h0⟩
  have hMi := integrable_exp_mul_log_dualMaximiser hP hPμ hμ hη
  have hM : 0 < ∫ x, exp (η * V x) ∂P := integral_exp_pos hMi
  set F : ℝ → ℝ := fun x ↦ V x ^ 2 * exp (max (-V x) 0 / 2) with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hFm : Measurable F := by fun_prop
  have hFi : Integrable F P := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hF0)]
    exact devConst_lt_top hP hPμ hμ
  have hFC : ∫ x, F x ∂P = (∫⁻ x, ENNReal.ofReal (F x) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hFm.aestronglyMeasurable
  have hle : ∫ x, exp (η * V x) ∂P ≤ ∫ x, (1 + η * V x + η ^ 2 / 2 * F x) ∂P :=
    integral_mono hMi (((integrable_const 1).add (hVi.const_mul η)).add (hFi.const_mul _))
      fun x ↦ exp_mul_le_one_add_add_sq h1 h0
  have hA : Integrable (fun x ↦ 1 + η * V x) P := (integrable_const 1).add (hVi.const_mul η)
  have hB : Integrable (fun x ↦ η ^ 2 / 2 * F x) P := hFi.const_mul _
  have hcalc : ∫ x, (1 + η * V x + η ^ 2 / 2 * F x) ∂P =
      1 + η * (LMLExplore.Bandits.dInf semiBoundedLaws P μ).toReal +
        η ^ 2 / 2 * ∫ x, F x ∂P := by
    rw [integral_add hA hB, integral_add (integrable_const 1) (hVi.const_mul η),
      integral_const_mul, integral_const_mul, hVK]
    simp
  rw [hcalc, hFC] at hle
  have := Real.log_le_sub_one_of_pos hM
  linarith

/-- **Jensen's inequality** for the log-moment: `η 𝒦_inf(P, μ) ≤ log M(η)` for `η ∈ [-1, 0]`
(`E V = 𝒦_inf(P, μ)`, [INC-P004, Lemma `lem:optimizer`(c)]). It bounds the rate above. -/
lemma mul_le_log_integral_exp_mul (hP : P ∈ semiBoundedLaws) (hPμ : ∫ x, id x ∂P < μ)
    (hμ : μ < 1) {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 0) :
    η * (LMLExplore.Bandits.dInf semiBoundedLaws P μ).toReal ≤
      Real.log (∫ x, exp (η * Real.log (1 - dualMaximiser P μ * (x - μ))) ∂P) := by
  have := hP.1
  have hspec := dualMaximiser_spec hP hPμ hμ
  obtain ⟨-, hVi, hVK⟩ := dual_log_integrable hP hPμ hμ hspec.1 hspec.2
  have hMi := integrable_exp_mul_log_dualMaximiser hP hPμ hμ hη
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all P fun x ↦ mem_univ (η * Real.log (1 - dualMaximiser P μ * (x - μ))))
    (hVi.const_mul η) hMi
  rw [integral_const_mul, hVK] at hJ
  have h := Real.log_le_log (Real.exp_pos _) hJ
  rwa [Real.log_exp] at h

/-- **The rate is at least `d²/(2C)`** [INC-P004, proof of Lemma `lem:pa-assumptions`, Step 7]: for
`0 < d ≤ C/2` and `u ≤ 𝒦_inf(P, μ) - d`, the value of the supremum at `η = -d/C`
(`log_integral_exp_mul_le`); the supremum is bounded above by `|u| + 𝒦_inf(P, μ)`
(`mul_le_log_integral_exp_mul`). -/
lemma le_chernoffRate (hP : P ∈ semiBoundedLaws) (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1) {d u : ℝ}
    (hd : 0 < d)
    (hdC : d ≤ (∫⁻ x, ENNReal.ofReal (Real.log (1 - dualMaximiser P μ * (x - μ)) ^ 2 *
          exp (max (-Real.log (1 - dualMaximiser P μ * (x - μ))) 0 / 2)) ∂P).toReal / 2)
    (hu : u ≤ (LMLExplore.Bandits.dInf semiBoundedLaws P μ).toReal - d) :
    d ^ 2 / (2 * (∫⁻ x, ENNReal.ofReal (Real.log (1 - dualMaximiser P μ * (x - μ)) ^ 2 *
          exp (max (-Real.log (1 - dualMaximiser P μ * (x - μ))) 0 / 2)) ∂P).toReal) ≤
      chernoffRate P μ u := by
  set C := (∫⁻ x, ENNReal.ofReal (Real.log (1 - dualMaximiser P μ * (x - μ)) ^ 2 *
    exp (max (-Real.log (1 - dualMaximiser P μ * (x - μ))) 0 / 2)) ∂P).toReal with hC
  set K := (LMLExplore.Bandits.dInf semiBoundedLaws P μ).toReal with hK
  have hC0 : 0 < C := by linarith
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  set η := -d / C with hη
  have hη1 : -1 / 2 ≤ η := by
    have : d / C ≤ 1 / 2 := by rw [div_le_iff₀ hC0]; linarith
    have h2 : -d / C = -(d / C) := neg_div C d
    rw [hη, h2]
    linarith
  have hη0 : η ≤ 0 := by rw [hη, neg_div]; exact neg_nonpos.mpr (div_pos hd hC0).le
  unfold chernoffRate
  have hbdd : BddAbove (range fun η : Icc (-1 : ℝ) 0 ↦
      ((η : ℝ) * u - Real.log (∫ x, (1 - dualMaximiser P μ * (x - μ)) ^ (η : ℝ) ∂P))) := by
    refine ⟨|u| + K, ?_⟩
    rintro _ ⟨η', rfl⟩
    simp only
    rw [integral_rpow_dualMaximiser hP hPμ hμ]
    have hJ := mul_le_log_integral_exp_mul hP hPμ hμ η'.property
    have h1 := η'.property.1
    have h2 := η'.property.2
    have hu1 : (η' : ℝ) * u ≤ |u| := by
      rcases le_total 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0]; nlinarith
      · rw [abs_of_nonpos hu0]; nlinarith
    nlinarith
  refine le_trans ?_ (le_ciSup hbdd ⟨η, by linarith, hη0⟩)
  simp only
  rw [integral_rpow_dualMaximiser hP hPμ hμ]
  have hq := log_integral_exp_mul_le hP hPμ hμ hη1 hη0
  have hηu : η * (K - d) ≤ η * u := mul_le_mul_of_nonpos_left hu hη0
  have hval : η * (K - d) - (η * K + η ^ 2 / 2 * C) = d ^ 2 / (2 * C) := by
    rw [hη]
    field_simp
    ring
  linarith

/-- [INC-P004, Lemma `lem:subopt`] Let `P ∈ 𝒮` with `m(P) < μ < 1`, `s ≥ 1`, and let `P̂_s` be the
empirical law of `X_1, …, X_s`, i.i.d. of law `P`. Then, for every `u ∈ ℝ`,
`ℙ(𝒦_inf(P̂_s, μ) ≤ u) ≤ e^{-s Λ̃(P, μ, u)}`. Moreover `Λ̃(P, μ, u) > 0` for every
`u < 𝒦_inf(P, μ)`.

The bound is `measure_kinf_le_le_chernoffRate`. The positivity follows from `le_chernoffRate` with
`d = min(𝒦_inf(P, μ) - u, C/2)`, by the quadratic bound of Step 6 of the proof of
[INC-P004, Lemma `lem:pa-assumptions`(b)] instead of the dominated convergence of Step 4 of the
paper's proof. -/
theorem subopt_chernoff {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {P : MeasureTheory.Measure ℝ} (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws)
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ)
    (hind : ProbabilityTheory.iIndepFun X ℙ)
    {μ : ℝ} (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1) {s : ℕ} (hs : 1 ≤ s) :
    (∀ u : ℝ, ℙ {ω | ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
          ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (X l ω)) μ :
            ENNReal) : EReal) ≤ (u : EReal)} ≤
        ENNReal.ofReal (Real.exp (-(s * Incognita.StochasticBandits.chernoffRate P μ u)))) ∧
      ∀ u : ℝ,
        u < (LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ).toReal →
          0 < Incognita.StochasticBandits.chernoffRate P μ u := by
  refine ⟨measure_kinf_le_le_chernoffRate hP hX hind hPμ hμ hs, fun u hu ↦ ?_⟩
  have hC0 := ENNReal.toReal_pos (devConst_pos hP hPμ hμ).ne' (devConst_lt_top hP hPμ hμ).ne
  set C := (∫⁻ x, ENNReal.ofReal (Real.log (1 - dualMaximiser P μ * (x - μ)) ^ 2 *
    exp (max (-Real.log (1 - dualMaximiser P μ * (x - μ))) 0 / 2)) ∂P).toReal with hC
  set K := (LMLExplore.Bandits.dInf semiBoundedLaws P μ).toReal with hK
  have hd : 0 < min (K - u) (C / 2) := lt_min (by linarith) (by linarith)
  refine lt_of_lt_of_le (div_pos (pow_pos hd 2) (by linarith)) (le_chernoffRate hP hPμ hμ hd
    (min_le_right _ _) ?_)
  linarith [min_le_left (K - u) (C / 2)]

/-- [INC-P004, Lemma `lem:pa-assumptions`(b)] Let `P ∈ ℳ_1`, let `X_1, X_2, …` be i.i.d. of law
`P`, and `P̂_n = P̂[X_{1:n}]`. Let `m(P) < μ < 1`, `λ⋆ = λ⋆(P, μ)`,
`V = log (1 - λ⋆ (X_1 - μ))` and `C = E[V² e^{V⁻/2}]`. Then `0 < C < ∞`, and for every `n ≥ 1`
and every `d ∈ (0, C/2]`, `ℙ(𝒦_inf(P̂_n, μ) ≤ 𝒦_inf(P, μ) - d) ≤ exp(-n d² / (2C))`.

Steps 5–7 of the paper's proof: `devConst_pos`, `devConst_lt_top` (with the bound
`V² e^{V⁻/2} ≤ 4 e^V + 8 e^{-V}`), `le_chernoffRate` and the Chernoff bound of `lem:subopt`
(`measure_kinf_le_le_chernoffRate`). Only `P ∈ 𝒮` is used: `P ≠ δ_1` follows from `m(P) < μ < 1`
and is not needed. -/
theorem kinf_lower_deviation {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 1 \
      {MeasureTheory.Measure.dirac 1})
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ)
    (hind : ProbabilityTheory.iIndepFun X ℙ)
    {μ : ℝ} (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1) {C : ENNReal}
    (hC : C = ∫⁻ x, ENNReal.ofReal
      (Real.log (1 - Incognita.StochasticBandits.dualMaximiser P μ * (x - μ)) ^ 2 *
        Real.exp (max (-Real.log (1 - Incognita.StochasticBandits.dualMaximiser P μ * (x - μ)))
          0 / 2)) ∂P) :
    0 < C ∧ C < ⊤ ∧
      ∀ n : ℕ, 1 ≤ n → ∀ d : ℝ, 0 < d → d ≤ C.toReal / 2 →
        ℙ {ω | ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
            ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω)) μ :
              ENNReal) : EReal) ≤
            (((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ).toReal -
              d : ℝ) : EReal)} ≤
          ENNReal.ofReal (Real.exp (-(n * d ^ 2 / (2 * C.toReal)))) := by
  have hS : P ∈ semiBoundedLaws := hP.1.1
  subst hC
  refine ⟨devConst_pos hS hPμ hμ, devConst_lt_top hS hPμ hμ, fun n hn d hd hdC ↦ ?_⟩
  refine (measure_kinf_le_le_chernoffRate hS hX hind hPμ hμ hn _).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have h := le_chernoffRate hS hPμ hμ hd hdC le_rfl
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [mul_div_assoc]
  exact neg_le_neg (mul_le_mul_of_nonneg_left h hn0)

end Incognita.P004
