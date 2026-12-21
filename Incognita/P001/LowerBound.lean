/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TransferCoupling
public import Incognita.P001.TransferPerturbationCoupling
public import Incognita.P001.FourLocal
public import Incognita.P001.Translate
public import Incognita.P001.ExamplesGaussianBox

/-! # P001, `thm:main`(i): the lower bound under (R2)

The frozen statement `Incognita.Statements.P001.lower_bound` [INC-P001, Theorem `thm:main`(i)]:
if `𝒞` satisfies (R2) with the constant `σ̄`, then `liminf_T R⋆_{K,𝒞}(T)/√T ≥ σ̄ V_K`, in eventual
form. The proof follows the paper's (Appendix `sec:app-low-main`):

* Step 1, one law `ν₀` and one box `[-M, M]^K`: `liminf_T R⋆(T)/√T ≥ s V_K([-M, M]^K)` for every
  `s` below the standard deviation of `ν₀`. When `𝒞` contains an exponential family through `ν₀`
  (`eventually_le_minimaxRegret_expFamily`), Theorem `thm:lowEF`(ii) (`transfer_expFamily`), on the
  box itself (both sides) or on its translate by `∓M` (one side; Proposition `prop:four`(c),
  `four_translate`). When `𝒞` contains the bounded perturbations of `ν₀`
  (`eventually_le_minimaxRegret_perturbations`), Proposition `prop:lowtilt`
  (`transfer_perturbation`) with the truncated perturbation `g_L` of the paper
  (`exists_perturbation`).
* Step 2: the boxes exhaust `V_K` (Proposition `prop:four`(b), `four_local`), and `s ↑ σ̄`.

`eventually_mul_sqrt_le` turns a bound `√T a_T (V - e_T) ≤ R_T` with `a_T → a > 0` and `e_T → 0`
into the eventual form `c √T ≤ R_T` for every `c < a V`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

/-- `(c / T)^p → 0` along the integers, for `p > 0`. -/
lemma tendsto_div_natCast_rpow (c : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun T : ℕ ↦ (c / T) ^ p) atTop (𝓝 0) := by
  have h := ((Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto).comp
    (tendsto_const_div_atTop_nhds_zero_nat c)
  simpa [Function.comp_def, Real.zero_rpow hp.ne'] using h

/-- `√(c / T) → 0` along the integers. -/
lemma tendsto_sqrt_div_natCast (c : ℝ) :
    Tendsto (fun T : ℕ ↦ Real.sqrt (c / T)) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat c)
  rwa [Real.sqrt_zero] at h

/-- `c / (a √T) → 0` along the integers, for `a > 0`. -/
lemma tendsto_div_mul_sqrt_natCast (c : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T : ℕ ↦ c / (a * Real.sqrt T)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha)

/-- From a lower bound `√T · a_T (V - e_T) ≤ R_T` (eventually), with `a_T → a > 0` and `e_T → 0`,
to the eventual form of `liminf_T R_T/√T ≥ a V`: `c √T ≤ R_T` eventually, for every `c < a V`. -/
lemma eventually_mul_sqrt_le {R : ℕ → ℝ≥0∞} {V : ℝ≥0∞} {a : ℝ} (ha : 0 < a) {f e : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (he : Tendsto e atTop (𝓝 0))
    (hR : ∀ᶠ T : ℕ in atTop,
      ENNReal.ofReal (Real.sqrt T) * (ENNReal.ofReal (f T) * (V - ENNReal.ofReal (e T))) ≤ R T)
    {c : ℝ≥0∞} (hc : c < ENNReal.ofReal a * V) :
    ∀ᶠ T : ℕ in atTop, c * ENNReal.ofReal (Real.sqrt T) ≤ R T := by
  have hV : Tendsto (fun T ↦ V - ENNReal.ofReal (e T)) atTop (𝓝 V) := by
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := V)) (ENNReal.tendsto_ofReal he)
      (Or.inr ENNReal.ofReal_ne_top)
  have ht : Tendsto (fun T ↦ ENNReal.ofReal (f T) * (V - ENNReal.ofReal (e T))) atTop
      (𝓝 (ENNReal.ofReal a * V)) :=
    ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal hf) (Or.inl (by simpa using ha)) hV
      (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [ht.eventually (lt_mem_nhds hc), hR] with T hT hRT
  rw [mul_comm]
  exact (mul_le_mul_right hT.le _).trans hRT

/-- A compact set of local instances containing a point of positive norm has a positive maximal
norm `H`. -/
lemma sSup_norm_pos {α : Type*} [Fintype α] {S : Set (α → ℝ)} (hS : IsCompact S) {h : α → ℝ}
    (hh : h ∈ S) (hpos : 0 < ‖h‖) : 0 < sSup ((fun h : α → ℝ ↦ ‖h‖) '' S) :=
  hpos.trans_le (le_csSup (hS.image continuous_norm).bddAbove ⟨h, hh, rfl⟩)

/-- **Step 1 of the proof of [INC-P001, Theorem `thm:main`(i)], Cases 1 and 2, on a set `S`.** Let
`ν₀` be a probability measure, not a.e. constant, with `0 ∈ int Θ` (`Θ` the natural parameter
space of `θ ↦ ν₀.expFamily id θ`), and `σ := ψ''(0)^{1/2} > 0`. If `S` is compact with positive
maximal norm and the instances `(ν_{h_k/(σ √T)})_k`, `h ∈ S`, are eventually in `𝒞^K`, then
`c √T ≤ R⋆_{K,𝒞}(T)` eventually, for every `c < σ V_K(S)`: Theorem `thm:lowEF`(ii)
(`transfer_expFamily`, with `ϱ = ν₀` and `θ₀ = 0`), and `η_T, ε_T → 0`. -/
lemma eventually_le_minimaxRegret_of_expFamily {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {C : Set (Measure ℝ)} {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀]
    (h0 : 0 ∈ interior (integrableExpSet id ν₀)) (hρ : ∀ a : ℝ, ¬ ∀ᵐ x ∂ν₀, x = a)
    (hσ0 : 0 < iteratedDeriv 2 (cgf id ν₀) 0)
    {S : Set (α → ℝ)} (hS : IsCompact S) (hH0 : 0 < sSup ((fun h : α → ℝ ↦ ‖h‖) '' S))
    (hC : ∀ᶠ T : ℕ in atTop, ∀ h ∈ S, ∀ k : α, ν₀.expFamily id
      (0 + h k / (Real.sqrt (iteratedDeriv 2 (cgf id ν₀) 0) * Real.sqrt T)) ∈ C)
    {c : ℝ≥0∞}
    (hc : c < ENNReal.ofReal (Real.sqrt (iteratedDeriv 2 (cgf id ν₀) 0)) * valueOn α S) :
    ∀ᶠ T : ℕ in atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
      minimaxRegret (productClass fun _ : α ↦ C) T := by
  set σ := Real.sqrt (iteratedDeriv 2 (cgf id ν₀) 0) with hσ
  have hσpos : 0 < σ := Real.sqrt_pos.2 hσ0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0
  have hJ : Set.Icc (0 - r / 2) (0 + r / 2) ⊆ interior (integrableExpSet id ν₀) := fun θ hθ ↦
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hθ.1, hθ.2])
  set C₃ := sSup ((fun θ ↦ |iteratedDeriv 3 (cgf id ν₀) θ|) '' Set.Icc (0 - r / 2) (0 + r / 2))
  set H := sSup ((fun h : α → ℝ ↦ ‖h‖) '' S)
  set μ₀ := deriv (cgf id ν₀) 0
  set m₄ := ∫ y, y ^ 4 ∂((ν₀.expFamily id 0).map fun x ↦ (x - μ₀) / σ)
  set vbar := (5 / 3 + 2 * Real.sqrt (2 / 3)) * m₄
  set T₁ := max ((2 * H / (σ * (r / 2))) ^ 2) ((2 * C₃ * H / σ ^ 3) ^ 2)
  set η : ℕ → ℝ := fun T ↦ C₃ * H / (σ ^ 3 * Real.sqrt T)
  set ε : ℕ → ℝ := fun T ↦
      4 * Fintype.card α * H ^ 2 * Real.exp (Fintype.card α * H ^ 2) * (vbar / T) ^ (1 / 4 : ℝ) +
      2 / 3 * (Fintype.card α * C₃ * H ^ 4 * Real.exp (Fintype.card α * H ^ 2)) /
        (σ ^ 3 * Real.sqrt T) +
      4 * Fintype.card α * H * Real.exp (Fintype.card α * H ^ 2 / 2) * Real.sqrt (vbar / T)
  set ν : ℕ → (α → ℝ) → Kernel α ℝ := fun T h ↦
    Kernel.ofFunOfCountable fun k ↦ ν₀.expFamily id (0 + h k / (σ * Real.sqrt T))
  have key := transfer_expFamily (α := α) ν₀ hρ 0 h0 μ₀ σ rfl rfl (r / 2) (half_pos hr) hJ C₃ rfl
    m₄ vbar rfl rfl S hS H rfl hH0 T₁ rfl η ε (fun _ ↦ rfl) (fun _ ↦ rfl) ν (fun _ _ ↦ rfl)
  have hσ3 : 0 < σ ^ 3 := pow_pos hσpos 3
  have hη : Tendsto η atTop (𝓝 0) := tendsto_div_mul_sqrt_natCast _ hσ3
  have hε : Tendsto ε atTop (𝓝 0) := by
    have := (((tendsto_div_natCast_rpow vbar (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      (4 * Fintype.card α * H ^ 2 * Real.exp (Fintype.card α * H ^ 2))).add
      (tendsto_div_mul_sqrt_natCast
        (2 / 3 * (Fintype.card α * C₃ * H ^ 4 * Real.exp (Fintype.card α * H ^ 2))) hσ3)).add
      ((tendsto_sqrt_div_natCast vbar).const_mul
        (4 * Fintype.card α * H * Real.exp (Fintype.card α * H ^ 2 / 2)))
    simp only [mul_zero, add_zero] at this
    exact this
  refine eventually_mul_sqrt_le hσpos (f := fun T ↦ σ * (1 - η T)) (e := ε) ?_ hε ?_ hc
  · have := (tendsto_const_nhds (x := σ)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hη)
    rwa [sub_zero, mul_one] at this
  filter_upwards [hC, eventually_ge_atTop ⌈T₁⌉₊] with T hCT hT
  obtain ⟨-, -, hii, -⟩ := key T (Nat.ceil_le.1 hT)
  calc ENNReal.ofReal (Real.sqrt T) *
        (ENNReal.ofReal (σ * (1 - η T)) * (valueOn α S - ENNReal.ofReal (ε T)))
      = ENNReal.ofReal (σ * Real.sqrt T * (1 - η T)) *
          (valueOn α S - ENNReal.ofReal (ε T)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        congr 2
        ring
    _ ≤ minimaxRegret (ν T '' S) T := hii
    _ ≤ _ := minimaxRegret_mono (by rintro _ ⟨h, hh, rfl⟩ k; exact hCT h hh k) T

/-- The variance of `ν₀` is `ψ''(0)` when `0 ∈ int Θ` (Mathlib's `variance_tilted_mul` at `0`). -/
lemma variance_id_eq_iteratedDeriv_two_cgf {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀]
    (h0 : 0 ∈ interior (integrableExpSet id ν₀)) :
    variance id ν₀ = iteratedDeriv 2 (cgf id ν₀) 0 := by
  simpa using variance_tilted_mul (X := id) (μ := ν₀) h0

/-- **Step 1 of the proof of [INC-P001, Theorem `thm:main`(i)], Cases 1 and 2.** If `𝒞` contains an
exponential family through the law `ν₀` (on both sides or on one side, `ContainsExpFamily`) and
`s² < Var(ν₀)`, `s > 0`, then for every `M > 0`, `c √T ≤ R⋆_{K,𝒞}(T)` eventually, for every
`c < s V_K([-M, M]^K)`. On both sides, the box `S = [-M, M]^K`; on one side, its translate
`S = [-M, M]^K ∓ M𝟙`, of the same value (Proposition `prop:four`(c), `four_translate`). -/
lemma eventually_le_minimaxRegret_expFamily {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {C : Set (Measure ℝ)} {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀]
    (hexp : ContainsExpFamily C ν₀) {s : ℝ} (hs0 : 0 < s)
    (hs : ENNReal.ofReal (s ^ 2) < evariance id ν₀) {M : ℝ} (hM : 0 < M) {c : ℝ≥0∞}
    (hc : c < ENNReal.ofReal s * valueOn α (Set.univ.pi fun _ ↦ Set.Icc (-M) M)) :
    ∀ᶠ T : ℕ in atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
      minimaxRegret (productClass fun _ : α ↦ C) T := by
  obtain ⟨h0, β₀, hβ₀, hside⟩ := hexp
  have hmem : MemLp id 2 ν₀ := memLp_of_mem_interior_integrableExpSet h0 2
  have hs2 : s ^ 2 < iteratedDeriv 2 (cgf id ν₀) 0 := by
    rw [← variance_id_eq_iteratedDeriv_two_cgf h0]
    rw [← hmem.ofReal_variance_eq] at hs
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg s)).1 hs
  set σ := Real.sqrt (iteratedDeriv 2 (cgf id ν₀) 0) with hσ
  have hsσ : s < σ := (Real.lt_sqrt hs0.le).2 hs2
  have hσ0 : 0 < iteratedDeriv 2 (cgf id ν₀) 0 := (sq_pos_of_pos hs0).trans hs2
  have hρ : ∀ a : ℝ, ¬ ∀ᵐ x ∂ν₀, x = a := by
    intro a ha
    have h : evariance id ν₀ = 0 := by
      rw [evariance_congr (show (id : ℝ → ℝ) =ᵐ[ν₀] fun _ ↦ a from ha)]
      simp [evariance]
    rw [h] at hs
    exact not_lt_zero hs
  set B := Set.univ.pi fun _ : α ↦ Set.Icc (-M) M
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hconst : ∀ a : ℝ, ‖fun _ : α ↦ a‖ = |a| := fun a ↦ by rw [pi_norm_const, Real.norm_eq_abs]
  have hc' : ∀ S : Set (α → ℝ), valueOn α S = valueOn α B →
      c < ENNReal.ofReal σ * valueOn α S := fun S hS ↦ by
    rw [hS]
    exact hc.trans_le (mul_le_mul_left (ENNReal.ofReal_le_ofReal hsσ.le) _)
  -- eventually `2M / (σ √T) < β₀`, so that `|h_k| ≤ 2M` puts the parameter in `(-β₀, β₀)`
  have hsmall : ∀ᶠ T : ℕ in atTop, 2 * M / (σ * Real.sqrt T) < β₀ :=
    (tendsto_div_mul_sqrt_natCast (2 * M) (hs0.trans hsσ)).eventually (gt_mem_nhds hβ₀)
  have hθ : ∀ (T : ℕ) (x : ℝ), |x| ≤ 2 * M → 2 * M / (σ * Real.sqrt T) < β₀ →
      |x / (σ * Real.sqrt T)| < β₀ := fun T x hx hT ↦ by
    rw [abs_div, abs_of_nonneg (show 0 ≤ σ * Real.sqrt T by positivity)]
    exact (div_le_div_of_nonneg_right hx (by positivity)).trans_lt hT
  have hθ' : ∀ (T : ℕ) (x : ℝ), |x| ≤ 2 * M → 2 * M / (σ * Real.sqrt T) < β₀ →
      0 + x / (σ * Real.sqrt T) ∈ Set.Ioo (-β₀) β₀ := fun T x hx hT ↦ by
    rw [zero_add]
    exact abs_lt.1 (hθ T x hx hT)
  rcases hside with h | h | h
  · -- both sides: the box itself
    refine eventually_le_minimaxRegret_of_expFamily h0 hρ hσ0 hB
      (sSup_norm_pos hB (h := fun _ ↦ M) (fun k _ ↦ ⟨by linarith, le_rfl⟩)
        (by rw [hconst, abs_of_pos hM]; exact hM)) ?_ (hc' B rfl)
    filter_upwards [hsmall] with T hT x hx k
    refine h _ (hθ' T _ ?_ hT)
    have := hx k (Set.mem_univ k)
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  · -- the left side: the box translated by `-M`
    set S := (fun h ↦ h + fun _ ↦ -M) '' B
    have hS : IsCompact S := hB.image (by fun_prop)
    refine eventually_le_minimaxRegret_of_expFamily h0 hρ hσ0 hS
      (sSup_norm_pos hS (h := fun _ ↦ -M + -M) ⟨fun _ ↦ -M, fun k _ ↦ ⟨le_rfl, by linarith⟩, rfl⟩
        (by rw [hconst, abs_of_neg (by linarith)]; linarith)) ?_ (hc' S (four_translate hB (-M)))
    filter_upwards [hsmall] with T hT
    rintro _ ⟨x, hx, rfl⟩ k
    have := hx k (Set.mem_univ k)
    simp only [Pi.add_apply] at this ⊢
    have hle : x k + -M ≤ 0 := by linarith [this.2]
    refine h _ ⟨(hθ' T _ ?_ hT).1, ?_⟩
    · rw [abs_le]
      constructor <;> linarith [this.1, this.2]
    · rw [zero_add]
      exact div_nonpos_of_nonpos_of_nonneg hle (by positivity)
  · -- the right side: the box translated by `M`
    set S := (fun h ↦ h + fun _ ↦ M) '' B
    have hS : IsCompact S := hB.image (by fun_prop)
    refine eventually_le_minimaxRegret_of_expFamily h0 hρ hσ0 hS
      (sSup_norm_pos hS (h := fun _ ↦ M + M) ⟨fun _ ↦ M, fun k _ ↦ ⟨by linarith, le_rfl⟩, rfl⟩
        (by rw [hconst, abs_of_pos (by linarith)]; linarith)) ?_ (hc' S (four_translate hB M))
    filter_upwards [hsmall] with T hT
    rintro _ ⟨x, hx, rfl⟩ k
    have := hx k (Set.mem_univ k)
    simp only [Pi.add_apply] at this ⊢
    have hle : 0 ≤ x k + M := by linarith [this.1]
    refine h _ ⟨?_, (hθ' T _ ?_ hT).2⟩
    · rw [zero_add]
      exact div_nonneg hle (by positivity)
    · rw [abs_le]
      constructor <;> linarith [this.1, this.2]

/-- **The truncated perturbation** of Case 3 of Step 1 of the proof of [INC-P001, Theorem
`thm:main`(i)]. For a law `ν₀` with finite mean `μ₀` and `s² < Var(ν₀)` (possibly infinite),
`s > 0`, the bounded Borel function `g_L(x) = (x - μ₀) 𝟙{|x - μ₀| ≤ L} - c_L`, `c_L` its centring
constant, has, for `L` large, `∫ g_L dν₀ = 0`, `I_L = ∫ g_L² dν₀ > 0`,
`ṁ_L = ∫ (x - μ₀) g_L dν₀ > 0` and `c_g = ṁ_L/√I_L > s`:
`ṁ_L = ∫ (x - μ₀)² 𝟙{|x - μ₀| ≤ L} dν₀ ↑ Var(ν₀)` (monotone convergence) and
`I_L = ṁ_L - c_L² ≤ ṁ_L`, so `c_g ≥ √ṁ_L`. -/
lemma exists_perturbation {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀] (hint : Integrable id ν₀)
    {s : ℝ} (hs0 : 0 < s) (hs : ENNReal.ofReal (s ^ 2) < evariance id ν₀) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∃ B : ℝ, ∀ x, |g x| ≤ B) ∧ ∫ x, g x ∂ν₀ = 0 ∧
      0 < ∫ x, g x ^ 2 ∂ν₀ ∧ 0 < ∫ x, (x - ∫ y, y ∂ν₀) * g x ∂ν₀ ∧
      s < (∫ x, (x - ∫ y, y ∂ν₀) * g x ∂ν₀) / Real.sqrt (∫ x, g x ^ 2 ∂ν₀) := by
  set μ₀ := ∫ y, y ∂ν₀
  set A : ℕ → Set ℝ := fun n ↦ {x | |x - μ₀| ≤ n}
  have hA : ∀ n, MeasurableSet (A n) := fun n ↦ measurableSet_le (by fun_prop) measurable_const
  have hAind : ∀ n x, (A n).indicator (fun x ↦ (x - μ₀) ^ 2) x ≤ (n : ℝ) ^ 2 := fun n x ↦ by
    by_cases hx : x ∈ A n
    · rw [Set.indicator_of_mem hx, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    · rw [Set.indicator_of_notMem hx]
      positivity
  -- the truncation level `L`, by monotone convergence
  obtain ⟨L, hL⟩ : ∃ L : ℕ, s ^ 2 < ∫ x, (A L).indicator (fun x ↦ (x - μ₀) ^ 2) x ∂ν₀ := by
    set F : ℕ → ℝ → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal ((A n).indicator (fun x ↦ (x - μ₀) ^ 2) x)
    have hF : ∀ n, Measurable (F n) := fun n ↦
      ENNReal.measurable_ofReal.comp ((by fun_prop : Measurable fun x : ℝ ↦ (x - μ₀) ^ 2).indicator
        (hA n))
    have hmono : Monotone F := fun n m hnm x ↦ ENNReal.ofReal_le_ofReal
      (Set.indicator_le_indicator_of_subset
        (show A n ⊆ A m from fun x hx ↦ (show |x - μ₀| ≤ n from hx).trans (by exact_mod_cast hnm))
        (fun _ ↦ sq_nonneg _) x)
    have hsup : evariance id ν₀ = ⨆ n, ∫⁻ x, F n x ∂ν₀ := by
      rw [evariance, ← lintegral_iSup hF hmono]
      congr 1
      ext x
      have hx : ‖id x - ν₀[id]‖ₑ ^ 2 = ENNReal.ofReal ((x - μ₀) ^ 2) := by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        rfl
      rw [hx]
      refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_)
      · obtain ⟨n, hn⟩ := exists_nat_ge |x - μ₀|
        refine le_iSup_of_le n (le_of_eq ?_)
        simp only [F]
        rw [Set.indicator_of_mem (show x ∈ A n from hn)]
      · by_cases hxn : x ∈ A n
        · rw [Set.indicator_of_mem hxn]
        · rw [Set.indicator_of_notMem hxn]
          positivity
    rw [hsup] at hs
    obtain ⟨L, hL⟩ := lt_iSup_iff.1 hs
    refine ⟨L, ?_⟩
    have hint2 : Integrable (fun x ↦ (A L).indicator (fun x ↦ (x - μ₀) ^ 2) x) ν₀ :=
      Integrable.of_bound ((by fun_prop : Measurable fun x : ℝ ↦ (x - μ₀) ^ 2).indicator
        (hA L)).aestronglyMeasurable ((L : ℝ) ^ 2) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)]
          exact hAind L x)
    rw [← ofReal_integral_eq_lintegral_ofReal hint2
      (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)] at hL
    exact ((ENNReal.ofReal_lt_ofReal_iff').1 hL).1
  -- the truncated centred variable `t = (x - μ₀) 𝟙_{A_L}` and `g = t - ∫ t`
  set t : ℝ → ℝ := (A L).indicator fun x ↦ x - μ₀
  have ht_meas : Measurable t := (by fun_prop : Measurable fun x : ℝ ↦ x - μ₀).indicator (hA L)
  have ht_bd : ∀ x, |t x| ≤ L := fun x ↦ by
    by_cases hx : x ∈ A L
    · simp only [t, Set.indicator_of_mem hx]; exact hx
    · simp only [t, Set.indicator_of_notMem hx, abs_zero]; positivity
  have ht_int : Integrable t ν₀ := Integrable.of_bound ht_meas.aestronglyMeasurable L
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact ht_bd x)
  have ht2_int : Integrable (fun x ↦ t x ^ 2) ν₀ :=
    Integrable.of_bound (ht_meas.pow_const 2).aestronglyMeasurable ((L : ℝ) ^ 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (ht_bd x) 2)
  have ht2 : ∀ x, t x ^ 2 = (A L).indicator (fun x ↦ (x - μ₀) ^ 2) x := fun x ↦ by
    by_cases hx : x ∈ A L
    · simp only [t, Set.indicator_of_mem hx]
    · simp only [t, Set.indicator_of_notMem hx]; ring
  have hyt : ∀ x, (x - μ₀) * t x = t x ^ 2 := fun x ↦ by
    by_cases hx : x ∈ A L
    · simp only [t, Set.indicator_of_mem hx]; ring
    · simp only [t, Set.indicator_of_notMem hx]; ring
  have hy_int : Integrable (fun x ↦ x - μ₀) ν₀ := hint.sub (integrable_const μ₀)
  have hy0 : ∫ x, (x - μ₀) ∂ν₀ = 0 := by
    have h : ∫ x, (x - μ₀) ∂ν₀ = ∫ x, x ∂ν₀ - ∫ _, μ₀ ∂ν₀ := integral_sub hint (integrable_const μ₀)
    rw [h]
    simp [μ₀]
  set c₀ := ∫ x, t x ∂ν₀
  set mdot := ∫ x, t x ^ 2 ∂ν₀ with hmdot_def
  have hsm : s ^ 2 < mdot := by
    rw [hmdot_def, integral_congr_ae (ae_of_all _ ht2)]
    exact hL
  have hmdot0 : 0 < mdot := (sq_pos_of_pos hs0).trans hsm
  refine ⟨fun x ↦ t x - c₀, ht_meas.sub_const c₀,
    ⟨L + |c₀|, fun x ↦ (abs_sub _ _).trans (add_le_add (ht_bd x) le_rfl)⟩, ?_, ?_⟩
  · rw [integral_sub ht_int (integrable_const c₀)]
    simp [c₀]
  have hmdot : ∫ x, (x - μ₀) * (t x - c₀) ∂ν₀ = mdot := by
    rw [integral_congr_ae (g := fun x ↦ t x ^ 2 - c₀ * (x - μ₀))
      (ae_of_all _ fun x ↦ by simp only; rw [mul_sub, hyt]; ring),
      integral_sub ht2_int (hy_int.const_mul c₀), integral_const_mul, hy0, mul_zero, sub_zero]
  have hI : ∫ x, (t x - c₀) ^ 2 ∂ν₀ = mdot - c₀ ^ 2 := by
    rw [integral_congr_ae (g := fun x ↦ (t x ^ 2 - (2 * c₀) * t x) + c₀ ^ 2)
      (ae_of_all _ fun x ↦ by simp only; ring)]
    have h1 : ∫ x, (t x ^ 2 - 2 * c₀ * t x + c₀ ^ 2) ∂ν₀ =
        ∫ x, (t x ^ 2 - 2 * c₀ * t x) ∂ν₀ + ∫ _, c₀ ^ 2 ∂ν₀ :=
      integral_add (ht2_int.sub (ht_int.const_mul _)) (integrable_const _)
    have h2 : ∫ x, (t x ^ 2 - 2 * c₀ * t x) ∂ν₀ = mdot - ∫ x, 2 * c₀ * t x ∂ν₀ :=
      integral_sub ht2_int (ht_int.const_mul _)
    rw [h1, h2, integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hI0 : 0 < ∫ x, (t x - c₀) ^ 2 ∂ν₀ := by
    refine lt_of_le_of_ne (integral_nonneg fun x ↦ sq_nonneg _) fun h0 ↦ hmdot0.ne' ?_
    have hg2 : Integrable (fun x ↦ (t x - c₀) ^ 2) ν₀ := by
      have : (fun x ↦ (t x - c₀) ^ 2) = fun x ↦ (t x ^ 2 - (2 * c₀) * t x) + c₀ ^ 2 := by
        ext x; ring
      rw [this]
      exact (ht2_int.sub (ht_int.const_mul _)).add (integrable_const _)
    have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hg2).1 h0.symm
    rw [← hmdot]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with x hx
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff]
      at hx
    simp [hx]
  refine ⟨hI0, hmdot ▸ hmdot0, ?_⟩
  rw [hmdot, hI]
  have hle : Real.sqrt (mdot - c₀ ^ 2) ≤ Real.sqrt mdot :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg c₀])
  calc s < Real.sqrt mdot := (Real.lt_sqrt hs0.le).2 hsm
    _ = mdot / Real.sqrt mdot := (Real.div_sqrt).symm
    _ ≤ mdot / Real.sqrt (mdot - c₀ ^ 2) :=
      div_le_div_of_nonneg_left hmdot0.le (Real.sqrt_pos.2 (by rw [← hI]; exact hI0)) hle

/-- **Step 1 of the proof of [INC-P001, Theorem `thm:main`(i)], Case 3.** If `𝒞` contains the
bounded perturbations of the law `ν₀` (`ContainsPerturbations`), `ν₀` has a finite mean and
`s² < Var(ν₀)`, `s > 0`, then for every `M > 0`, `c √T ≤ R⋆_{K,𝒞}(T)` eventually, for every
`c < s V_K([-M, M]^K)`: Proposition `prop:lowtilt` (`transfer_perturbation`) for the truncated
perturbation `g_L` (`exists_perturbation`, `c_g > s`) on `S = [-M, M]^K`, whose instances
`((1 + h_k/√(I T) g_L) ν₀)_k` are in `𝒞^K` and Markov once `M/√(I T) ≤ min(t_g, 1/G)`. -/
lemma eventually_le_minimaxRegret_perturbations {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {C : Set (Measure ℝ)} {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀] (hint : Integrable id ν₀)
    (hpert : ContainsPerturbations C ν₀) {s : ℝ} (hs0 : 0 < s)
    (hs : ENNReal.ofReal (s ^ 2) < evariance id ν₀) {M : ℝ} (hM : 0 < M) {c : ℝ≥0∞}
    (hc : c < ENNReal.ofReal s * valueOn α (Set.univ.pi fun _ ↦ Set.Icc (-M) M)) :
    ∀ᶠ T : ℕ in atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
      minimaxRegret (productClass fun _ : α ↦ C) T := by
  obtain ⟨g, hg, hgb, hg0, hI0, hmdot0, hcg⟩ := exists_perturbation hint hs0 hs
  obtain ⟨tg, htg, htgC⟩ := hpert g hg hgb hg0
  set μ₀ := ∫ y, y ∂ν₀
  set I := ∫ x, g x ^ 2 ∂ν₀
  set G := ⨆ x, |g x|
  set mdot := ∫ x, (x - μ₀) * g x ∂ν₀
  set cg := mdot / Real.sqrt I
  set S := Set.univ.pi fun _ : α ↦ Set.Icc (-M) M
  have hS : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  set H := sSup ((fun h : α → ℝ ↦ ‖h‖) '' S)
  have hH0 : 0 < H := sSup_norm_pos hS (h := fun _ ↦ M) (fun k _ ↦ ⟨by linarith, le_rfl⟩)
    (by rw [pi_norm_const, Real.norm_eq_abs, abs_of_pos hM]; exact hM)
  set Gbar := G / Real.sqrt I
  set m₄ := ∫ y, y ^ 4 ∂(ν₀.map fun x ↦ g x / Real.sqrt I)
  set vbar := (5 / 3 + 2 * Real.sqrt (2 / 3)) * m₄
  set lam : ℕ → ℝ := fun T ↦ Fintype.card α * H * (vbar / T) ^ (1 / 4 : ℝ) +
      Fintype.card α * H ^ 2 / 2 * Real.sqrt (m₄ / T) +
      2 / 3 * (Fintype.card α * H ^ 3 * Gbar ^ 3) / Real.sqrt T
  set ε : ℕ → ℝ := fun T ↦ 4 * H * Real.exp (Fintype.card α * H ^ 2 / 2) * lam T +
      4 * Fintype.card α * H * Real.exp (Fintype.card α * H ^ 2 / 2) * Real.sqrt (vbar / T)
  set ν : ℕ → (α → ℝ) → Kernel α ℝ := fun T h ↦ Kernel.ofFunOfCountable fun k ↦
      ν₀.withDensity fun x ↦ ENNReal.ofReal (1 + h k / Real.sqrt (I * T) * g x)
  obtain ⟨hprob, key, -⟩ := transfer_perturbation (α := α) ν₀ hint μ₀ rfl g hg hgb hg0 I rfl hI0
    G rfl mdot rfl hmdot0 cg rfl S hS H rfl hH0 Gbar rfl m₄ vbar rfl rfl lam ε (fun _ ↦ rfl)
    (fun _ ↦ rfl) ν (fun _ _ ↦ rfl)
  have hcg0 : 0 < cg := hs0.trans hcg
  have hG : 0 < G := by
    obtain ⟨B, hB⟩ := hgb
    have hbdd : BddAbove (Set.range fun x ↦ |g x|) := ⟨B, by rintro _ ⟨x, rfl⟩; exact hB x⟩
    by_contra hG0
    have hzero : ∀ x, g x = 0 := fun x ↦
      abs_nonpos_iff.1 ((le_ciSup hbdd x).trans (not_lt.1 hG0))
    exact hI0.ne' (by simp [I, hzero])
  have hGbar : 0 < Gbar := div_pos hG (Real.sqrt_pos.2 hI0)
  have hlam : Tendsto lam atTop (𝓝 0) := by
    have := (((tendsto_div_natCast_rpow vbar (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      (Fintype.card α * H)).add ((tendsto_sqrt_div_natCast m₄).const_mul
      (Fintype.card α * H ^ 2 / 2))).add
      (tendsto_div_mul_sqrt_natCast (2 / 3 * (Fintype.card α * H ^ 3 * Gbar ^ 3)) one_pos)
    simp only [mul_zero, add_zero, one_mul] at this
    exact this
  have hε : Tendsto ε atTop (𝓝 0) := by
    have := (hlam.const_mul (4 * H * Real.exp (Fintype.card α * H ^ 2 / 2))).add
      ((tendsto_sqrt_div_natCast vbar).const_mul
        (4 * Fintype.card α * H * Real.exp (Fintype.card α * H ^ 2 / 2)))
    simp only [mul_zero, add_zero] at this
    exact this
  have hsmall : ∀ᶠ T : ℕ in atTop, M / Real.sqrt (I * T) ≤ min tg (1 / G) := by
    have h := tendsto_div_mul_sqrt_natCast M (Real.sqrt_pos.2 hI0)
    have h' : Tendsto (fun T : ℕ ↦ M / Real.sqrt (I * T)) atTop (𝓝 0) :=
      h.congr fun T ↦ by rw [Real.sqrt_mul hI0.le]
    exact h'.eventually (ge_mem_nhds (lt_min htg (by positivity)))
  refine eventually_mul_sqrt_le (f := fun _ ↦ cg) (e := ε) hcg0 tendsto_const_nhds hε ?_
    (hc.trans_le (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcg.le) _))
  filter_upwards [hsmall, eventually_ge_atTop ⌈4 * H ^ 2 * Gbar ^ 2⌉₊] with T hT hT4
  have hT4' : 4 * H ^ 2 * Gbar ^ 2 ≤ T := Nat.ceil_le.1 hT4
  have hTpos : (0 : ℝ) < T :=
    lt_of_lt_of_le (mul_pos (mul_pos four_pos (pow_pos hH0 2)) (pow_pos hGbar 2)) hT4'
  have ht : ∀ h ∈ S, ∀ k, |h k / Real.sqrt (I * T)| ≤ min tg (1 / G) := fun h hh k ↦ by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (Real.sqrt_nonneg _)).trans hT
    · linarith [(hh k (Set.mem_univ k)).1]
    · exact (hh k (Set.mem_univ k)).2
  have hmarkov : ∀ h ∈ S, IsMarkovKernel (ν T h) := fun h hh ↦
    ⟨fun k ↦ hprob _ ((ht h hh k).trans (min_le_right _ _))⟩
  have hmemC : ∀ h ∈ S, ν T h ∈ productClass fun _ : α ↦ C := fun h hh k ↦
    htgC _ ((ht h hh k).trans (min_le_left _ _))
  have hD : ENNReal.ofReal (Real.sqrt T) *
      (ENNReal.ofReal cg * (valueOn α S - ENNReal.ofReal (ε T))) =
      ENNReal.ofReal (cg * Real.sqrt T) * (valueOn α S - ENNReal.ofReal (ε T)) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm (Real.sqrt T)]
  have hpos : 0 < cg * Real.sqrt T := mul_pos hcg0 (Real.sqrt_pos.2 hTpos)
  rw [hD, minimaxRegret]
  refine le_iInf fun alg ↦ ?_
  obtain ⟨Q, hQ, hQh⟩ := key T hT4' alg
  calc ENNReal.ofReal (cg * Real.sqrt T) * (valueOn α S - ENNReal.ofReal (ε T))
      ≤ ENNReal.ofReal (cg * Real.sqrt T) * ((⨆ h ∈ S, risk α Q h) - ENNReal.ofReal (ε T)) := by
        gcongr
        exact iInf₂_le Q hQ
    _ = ⨆ h ∈ S, ENNReal.ofReal (cg * Real.sqrt T) * (risk α Q h - ENNReal.ofReal (ε T)) := by
        simp only [ENNReal.iSup_sub, ENNReal.mul_iSup]
    _ ≤ _ := by
        refine iSup₂_le fun h hh ↦ ?_
        have := hmarkov h hh
        refine le_iSup₂_of_le (ν T h) (hmemC h hh) (le_iSup_of_le (hmarkov h hh) ?_)
        have h1 := (hQh h hh (hmarkov h hh)).2
        refine (mul_le_mul_right (tsub_le_iff_right.2 h1) _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul hpos.le, mul_div_cancel₀ _ hpos.ne']

/-- [INC-P001, Theorem `thm:main`(i)] **The lower bound under (R2).** Let `K ≥ 2` and let `𝒞`
satisfy (R2) with the constant `σ̄`. Then `liminf_{T → ∞} R⋆_{K,𝒞}(T)/√T ≥ σ̄ V_K`, in eventual
form: `c √T ≤ R⋆_{K,𝒞}(T)` eventually, for every `c < σ̄ V_K`.

Step 2 of the paper's proof: choose `s < σ₀ < σ̄` with `c < s V_K`, then `M > 0` with
`c < s V_K([-M, M]^K)` (Proposition `prop:four`(b), `four_local`); (R2) at `σ₀` gives `ν₀` with
`s² < σ₀² ≤ Var(ν₀)`, and Step 1 (`eventually_le_minimaxRegret_expFamily`,
`eventually_le_minimaxRegret_perturbations`) concludes. -/
theorem lower_bound
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.RegularR2 C σbar) :
    (∀ c < ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
        Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T) := by
  intro c hc
  have hσ : 0 < σbar := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h), zero_mul] at hc
    exact not_lt_zero hc
  -- `s < σ̄` with `c < s V_K`
  obtain ⟨s, hcs, hs0, hsσ⟩ : ∃ s : ℝ, c < ENNReal.ofReal s * value α ∧ 0 < s ∧ s < σbar := by
    have ht : Tendsto (fun s ↦ ENNReal.ofReal s * value α) (𝓝[<] σbar)
        (𝓝 (ENNReal.ofReal σbar * value α)) :=
      ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
        (Or.inl (by simpa using hσ))
    obtain ⟨s, hs, hsI⟩ := ((ht.eventually (lt_mem_nhds hc)).and
      (Ioo_mem_nhdsLT (half_lt_self hσ))).exists
    exact ⟨s, hs, (half_pos hσ).trans hsI.1, hsI.2⟩
  -- `(R2)` at `σ₀ = (s + σ̄)/2`
  obtain ⟨ν₀, -, hprob, hint, hvar, hcase⟩ := hC ((s + σbar) / 2) (by linarith) (by linarith)
  have hs : ENNReal.ofReal (s ^ 2) < evariance id ν₀ :=
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      (pow_lt_pow_left₀ (by linarith) hs0.le two_ne_zero)).trans_le hvar
  -- a box `[-M, M]^K` with `c < s V_K([-M, M]^K)`
  rw [four_local, localValue, ENNReal.mul_iSup] at hcs
  obtain ⟨M, hcM⟩ := lt_iSup_iff.1 hcs
  rw [ENNReal.mul_iSup] at hcM
  obtain ⟨hM, hcM⟩ := lt_iSup_iff.1 hcM
  rcases hcase with hexp | hpert
  · exact eventually_le_minimaxRegret_expFamily hexp hs0 hs hM hcM
  · exact eventually_le_minimaxRegret_perturbations hint hpert hs0 hs hM hcM

end Incognita.P001
