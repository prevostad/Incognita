/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.Informative
public import Incognita.ForMathlib.Analysis.ParametricExpIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # P017, `lem:gauss`, second claim: the posterior means and dispersions are smooth

The proof of the frozen statement `Incognita.Statements.P017.gauss_smooth` [INC-P017, Lemma
`lem:gauss`], as in the paper: the integrand and its derivatives are bounded uniformly in `g` when
`(t, s)` stays near a point, by the Gaussian bound `stateLikelihood_le`, so one can differentiate
under the integral.

To bound the derivatives of all orders, the integrands are written as `W(x)(q) exp(P(x)(q))`, where
`q = ((g_k)_k, (g_i g_j)_{i,j})` is the vector of the monomials, and `W(x)` and `P(x)` are linear
forms that depend smoothly on `x = (t, y, a)`. The general lemma is
`contDiffAt_integral_clm_mul_exp`.

## Main statement

* `Incognita.P017.gauss_smooth` [INC-P017, Lemma `lem:gauss`].
-/

@[expose] public section

open MeasureTheory Filter

open scoped Topology ContDiff

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Helpers

variable {α : Type*} [Fintype α]

/-- `(t, y) ↦ 1 / √t` is smooth where `t > 0`. -/
lemma contDiffAt_inv_sqrt_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : ℝ × F}
    (hx : 0 < x.1) : ContDiffAt ℝ ∞ (fun x : ℝ × F ↦ (√x.1)⁻¹) x :=
  (contDiffAt_fst.sqrt hx.ne').inv (Real.sqrt_pos.2 hx).ne'

/-- The square `(∑_k a_k g_k)²` as a linear form in the monomials `g_i g_j`. -/
lemma sum_sum_mul_mul_mul (a g : α → ℝ) :
    ∑ i, ∑ j, a i * a j * (g i * g j) = (∑ k, a k * g k) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The exponent of `Λ_{g/√t}(y, a)` is a linear form in the monomials `g_k` and `g_i g_j`, smooth
in `(t, y, a)`. -/
lemma exists_clm_stateLikelihood :
    ∃ P : ℝ × (α → ℝ) × (α → ℝ) → ((α → ℝ) × (α × α → ℝ)) →L[ℝ] ℝ,
      (∀ x, 0 < x.1 → ∑ k, x.2.2 k ≠ 0 → ContDiffAt ℝ ∞ P x) ∧
      ∀ x (g : α → ℝ), stateLikelihood ((√x.1)⁻¹ • g) x.2 =
        Real.exp (P x (g, fun p ↦ g p.1 * g p.2)) := by
  let L : α → ((α → ℝ) × (α × α → ℝ)) →L[ℝ] ℝ := fun k ↦
    (ContinuousLinearMap.proj k).comp (.fst ℝ _ _)
  let Q : α → α → ((α → ℝ) × (α × α → ℝ)) →L[ℝ] ℝ := fun i j ↦
    (ContinuousLinearMap.proj (i, j)).comp (.snd ℝ _ _)
  refine ⟨fun x ↦ (∑ k, ((√x.1)⁻¹ * x.2.1 k) • L k) -
    (((√x.1)⁻¹ ^ 2 / 2) • ((∑ k, x.2.2 k • Q k k) -
      (∑ k, x.2.2 k)⁻¹ • ∑ i, ∑ j, (x.2.2 i * x.2.2 j) • Q i j)), fun x hx hS ↦ ?_, fun x g ↦ ?_⟩
  · have hr := contDiffAt_inv_sqrt_fst (F := (α → ℝ) × (α → ℝ)) hx
    have hs : ContDiffAt ℝ ∞ (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦ (∑ k, x.2.2 k)⁻¹) x :=
      ContDiffAt.inv (by fun_prop) hS
    fun_prop
  · have h1 : ∀ b : α → ℝ, ∑ k, b k * ((√x.1)⁻¹ • g) k = (√x.1)⁻¹ * ∑ k, b k * g k := fun b ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have h2 : ∑ k, x.2.2 k * ((√x.1)⁻¹ • g) k ^ 2 =
        (√x.1)⁻¹ ^ 2 * ∑ k, x.2.2 k * (g k * g k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    have h3 : ∑ k, x.2.1 k * (√x.1)⁻¹ * g k = (√x.1)⁻¹ * ∑ k, x.2.1 k * g k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [stateLikelihood, sum_mul_sub_clockMean_sq, mul_comm _ (x.2.1 _), h1, h2]
    simp only [sub_apply, sum_apply, smul_apply, L, Q, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      smul_eq_mul, sum_sum_mul_mul_mul, h3]
    congr 1
    ring

/-- The factor `(g_k/√t - ḡ)²` of the dispersion, `ḡ` being the mean of `g/√t`, is a linear form in
the monomials `g_i g_j`, smooth in `(t, y, a)`. -/
lemma exists_clm_dispersion (k : α) :
    ∃ W : ℝ × (α → ℝ) × (α → ℝ) → ((α → ℝ) × (α × α → ℝ)) →L[ℝ] ℝ,
      (∀ x, 0 < x.1 → ∑ k, x.2.2 k ≠ 0 → ContDiffAt ℝ ∞ W x) ∧
      ∀ x (g : α → ℝ), (((√x.1)⁻¹ • g) k - clockMean ((√x.1)⁻¹ • g) x.2) ^ 2 =
        W x (g, fun p ↦ g p.1 * g p.2) := by
  let Q : α → α → ((α → ℝ) × (α × α → ℝ)) →L[ℝ] ℝ := fun i j ↦
    (ContinuousLinearMap.proj (i, j)).comp (.snd ℝ _ _)
  refine ⟨fun x ↦ ((√x.1)⁻¹ ^ 2) • (Q k k - (2 * (∑ k, x.2.2 k)⁻¹) • (∑ j, x.2.2 j • Q k j) +
    ((∑ k, x.2.2 k)⁻¹ ^ 2) • ∑ i, ∑ j, (x.2.2 i * x.2.2 j) • Q i j), fun x hx hS ↦ ?_,
    fun x g ↦ ?_⟩
  · have hr := contDiffAt_inv_sqrt_fst (F := (α → ℝ) × (α → ℝ)) hx
    have hs : ContDiffAt ℝ ∞ (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦ (∑ k, x.2.2 k)⁻¹) x :=
      ContDiffAt.inv (by fun_prop) hS
    fun_prop
  · set r := (√x.1)⁻¹
    set A := ∑ k, x.2.2 k * g k with hA
    have h1 : clockMean (r • g) x.2 = r * ((∑ k, x.2.2 k)⁻¹ * A) := by
      simp only [clockMean, Pi.smul_apply, smul_eq_mul, hA, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 : ∑ j, x.2.2 j * (g k * g j) = g k * A := by
      rw [hA, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [sub_apply, add_apply,
      sum_apply, smul_apply, Q,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      smul_eq_mul, h1, h2, sum_sum_mul_mul_mul, Pi.smul_apply]
    ring

/-- The vector of the monomials is at most `1 + |g|²`. -/
lemma norm_monomials_le (g : α → ℝ) :
    ‖((g, fun p ↦ g p.1 * g p.2) : (α → ℝ) × (α × α → ℝ))‖ ≤ 1 + ∑ k, g k ^ 2 := by
  have h0 : 0 ≤ ∑ k, g k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : ∀ k, g k ^ 2 ≤ ∑ k, g k ^ 2 := fun k ↦
    Finset.single_le_sum (f := fun k ↦ g k ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p ↦ ?_⟩
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [hle k, sq_nonneg (g k - 1), sq_nonneg (g k + 1)]
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;>
      nlinarith [hle p.1, hle p.2, sq_nonneg (g p.1 - g p.2), sq_nonneg (g p.1 + g p.2)]

/-- [INC-P017, Lemma `lem:gauss`] Near a point `(t, y, a)` with `t ∈ (0, 1]` and positive clocks,
the likelihood `Λ_{g/√t}(y, a)` times any power of the monomials is bounded, uniformly in
`g ∈ S`. -/
lemma exists_monomials_mul_stateLikelihood_le [Nonempty α] {x₀ : ℝ × (α → ℝ) × (α → ℝ)}
    (ht : x₀.1 ∈ Set.Ioc (0 : ℝ) 1) (ha : ∀ k, 0 < x₀.2.2 k) (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀, ∀ g : α → ℝ, ∑ k, g k = 0 →
      (1 + ‖((g, fun p ↦ g p.1 * g p.2) : (α → ℝ) × (α × α → ℝ))‖) ^ n *
        stateLikelihood ((√x.1)⁻¹ • g) x.2 ≤ C := by
  obtain ⟨k₀, hk₀⟩ := Finite.exists_min x₀.2.2
  set m := x₀.2.2 k₀ / 2 with hm
  have hm0 : 0 < m := half_pos (ha k₀)
  set Y := √(∑ k, x₀.2.1 k ^ 2 + 1)
  refine ⟨2 ^ n * (n.factorial * (4 / m) ^ n * Real.exp (Y ^ 2 / m + m / 4)), ?_⟩
  have h1 : ∀ᶠ x : ℝ × (α → ℝ) × (α → ℝ) in 𝓝 x₀, 0 < x.1 ∧ x.1 < 2 :=
    (continuousAt_fst.eventually_const_lt ht.1).and
      (continuousAt_fst.eventually_lt_const (by linarith [ht.2]))
  have h2 : ∀ᶠ x : ℝ × (α → ℝ) × (α → ℝ) in 𝓝 x₀, ∀ k, m < x.2.2 k :=
    eventually_all.2 fun k ↦ (show ContinuousAt (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦ x.2.2 k) x₀ by
      fun_prop).eventually_const_lt (by linarith [hk₀ k, ha k₀])
  have h3 : ∀ᶠ x : ℝ × (α → ℝ) × (α → ℝ) in 𝓝 x₀, ∑ k, x.2.1 k ^ 2 < ∑ k, x₀.2.1 k ^ 2 + 1 :=
    (show ContinuousAt (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦ ∑ k, x.2.1 k ^ 2) x₀ by
      fun_prop).eventually_lt_const (lt_add_one _)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3 g hg
  set h := (√x.1)⁻¹ • g with hh
  have hsum : ∑ k, h k = 0 := by simp [hh, ← Finset.mul_sum, hg]
  set G := ∑ k, h k ^ 2 with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hgG : ∑ k, g k ^ 2 = x.1 * G := by
    have hr : (√x.1)⁻¹ ^ 2 = x.1⁻¹ := by rw [inv_pow, Real.sq_sqrt hx1.1.le]
    simp only [hG, hh, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hr]
    rw [mul_inv_cancel_left₀ hx1.1.ne']
  have hq : 1 + ‖((g, fun p ↦ g p.1 * g p.2) : (α → ℝ) × (α × α → ℝ))‖ ≤ 2 * (1 + √G ^ 2) := by
    rw [Real.sq_sqrt hG0]
    nlinarith [norm_monomials_le g]
  have hΛ : stateLikelihood h x.2 ≤ Real.exp (√G * Y - √G ^ 2 * m / 2) := by
    refine (stateLikelihood_le (fun k ↦ hm0.trans (hx2 k)) hsum).trans (Real.exp_le_exp.2 ?_)
    have h4 : √G * √(∑ k, x.2.1 k ^ 2) ≤ √G * Y :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx3.le) (Real.sqrt_nonneg _)
    have h5 : G * m ≤ G * ⨅ k, x.2.2 k :=
      mul_le_mul_of_nonneg_left (le_ciInf fun k ↦ (hx2 k).le) hG0
    rw [Real.sq_sqrt hG0]
    linarith
  calc _ ≤ (2 * (1 + √G ^ 2)) ^ n * Real.exp (√G * Y - √G ^ 2 * m / 2) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hq n) hΛ (Real.exp_nonneg _) (by positivity)
    _ ≤ _ := by
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (one_add_sq_pow_mul_exp_le n Y hm0 √G) (by positivity)

/-- [INC-P017, Lemma `lem:gauss`, second claim] For a weight `w(g/√t, s)` that is a linear form in
the monomials of `g`, smooth in `(t, s)`, the integral `∫ w(g, s) Λ_g(s) ρ_t(dg)` is smooth in
`(t, s)`, and can be differentiated under the integral with respect to `ρ`. -/
lemma contDiffAt_integral_scaledPrior [Nonempty α] {ρ : Measure (α → ℝ)} [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ g ∂ρ, ∑ k, g k = 0) {x₀ : ℝ × (α → ℝ) × (α → ℝ)} (ht : x₀.1 ∈ Set.Ioc (0 : ℝ) 1)
    (ha : ∀ k, 0 < x₀.2.2 k) {w : (α → ℝ) → (α → ℝ) × (α → ℝ) → ℝ}
    (hw : ∀ s, Measurable fun g ↦ w g s)
    {W : ℝ × (α → ℝ) × (α → ℝ) → ((α → ℝ) × (α × α → ℝ)) →L[ℝ] ℝ} (hW : ContDiffAt ℝ ∞ W x₀)
    (hwW : ∀ x g, w ((√x.1)⁻¹ • g) x.2 = W x (g, fun p ↦ g p.1 * g p.2)) :
    ContDiffAt ℝ ∞ (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
      ∫ g, w g x.2 * stateLikelihood g x.2 ∂scaledPrior x.1 ρ) x₀ ∧
    ∀ n : ℕ, Integrable (fun g : α → ℝ ↦ iteratedFDeriv ℝ n (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
        w ((√x.1)⁻¹ • g) x.2 * stateLikelihood ((√x.1)⁻¹ • g) x.2) x₀) ρ ∧
      iteratedFDeriv ℝ n (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
          ∫ g, w g x.2 * stateLikelihood g x.2 ∂scaledPrior x.1 ρ) x₀ =
        ∫ g, iteratedFDeriv ℝ n (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
          w ((√x.1)⁻¹ • g) x.2 * stateLikelihood ((√x.1)⁻¹ • g) x.2) x₀ ∂ρ := by
  obtain ⟨P, hP, hPΛ⟩ := exists_clm_stateLikelihood (α := α)
  have hS : ∑ k, x₀.2.2 k ≠ 0 := (Finset.sum_pos (fun k _ ↦ ha k) Finset.univ_nonempty).ne'
  have hint : (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
      ∫ g, w g x.2 * stateLikelihood g x.2 ∂scaledPrior x.1 ρ) = fun x ↦
      ∫ g, W x (g, fun p ↦ g p.1 * g p.2) * Real.exp (P x (g, fun p ↦ g p.1 * g p.2)) ∂ρ :=
    funext fun x ↦ by
      have hmeas : Measurable fun g ↦ stateLikelihood g x.2 := by
        unfold stateLikelihood clockMean
        fun_prop
      have hmeas' : Measurable fun g ↦ w g x.2 * stateLikelihood g x.2 := (hw x.2).mul hmeas
      rw [scaledPrior, integral_map (by fun_prop) hmeas'.aestronglyMeasurable]
      simp only [hwW, hPΛ]
  simp only [hint, hwW, hPΛ]
  refine contDiffAt_integral_clm_mul_exp (q := fun g : α → ℝ ↦ (g, fun p : α × α ↦ g p.1 * g p.2))
    (Continuous.aestronglyMeasurable (by fun_prop)) hW (hP x₀ ht.1 hS) fun n ↦ ?_
  obtain ⟨C, hC⟩ := exists_monomials_mul_stateLikelihood_le ht ha n
  refine ⟨fun _ ↦ C, integrable_const C, _, hC, hρ.mono fun g hg x hx ↦ ?_⟩
  rw [← hPΛ]
  exact hx g hg

end Helpers

/-- [INC-P017, Lemma `lem:gauss`, second claim] The functions `m_k` and `q_k` are `C^∞` in
`(t, s)`, for `t ∈ (0, 1]` and `s` a state, and can be differentiated under the integral with
respect to `ρ`, at all orders. -/
theorem gauss_smooth
    {α : Type*} [Fintype α] [Nontrivial α]
    {ρ : MeasureTheory.Measure (α → ℝ)} [MeasureTheory.IsFiniteMeasure ρ]
    (hρ : Incognita.StochasticBandits.LimitGame.IsExchangeablePrior ρ)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {s : (α → ℝ) × (α → ℝ)}
    (hs : s ∈ Incognita.StochasticBandits.LimitGame.stateSpace α) (k : α) :
    (ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
        Incognita.StochasticBandits.LimitGame.postMean ρ x.1 x.2 k) (t, s) ∧
      ∀ n : ℕ,
        MeasureTheory.Integrable (fun g : α → ℝ ↦
          iteratedFDeriv ℝ n (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
            ((Real.sqrt x.1)⁻¹ • g) k *
              Incognita.StochasticBandits.LimitGame.stateLikelihood ((Real.sqrt x.1)⁻¹ • g) x.2)
            (t, s)) ρ ∧
        iteratedFDeriv ℝ n (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
            Incognita.StochasticBandits.LimitGame.postMean ρ x.1 x.2 k) (t, s) =
          ∫ g, iteratedFDeriv ℝ n (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
            ((Real.sqrt x.1)⁻¹ • g) k *
              Incognita.StochasticBandits.LimitGame.stateLikelihood ((Real.sqrt x.1)⁻¹ • g) x.2)
            (t, s) ∂ρ) ∧
    (ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
        Incognita.StochasticBandits.LimitGame.postDispersion ρ x.1 x.2 k) (t, s) ∧
      ∀ n : ℕ,
        MeasureTheory.Integrable (fun g : α → ℝ ↦
          iteratedFDeriv ℝ n (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
            (((Real.sqrt x.1)⁻¹ • g) k -
                Incognita.StochasticBandits.LimitGame.clockMean ((Real.sqrt x.1)⁻¹ • g) x.2) ^ 2 *
              Incognita.StochasticBandits.LimitGame.stateLikelihood ((Real.sqrt x.1)⁻¹ • g) x.2)
            (t, s)) ρ ∧
        iteratedFDeriv ℝ n (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
            Incognita.StochasticBandits.LimitGame.postDispersion ρ x.1 x.2 k) (t, s) =
          ∫ g, iteratedFDeriv ℝ n (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
            (((Real.sqrt x.1)⁻¹ • g) k -
                Incognita.StochasticBandits.LimitGame.clockMean ((Real.sqrt x.1)⁻¹ • g) x.2) ^ 2 *
              Incognita.StochasticBandits.LimitGame.stateLikelihood ((Real.sqrt x.1)⁻¹ • g) x.2)
            (t, s) ∂ρ) := by
  have hS : ∑ k, s.2 k ≠ 0 := (Finset.sum_pos (fun k _ ↦ hs.2.1 k) Finset.univ_nonempty).ne'
  obtain ⟨W, hW, hwW⟩ := exists_clm_dispersion k
  exact ⟨contDiffAt_integral_scaledPrior hρ.ae_sum_eq_zero (x₀ := (t, s)) ht hs.2.1
      (w := fun g _ ↦ g k) (fun _ ↦ measurable_pi_apply k)
      (W := fun x ↦ (√x.1)⁻¹ • (ContinuousLinearMap.proj k).comp (.fst ℝ _ _))
      ((contDiffAt_inv_sqrt_fst ht.1).smul contDiffAt_const) (fun _ _ ↦ rfl),
    contDiffAt_integral_scaledPrior hρ.ae_sum_eq_zero (x₀ := (t, s)) ht hs.2.1
      (w := fun g s ↦ (g k - clockMean g s) ^ 2) (fun _ ↦ by unfold clockMean; fun_prop)
      (hW (t, s) ht.1 hS) hwW⟩

end Incognita.P017
