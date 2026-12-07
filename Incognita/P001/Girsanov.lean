/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.Likelihood
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # P001, `lem:g-like`(c): the change of instance in the limit game

The proof of the frozen statement `Incognita.Statements.P001.likelihood_girsanov`: under
`ℓ_h · Q`, the processes `X_k - h_k τ_k` and `(X_k - h_k τ_k)(X_j - h_j τ_j) - 1{k = j} τ_k` are
martingales of the coordinate filtration.

The paper invokes Girsanov's theorem, which Mathlib does not have. The proof here differentiates
the exponential martingales of `Incognita.P001.likelihood_martingale` in the parameter. Write
`L^h_t = exp(⟨h, X_t⟩ - ½ ∑_k h_k² τ_k(t))` and `Y_k = X_k - h_k τ_k`. For every `h`, `s ≤ t`
and `A ∈ 𝓕_s`, `∫_A L^h_t dQ = ∫_A L^h_s dQ`. The derivative of `ε ↦ L^{h + ε e_k}_t` at `0` is
`Y_k(t) L^h_t`, and the derivative of `ε ↦ (X_k - (h + ε e_j)_k τ_k)(t) L^{h + ε e_j}_t` at `0` is
`(Y_k Y_j - 1{k = j} τ_k)(t) L^h_t`; these derivatives pass under the integral, dominated by
`exp(⟨h, X_t⟩ + 2|X_k(t)| + 2|X_j(t)|)`, whose expectation is finite since
`E[exp⟨v, X_t⟩] ≤ exp(|v|²/2)`. So `∫_A M_t L^h_t dQ = ∫_A M_s L^h_s dQ` for both processes `M`.
Finally, since `L^h` is a martingale, `ℓ_h · Q` and `L^h_t · Q` agree on `𝓕_t`, so
`∫_A M_t d(ℓ_h · Q) = ∫_A M_t L^h_t dQ`.

## Main statements

* `integrable_exp_inner`: `exp⟨v, X_t⟩` is integrable under a limit policy.
* `setIntegral_eq_of_deriv`: differentiation of an identity between integrals in a parameter.
* `setIntegral_lin_mul_likelihood_eq`, `setIntegral_quad_mul_likelihood_eq`: the identities
  `∫_A M_t L^h_t dQ = ∫_A M_s L^h_s dQ`.
* `martingale_withDensity_likelihood`: from these identities to martingales under `ℓ_h · Q`.
* `Incognita.P001.likelihood_girsanov` [INC-P001, Lemma `lem:g-like`(c)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

section Girsanov

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]

/-- Under a limit policy, `exp⟨v, X_t⟩` is integrable: it is at most `exp(|v|²/2) L^v_t`. -/
lemma integrable_exp_inner {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (v : α → ℝ)
    (r : I) : Integrable (fun ω : Omega α ↦ Real.exp (∑ i, v i * ω.1 r i)) Q := by
  have := hQ.isProbabilityMeasure
  have hL := ((likelihood_martingale hQ v).1.integrable r).const_mul
    (Real.exp ((∑ i, v i ^ 2) / 2))
  refine hL.mono' (Continuous.measurable (by fun_prop)).aestronglyMeasurable
    (hQ.ae_mem.mono fun ω hω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : ∑ i, v i ^ 2 * ω.2 r i ≤ ∑ i, v i ^ 2 := Finset.sum_le_sum fun i _ ↦ by
    nlinarith [sq_nonneg (v i), (mem_Icc_of_mem_allocations α hω.2 r i).2]
  linarith

omit [Fintype α] [Nontrivial α] [DecidableEq α] in
/-- `exp(y + c|x|) ≤ exp(y + c x) + exp(y - c x)`, so the left side is integrable when both terms
of the right side are. -/
lemma integrable_exp_add_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {y x : Ω → ℝ}
    (hy : Measurable y) (hx : Measurable x) (c : ℝ)
    (h₁ : Integrable (fun ω ↦ Real.exp (y ω + c * x ω)) μ)
    (h₂ : Integrable (fun ω ↦ Real.exp (y ω - c * x ω)) μ) :
    Integrable (fun ω ↦ Real.exp (y ω + c * |x ω|)) μ := by
  refine (h₁.add h₂).mono' (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
  rcases le_total 0 (x ω) with h | h
  · rw [abs_of_nonneg h]
    linarith [(Real.exp_pos (y ω - c * x ω)).le]
  · rw [abs_of_nonpos h, mul_neg, ← sub_eq_add_neg]
    linarith [(Real.exp_pos (y ω + c * x ω)).le]

/-- The dominating function: `exp(⟨h, X_t⟩ + 2|X_k(t)| + 2|X_j(t)|)` is integrable under a limit
policy. -/
lemma integrable_exp_bound {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (h : α → ℝ)
    (k j : α) (r : I) :
    Integrable (fun ω : Omega α ↦
      Real.exp (∑ i, h i * ω.1 r i + 2 * |ω.1 r k| + 2 * |ω.1 r j|)) Q := by
  have hlin : ∀ c d : ℝ, Integrable (fun ω : Omega α ↦
      Real.exp (∑ i, h i * ω.1 r i + c * ω.1 r j + d * ω.1 r k)) Q := fun c d ↦ by
    convert integrable_exp_inner hQ
      (fun i ↦ h i + (if i = j then c else 0) + (if i = k then d else 0)) r using 3 with ω
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  have hm : ∀ i, Measurable fun ω : Omega α ↦ ω.1 r i := fun i ↦
    Continuous.measurable (by fun_prop)
  have hS : Measurable fun ω : Omega α ↦ ∑ i, h i * ω.1 r i := Continuous.measurable (by fun_prop)
  have hk : ∀ c : ℝ, Integrable (fun ω : Omega α ↦
      Real.exp ((∑ i, h i * ω.1 r i + c * ω.1 r j) + 2 * |ω.1 r k|)) Q := fun c ↦
    integrable_exp_add_abs (hS.add (measurable_const.mul (hm j))) (hm k) 2 (hlin c 2)
      (by simpa [sub_eq_add_neg] using hlin c (-2))
  have := integrable_exp_add_abs (hS.add (measurable_const.mul (continuous_abs.measurable.comp
    (hm k)))) (hm j) 2 (y := fun ω ↦ ∑ i, h i * ω.1 r i + 2 * |ω.1 r k|)
    (by simpa only [add_right_comm] using hk 2)
    (by simpa only [sub_eq_add_neg, add_right_comm, ← neg_mul] using hk (-2))
  exact this

/-! ### Pointwise calculus -/

omit [Fintype α] [Nontrivial α] [DecidableEq α] in
/-- The derivative of `ε ↦ exp(C + ε p - ε² q / 2)`. -/
lemma hasDerivAt_exp_quad (C p q ε : ℝ) :
    HasDerivAt (fun ε ↦ Real.exp (C + ε * p - ε ^ 2 * q / 2))
      ((p - ε * q) * Real.exp (C + ε * p - ε ^ 2 * q / 2)) ε := by
  have h1 : HasDerivAt (fun ε ↦ C + ε * p - ε ^ 2 * q / 2) (p - ε * q) ε := by
    have := (((hasDerivAt_id ε).mul_const p).const_add C).sub
      (((hasDerivAt_pow 2 ε).mul_const q).div_const 2)
    convert this using 1
    · funext x
      rfl
    · rw [show (2 : ℕ) - 1 = 1 from rfl]
      push_cast
      ring
  convert h1.exp using 1
  ring

omit [Nontrivial α] in
/-- The exponent of `L^{h + ε e_k}` is that of `L^h` plus `ε (x_k - h_k a_k) - ε² a_k / 2`. -/
lemma exponent_shift (h : α → ℝ) (k : α) (ε : ℝ) (x a : α → ℝ) :
    ∑ i, (h i + if i = k then ε else 0) * x i -
        (∑ i, (h i + if i = k then ε else 0) ^ 2 * a i) / 2 =
      ∑ i, h i * x i - (∑ i, h i ^ 2 * a i) / 2 + ε * (x k - h k * a k) - ε ^ 2 * a k / 2 := by
  have hsq : ∀ i, (h i + if i = k then ε else 0) ^ 2 * a i =
      h i ^ 2 * a i + if i = k then (2 * h k * ε + ε ^ 2) * a k else 0 := fun i ↦ by
    split_ifs with hi
    · subst hi; ring
    · ring
  simp only [hsq, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

omit [Fintype α] [Nontrivial α] [DecidableEq α] in
/-- `|x| + c ≤ (1 + c) e^{|x|}` for `c ≥ 0`. -/
lemma abs_add_le_mul_exp (x : ℝ) {c : ℝ} (hc : 0 ≤ c) : |x| + c ≤ (1 + c) * Real.exp |x| := by
  have := Real.add_one_le_exp |x|
  nlinarith [abs_nonneg x]

omit [Fintype α] [Nontrivial α] [DecidableEq α] in
/-- For `|ε| < 1`, `0 ≤ a ≤ 1` and `0 ≤ d ≤ 1`, `|x - h a - ε d a| ≤ |x| + (|h| + 1)`. -/
lemma abs_lin_le {x h a ε d : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hε : |ε| < 1) : |x - h * a - ε * d * a| ≤ |x| + (|h| + 1) := by
  have h1 : |h * a| ≤ |h| := by
    rw [abs_mul, abs_of_nonneg ha0]; nlinarith [abs_nonneg h]
  have h2 : |ε * d * a| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hd0]
    have : |ε| * d ≤ 1 := by nlinarith [abs_nonneg ε]
    nlinarith [mul_nonneg (abs_nonneg ε) hd0]
  calc |x - h * a - ε * d * a| ≤ |x - h * a| + |ε * d * a| := abs_sub _ _
    _ ≤ |x| + |h * a| + |ε * d * a| := by gcongr; exact abs_sub _ _
    _ ≤ |x| + (|h| + 1) := by linarith

omit [Fintype α] [Nontrivial α] [DecidableEq α] in
/-- For `|ε| < 1`, `Q₂ ≥ 0` and `0 ≤ a ≤ 1`,
`S - Q₂/2 + ε (x - h a) - ε² a / 2 ≤ S + |x| + (|h| + 1)`. -/
lemma exponent_le {S Q₂ x h a ε : ℝ} (hQ₂ : 0 ≤ Q₂) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hε : |ε| < 1) : S - Q₂ / 2 + ε * (x - h * a) - ε ^ 2 * a / 2 ≤ S + |x| + (|h| + 1) := by
  have h1 : ε * (x - h * a) ≤ |x| + |h| := by
    calc ε * (x - h * a) ≤ |ε * (x - h * a)| := le_abs_self _
      _ = |ε| * |x - h * a| := abs_mul _ _
      _ ≤ 1 * |x - h * a| := by gcongr
      _ ≤ |x| + |h| := by
        rw [one_mul]
        have : |h * a| ≤ |h| := by
          rw [abs_mul, abs_of_nonneg ha0]; nlinarith [abs_nonneg h]
        linarith [abs_sub x (h * a)]
  nlinarith [sq_nonneg ε, mul_nonneg (sq_nonneg ε) ha0]

omit [Fintype α] [Nontrivial α] [DecidableEq α] in
/-- The domination of the derivative of `ε ↦ L^{h + ε e_k}`. -/
lemma abs_lin_deriv_le {S Q₂ x h a ε : ℝ} (hQ₂ : 0 ≤ Q₂) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hε : |ε| < 1) :
    |(x - h * a - ε * a) * Real.exp (S - Q₂ / 2 + ε * (x - h * a) - ε ^ 2 * a / 2)| ≤
      (1 + (1 + (|h| + 1)) * (1 + (|h| + 1))) * Real.exp (|h| + 1) *
        Real.exp (S + 2 * |x| + 2 * |x|) := by
  have hc : 0 ≤ |h| + 1 := by positivity
  have hP : |x - h * a - ε * a| ≤ |x| + (|h| + 1) := by
    simpa using abs_lin_le (x := x) (h := h) (d := 1) ha0 ha1 zero_le_one le_rfl hε
  have hE := exponent_le (S := S) (Q₂ := Q₂) (x := x) (h := h) hQ₂ ha0 ha1 hε
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |x - h * a - ε * a| * Real.exp (S - Q₂ / 2 + ε * (x - h * a) - ε ^ 2 * a / 2)
      ≤ (|x| + (|h| + 1)) * Real.exp (S + |x| + (|h| + 1)) :=
        mul_le_mul hP (Real.exp_le_exp.2 hE) (Real.exp_pos _).le (by positivity)
    _ ≤ ((1 + (|h| + 1)) * Real.exp |x|) * Real.exp (S + |x| + (|h| + 1)) := by
        gcongr; exact abs_add_le_mul_exp x hc
    _ = (1 + (|h| + 1)) * Real.exp (|h| + 1) * Real.exp (S + 2 * |x|) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
    _ ≤ (1 + (1 + (|h| + 1)) * (1 + (|h| + 1))) * Real.exp (|h| + 1) *
        Real.exp (S + 2 * |x| + 2 * |x|) := by
        gcongr
        · nlinarith
        · linarith [abs_nonneg x]

omit [Fintype α] [Nontrivial α] [DecidableEq α] in
/-- The domination of the derivative of `ε ↦ (x_k - (h + ε e_j)_k a_k) L^{h + ε e_j}`, with
`d = 1{k = j}`. -/
lemma abs_quad_deriv_le {S Q₂ xk xj hk hj ak aj ε d : ℝ} (hQ₂ : 0 ≤ Q₂) (hak0 : 0 ≤ ak)
    (hak1 : ak ≤ 1) (haj0 : 0 ≤ aj) (haj1 : aj ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hε : |ε| < 1) :
    |(-(d * ak) + (xk - hk * ak - ε * d * ak) * (xj - hj * aj - ε * aj)) *
        Real.exp (S - Q₂ / 2 + ε * (xj - hj * aj) - ε ^ 2 * aj / 2)| ≤
      (1 + (1 + (|hk| + 1)) * (1 + (|hj| + 1))) * Real.exp (|hj| + 1) *
        Real.exp (S + 2 * |xk| + 2 * |xj|) := by
  have hck : 0 ≤ |hk| + 1 := by positivity
  have hcj : 0 ≤ |hj| + 1 := by positivity
  have hk' := abs_lin_le (x := xk) (h := hk) hak0 hak1 hd0 hd1 hε
  have hj' : |xj - hj * aj - ε * aj| ≤ |xj| + (|hj| + 1) := by
    simpa using abs_lin_le (x := xj) (h := hj) (d := 1) haj0 haj1 zero_le_one le_rfl hε
  have hda : |d * ak| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hd0, abs_of_nonneg hak0]; nlinarith
  have hE := exponent_le (S := S) (Q₂ := Q₂) (x := xj) (h := hj) hQ₂ haj0 haj1 hε
  have hek := Real.add_one_le_exp |xk|
  have hej := Real.add_one_le_exp |xj|
  have hxk := abs_add_le_mul_exp xk hck
  have hxj := abs_add_le_mul_exp xj hcj
  have hprod : (|xk| + (|hk| + 1)) * (|xj| + (|hj| + 1)) ≤
      (1 + (|hk| + 1)) * (1 + (|hj| + 1)) * (Real.exp |xk| * Real.exp |xj|) := by
    calc (|xk| + (|hk| + 1)) * (|xj| + (|hj| + 1))
        ≤ ((1 + (|hk| + 1)) * Real.exp |xk|) * ((1 + (|hj| + 1)) * Real.exp |xj|) :=
          mul_le_mul hxk hxj (by positivity) (by positivity)
      _ = _ := by ring
  have hone : 1 ≤ Real.exp |xk| * Real.exp |xj| := by
    nlinarith [abs_nonneg xk, abs_nonneg xj]
  have hP : |-(d * ak) + (xk - hk * ak - ε * d * ak) * (xj - hj * aj - ε * aj)| ≤
      (1 + (1 + (|hk| + 1)) * (1 + (|hj| + 1))) * (Real.exp |xk| * Real.exp |xj|) := by
    calc |-(d * ak) + (xk - hk * ak - ε * d * ak) * (xj - hj * aj - ε * aj)|
        ≤ |d * ak| + |xk - hk * ak - ε * d * ak| * |xj - hj * aj - ε * aj| := by
          rw [← abs_mul, ← abs_neg (d * ak)]; exact abs_add_le _ _
      _ ≤ 1 + (|xk| + (|hk| + 1)) * (|xj| + (|hj| + 1)) := by
          gcongr
      _ ≤ _ := by nlinarith
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |-(d * ak) + (xk - hk * ak - ε * d * ak) * (xj - hj * aj - ε * aj)| *
        Real.exp (S - Q₂ / 2 + ε * (xj - hj * aj) - ε ^ 2 * aj / 2)
      ≤ (1 + (1 + (|hk| + 1)) * (1 + (|hj| + 1))) * (Real.exp |xk| * Real.exp |xj|) *
          Real.exp (S + |xj| + (|hj| + 1)) :=
        mul_le_mul hP (Real.exp_le_exp.2 hE) (Real.exp_pos _).le (by positivity)
    _ = (1 + (1 + (|hk| + 1)) * (1 + (|hj| + 1))) * Real.exp (|hj| + 1) *
          Real.exp (S + |xk| + 2 * |xj|) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; ring
    _ ≤ _ := by gcongr; linarith [abs_nonneg xk]

/-! ### Differentiation of the exponential martingales -/

omit [Nontrivial α] [DecidableEq α] in
/-- On the allocations, `∑_i h_i² τ_i(r) ≥ 0`. -/
lemma sum_sq_mul_nonneg (h : α → ℝ) {ω : Omega α} (hω : ω.2 ∈ allocations α) (r : I) :
    0 ≤ ∑ i, h i ^ 2 * ω.2 r i :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (mem_Icc_of_mem_allocations α hω r i).1

/-- `Y_k(r) L^h_r` is integrable under a limit policy. -/
lemma integrable_lin_mul_likelihood {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) (k : α) (r : I) :
    Integrable (fun ω : Omega α ↦ (ω.1 r k - h k * ω.2 r k) *
      Real.exp (∑ i, h i * ω.1 r i - (∑ i, h i ^ 2 * ω.2 r i) / 2)) Q := by
  refine ((integrable_exp_bound hQ h k k r).const_mul
    ((1 + (1 + (|h k| + 1)) * (1 + (|h k| + 1))) * Real.exp (|h k| + 1))).mono'
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable (hQ.ae_mem.mono fun ω hω ↦ ?_)
  have := abs_lin_deriv_le (S := ∑ i, h i * ω.1 r i) (x := ω.1 r k) (h := h k) (ε := 0)
    (sum_sq_mul_nonneg h hω.2 r) (mem_Icc_of_mem_allocations α hω.2 r k).1
    (mem_Icc_of_mem_allocations α hω.2 r k).2 (by simp)
  simpa [Real.norm_eq_abs] using this

/-- The derivative of `ε ↦ ∫_A L^{h + ε e_k}_r dQ` at `0` is `∫_A Y_k(r) L^h_r dQ`. -/
lemma hasDerivAt_setIntegral_lin {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) (k : α) (r : I) (A : Set (Omega α)) :
    HasDerivAt (fun ε ↦ ∫ ω in A,
        Real.exp ((∑ i, h i * ω.1 r i - (∑ i, h i ^ 2 * ω.2 r i) / 2) +
          ε * (ω.1 r k - h k * ω.2 r k) - ε ^ 2 * ω.2 r k / 2) ∂Q)
      (∫ ω in A, (ω.1 r k - h k * ω.2 r k) *
        Real.exp (∑ i, h i * ω.1 r i - (∑ i, h i ^ 2 * ω.2 r i) / 2) ∂Q) 0 := by
  have := hQ.isProbabilityMeasure
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Q.restrict A)
    (F := fun ε ω ↦ Real.exp ((∑ i, h i * ω.1 r i - (∑ i, h i ^ 2 * ω.2 r i) / 2) +
      ε * (ω.1 r k - h k * ω.2 r k) - ε ^ 2 * ω.2 r k / 2))
    (F' := fun ε ω ↦ ((ω.1 r k - h k * ω.2 r k) - ε * ω.2 r k) *
      Real.exp ((∑ i, h i * ω.1 r i - (∑ i, h i ^ 2 * ω.2 r i) / 2) +
        ε * (ω.1 r k - h k * ω.2 r k) - ε ^ 2 * ω.2 r k / 2))
    (bound := fun ω ↦ (1 + (1 + (|h k| + 1)) * (1 + (|h k| + 1))) * Real.exp (|h k| + 1) *
      Real.exp (∑ i, h i * ω.1 r i + 2 * |ω.1 r k| + 2 * |ω.1 r k|))
    (x₀ := 0) (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall fun ε ↦ (Continuous.measurable (by fun_prop)).aestronglyMeasurable)
    (((likelihood_martingale hQ h).1.integrable r).integrableOn.congr
      (ae_of_all _ fun ω ↦ by simp))
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable
    (ae_restrict_of_ae (hQ.ae_mem.mono fun ω hω ε hε ↦ by
      rw [Real.norm_eq_abs]
      exact abs_lin_deriv_le (sum_sq_mul_nonneg h hω.2 r)
        (mem_Icc_of_mem_allocations α hω.2 r k).1 (mem_Icc_of_mem_allocations α hω.2 r k).2
        (by simpa [Real.dist_eq] using hε)))
    ((integrable_exp_bound hQ h k k r).const_mul _).integrableOn
    (ae_of_all _ fun ω ε _ ↦ hasDerivAt_exp_quad _ _ _ ε)
  simpa using hd.2

/-- **Step 1.** `∫_A Y_k(t) L^h_t dQ = ∫_A Y_k(s) L^h_s dQ` for `s ≤ t` and `A ∈ 𝓕_s`: the
derivative in `ε` at `0` of the martingale identity of `L^{h + ε e_k}`. -/
lemma setIntegral_lin_mul_likelihood_eq {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) (k : α) {s t : I} (hst : s ≤ t) {A : Set (Omega α)}
    (hA : MeasurableSet[filtration α s] A) :
    ∫ ω in A, (ω.1 t k - h k * ω.2 t k) *
        Real.exp (∑ i, h i * ω.1 t i - (∑ i, h i ^ 2 * ω.2 t i) / 2) ∂Q =
      ∫ ω in A, (ω.1 s k - h k * ω.2 s k) *
        Real.exp (∑ i, h i * ω.1 s i - (∑ i, h i ^ 2 * ω.2 s i) / 2) ∂Q := by
  have := hQ.isProbabilityMeasure
  have hFeq : (fun ε ↦ ∫ ω in A,
      Real.exp ((∑ i, h i * ω.1 t i - (∑ i, h i ^ 2 * ω.2 t i) / 2) +
        ε * (ω.1 t k - h k * ω.2 t k) - ε ^ 2 * ω.2 t k / 2) ∂Q) = fun ε ↦ ∫ ω in A,
      Real.exp ((∑ i, h i * ω.1 s i - (∑ i, h i ^ 2 * ω.2 s i) / 2) +
        ε * (ω.1 s k - h k * ω.2 s k) - ε ^ 2 * ω.2 s k / 2) ∂Q := by
    funext ε
    have hM := (likelihood_martingale hQ (fun i ↦ h i + if i = k then ε else 0)).1.setIntegral_eq
      hst hA
    simp only [exponent_shift] at hM
    exact hM.symm
  have ht := hasDerivAt_setIntegral_lin hQ h k t A
  rw [hFeq] at ht
  exact ht.unique (hasDerivAt_setIntegral_lin hQ h k s A)

/-- `(Y_k Y_j - 1{k = j} τ_k)(r) L^h_r` is integrable under a limit policy. -/
lemma integrable_quad_mul_likelihood {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) (k j : α) (r : I) :
    Integrable (fun ω : Omega α ↦ ((ω.1 r k - h k * ω.2 r k) * (ω.1 r j - h j * ω.2 r j) -
      if k = j then ω.2 r k else 0) *
        Real.exp (∑ i, h i * ω.1 r i - (∑ i, h i ^ 2 * ω.2 r i) / 2)) Q := by
  refine ((integrable_exp_bound hQ h k j r).const_mul
    ((1 + (1 + (|h k| + 1)) * (1 + (|h j| + 1))) * Real.exp (|h j| + 1))).mono'
    (Continuous.measurable (by split_ifs <;> fun_prop)).aestronglyMeasurable
    (hQ.ae_mem.mono fun ω hω ↦ ?_)
  have hd0 : (0 : ℝ) ≤ if k = j then 1 else 0 := by split_ifs <;> norm_num
  have hd1 : (if k = j then 1 else 0 : ℝ) ≤ 1 := by split_ifs <;> norm_num
  have := abs_quad_deriv_le (S := ∑ i, h i * ω.1 r i) (xk := ω.1 r k) (xj := ω.1 r j)
    (hk := h k) (hj := h j) (ε := 0) (sum_sq_mul_nonneg h hω.2 r)
    (mem_Icc_of_mem_allocations α hω.2 r k).1 (mem_Icc_of_mem_allocations α hω.2 r k).2
    (mem_Icc_of_mem_allocations α hω.2 r j).1 (mem_Icc_of_mem_allocations α hω.2 r j).2
    hd0 hd1 (by simp)
  rw [Real.norm_eq_abs]
  convert this using 3
  · split_ifs <;> simp
    ring
  · simp

/-- The derivative of `ε ↦ ∫_A (X_k - (h + ε e_j)_k τ_k)(r) L^{h + ε e_j}_r dQ` at `0` is
`∫_A (Y_k Y_j - 1{k = j} τ_k)(r) L^h_r dQ`. -/
lemma hasDerivAt_setIntegral_quad {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) (k j : α) (r : I) (A : Set (Omega α)) :
    HasDerivAt (fun ε ↦ ∫ ω in A,
        (ω.1 r k - h k * ω.2 r k - ε * (if k = j then 1 else 0) * ω.2 r k) *
          Real.exp ((∑ i, h i * ω.1 r i - (∑ i, h i ^ 2 * ω.2 r i) / 2) +
            ε * (ω.1 r j - h j * ω.2 r j) - ε ^ 2 * ω.2 r j / 2) ∂Q)
      (∫ ω in A, ((ω.1 r k - h k * ω.2 r k) * (ω.1 r j - h j * ω.2 r j) -
        if k = j then ω.2 r k else 0) *
          Real.exp (∑ i, h i * ω.1 r i - (∑ i, h i ^ 2 * ω.2 r i) / 2) ∂Q) 0 := by
  have := hQ.isProbabilityMeasure
  have hd0 : (0 : ℝ) ≤ if k = j then 1 else 0 := by split_ifs <;> norm_num
  have hd1 : (if k = j then 1 else 0 : ℝ) ≤ 1 := by split_ifs <;> norm_num
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Q.restrict A)
    (F := fun ε ω ↦ (ω.1 r k - h k * ω.2 r k - ε * (if k = j then 1 else 0) * ω.2 r k) *
      Real.exp ((∑ i, h i * ω.1 r i - (∑ i, h i ^ 2 * ω.2 r i) / 2) +
        ε * (ω.1 r j - h j * ω.2 r j) - ε ^ 2 * ω.2 r j / 2))
    (F' := fun ε ω ↦ (-((if k = j then 1 else 0) * ω.2 r k) +
      (ω.1 r k - h k * ω.2 r k - ε * (if k = j then 1 else 0) * ω.2 r k) *
        (ω.1 r j - h j * ω.2 r j - ε * ω.2 r j)) *
      Real.exp ((∑ i, h i * ω.1 r i - (∑ i, h i ^ 2 * ω.2 r i) / 2) +
        ε * (ω.1 r j - h j * ω.2 r j) - ε ^ 2 * ω.2 r j / 2))
    (bound := fun ω ↦ (1 + (1 + (|h k| + 1)) * (1 + (|h j| + 1))) * Real.exp (|h j| + 1) *
      Real.exp (∑ i, h i * ω.1 r i + 2 * |ω.1 r k| + 2 * |ω.1 r j|))
    (x₀ := 0) (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall fun ε ↦ (Continuous.measurable (by fun_prop)).aestronglyMeasurable)
    ((integrable_lin_mul_likelihood hQ h k r).integrableOn.congr
      (ae_of_all _ fun ω ↦ by simp))
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable
    (ae_restrict_of_ae (hQ.ae_mem.mono fun ω hω ε hε ↦ by
      rw [Real.norm_eq_abs]
      exact abs_quad_deriv_le (sum_sq_mul_nonneg h hω.2 r)
        (mem_Icc_of_mem_allocations α hω.2 r k).1 (mem_Icc_of_mem_allocations α hω.2 r k).2
        (mem_Icc_of_mem_allocations α hω.2 r j).1 (mem_Icc_of_mem_allocations α hω.2 r j).2
        hd0 hd1 (by simpa [Real.dist_eq] using hε)))
    ((integrable_exp_bound hQ h k j r).const_mul _).integrableOn
    (ae_of_all _ fun ω ε _ ↦ by
      have hP : HasDerivAt (fun ε ↦ ω.1 r k - h k * ω.2 r k -
          ε * (if k = j then 1 else 0) * ω.2 r k) (-((if k = j then 1 else 0) * ω.2 r k)) ε := by
        have := ((hasDerivAt_id ε).mul_const ((if k = j then 1 else 0) * ω.2 r k)).const_sub
          (ω.1 r k - h k * ω.2 r k)
        convert this using 1
        · funext ε
          simp only [id, mul_assoc]
        · simp
      convert hP.mul (hasDerivAt_exp_quad _ _ _ ε) using 1
      ring)
  convert hd.2 using 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only
  split_ifs <;> simp
  ring

/-- **Step 2.** `∫_A (Y_k Y_j - 1{k = j} τ_k)(t) L^h_t dQ =
∫_A (Y_k Y_j - 1{k = j} τ_k)(s) L^h_s dQ` for `s ≤ t` and `A ∈ 𝓕_s`: the derivative in `ε` at
`0` of Step 1 for `h + ε e_j`. -/
lemma setIntegral_quad_mul_likelihood_eq {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) (k j : α) {s t : I} (hst : s ≤ t) {A : Set (Omega α)}
    (hA : MeasurableSet[filtration α s] A) :
    ∫ ω in A, ((ω.1 t k - h k * ω.2 t k) * (ω.1 t j - h j * ω.2 t j) -
        if k = j then ω.2 t k else 0) *
        Real.exp (∑ i, h i * ω.1 t i - (∑ i, h i ^ 2 * ω.2 t i) / 2) ∂Q =
      ∫ ω in A, ((ω.1 s k - h k * ω.2 s k) * (ω.1 s j - h j * ω.2 s j) -
        if k = j then ω.2 s k else 0) *
        Real.exp (∑ i, h i * ω.1 s i - (∑ i, h i ^ 2 * ω.2 s i) / 2) ∂Q := by
  have hfac : ∀ ε x a : ℝ, x - (h k + if k = j then ε else 0) * a =
      x - h k * a - ε * (if k = j then 1 else 0) * a := fun ε x a ↦ by
    split_ifs <;> ring
  have hFeq : (fun ε ↦ ∫ ω in A,
      (ω.1 t k - h k * ω.2 t k - ε * (if k = j then 1 else 0) * ω.2 t k) *
        Real.exp ((∑ i, h i * ω.1 t i - (∑ i, h i ^ 2 * ω.2 t i) / 2) +
          ε * (ω.1 t j - h j * ω.2 t j) - ε ^ 2 * ω.2 t j / 2) ∂Q) = fun ε ↦ ∫ ω in A,
      (ω.1 s k - h k * ω.2 s k - ε * (if k = j then 1 else 0) * ω.2 s k) *
        Real.exp ((∑ i, h i * ω.1 s i - (∑ i, h i ^ 2 * ω.2 s i) / 2) +
          ε * (ω.1 s j - h j * ω.2 s j) - ε ^ 2 * ω.2 s j / 2) ∂Q := by
    funext ε
    have hM := setIntegral_lin_mul_likelihood_eq hQ (fun i ↦ h i + if i = j then ε else 0) k
      hst hA
    simp only [exponent_shift, hfac] at hM
    exact hM
  have ht := hasDerivAt_setIntegral_quad hQ h k j t A
  rw [hFeq] at ht
  exact ht.unique (hasDerivAt_setIntegral_quad hQ h k j s A)

/-! ### Martingales under `ℓ_h · Q` -/

/-- Since `L^h` is a martingale with `L^h_1 = ℓ_h`, the measures `ℓ_h · Q` and `L^h_t · Q` agree
on `𝓕_t`. -/
lemma trim_withDensity_likelihood {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (h : α → ℝ)
    (t : I) :
    (Q.withDensity fun ω ↦ ENNReal.ofReal (likelihood α h ω)).trim ((filtration α).le t) =
      (Q.withDensity fun ω ↦ ENNReal.ofReal
        (Real.exp (∑ i, h i * ω.1 t i - (∑ i, h i ^ 2 * ω.2 t i) / 2))).trim
        ((filtration α).le t) := by
  have := hQ.isProbabilityMeasure
  have hM := (likelihood_martingale hQ h).1
  refine @Measure.ext _ (filtration α t) _ _ fun B hB ↦ ?_
  have hB' := (filtration α).le t B hB
  rw [trim_measurableSet_eq _ hB, trim_measurableSet_eq _ hB, withDensity_apply _ hB',
    withDensity_apply _ hB']
  have h1 := hM.setIntegral_eq (unitInterval.le_one' (t := t)) hB
  simp only [likelihood]
  rw [← ofReal_integral_eq_lintegral_ofReal (hM.integrable 1).integrableOn
      (ae_of_all _ fun ω ↦ (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal (hM.integrable t).integrableOn
      (ae_of_all _ fun ω ↦ (Real.exp_pos _).le), h1]

/-- For an `𝓕_t`-measurable `g`, `∫ g d(ℓ_h · Q) = ∫ L^h_t g dQ`. -/
lemma integral_withDensity_likelihood_eq {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) (t : I) {g : Omega α → ℝ} (hg : StronglyMeasurable[filtration α t] g) :
    ∫ ω, g ω ∂(Q.withDensity fun ω ↦ ENNReal.ofReal (likelihood α h ω)) =
      ∫ ω, g ω * Real.exp (∑ i, h i * ω.1 t i - (∑ i, h i ^ 2 * ω.2 t i) / 2) ∂Q := by
  have hmeas : Measurable fun ω : Omega α ↦ ENNReal.ofReal
      (Real.exp (∑ i, h i * ω.1 t i - (∑ i, h i ^ 2 * ω.2 t i) / 2)) :=
    ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  rw [integral_trim ((filtration α).le t) hg, trim_withDensity_likelihood hQ h t,
    ← integral_trim ((filtration α).le t) hg, integral_withDensity_eq_integral_toReal_smul
      hmeas (ae_of_all _ fun ω ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

/-- For an `𝓕_t`-measurable `g` with `g L^h_t` integrable under `Q`, `g` is integrable under
`ℓ_h · Q`. -/
lemma integrable_withDensity_likelihood {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) (t : I) {g : Omega α → ℝ} (hg : StronglyMeasurable[filtration α t] g)
    (hint : Integrable (fun ω ↦ g ω *
      Real.exp (∑ i, h i * ω.1 t i - (∑ i, h i ^ 2 * ω.2 t i) / 2)) Q) :
    Integrable g (Q.withDensity fun ω ↦ ENNReal.ofReal (likelihood α h ω)) := by
  have hmeas : Measurable fun ω : Omega α ↦ ENNReal.ofReal
      (Real.exp (∑ i, h i * ω.1 t i - (∑ i, h i ^ 2 * ω.2 t i) / 2)) :=
    ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
  refine integrable_of_integrable_trim ((filtration α).le t) ?_
  rw [trim_withDensity_likelihood hQ h t]
  refine Integrable.trim _ ?_ hg
  rw [integrable_withDensity_iff hmeas (ae_of_all _ fun ω ↦ ENNReal.ofReal_lt_top)]
  refine hint.congr (ae_of_all _ fun ω ↦ ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- **Step 3.** An adapted process `M` with `M_t L^h_t` integrable and
`∫_A M_t L^h_t dQ = ∫_A M_s L^h_s dQ` for `s ≤ t`, `A ∈ 𝓕_s`, is a martingale under `ℓ_h · Q`. -/
lemma martingale_withDensity_likelihood {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) {M : I → Omega α → ℝ} (hM : StronglyAdapted (filtration α) M)
    (hint : ∀ t, Integrable (fun ω ↦ M t ω *
      Real.exp (∑ i, h i * ω.1 t i - (∑ i, h i ^ 2 * ω.2 t i) / 2)) Q)
    (hset : ∀ s t : I, s ≤ t → ∀ A, MeasurableSet[filtration α s] A →
      ∫ ω in A, M t ω * Real.exp (∑ i, h i * ω.1 t i - (∑ i, h i ^ 2 * ω.2 t i) / 2) ∂Q =
        ∫ ω in A, M s ω * Real.exp (∑ i, h i * ω.1 s i - (∑ i, h i ^ 2 * ω.2 s i) / 2) ∂Q) :
    Martingale M (filtration α) (Q.withDensity fun ω ↦ ENNReal.ofReal (likelihood α h ω)) := by
  have := hQ.isProbabilityMeasure
  have : IsFiniteMeasure (Q.withDensity fun ω ↦ ENNReal.ofReal (likelihood α h ω)) :=
    isFiniteMeasure_withDensity_ofReal ((likelihood_martingale hQ h).1.integrable 1).2
  have hM' := martingale_map (P := Q.withDensity fun ω ↦ ENNReal.ofReal (likelihood α h ω))
    measurable_id hM (fun t ↦ integrable_withDensity_likelihood hQ h t (hM t) (hint t))
    fun s t hst A hA ↦ ?_
  · rwa [Measure.map_id] at hM'
  have hAt : MeasurableSet[filtration α t] A := (filtration α).mono hst A hA
  have hAm : MeasurableSet A := (filtration α).le s A hA
  have key : ∀ r : I, MeasurableSet[filtration α r] A →
      ∫ ω in A, M r ω ∂(Q.withDensity fun ω ↦ ENNReal.ofReal (likelihood α h ω)) =
        ∫ ω in A, M r ω * Real.exp (∑ i, h i * ω.1 r i - (∑ i, h i ^ 2 * ω.2 r i) / 2) ∂Q :=
    fun r hAr ↦ by
      rw [← integral_indicator hAm, integral_withDensity_likelihood_eq hQ h r
        ((hM r).indicator hAr), ← integral_indicator hAm]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : ω ∈ A <;> simp [hω]
  simp only [Set.preimage_id, id]
  rw [key t hAt, key s hA]
  exact hset s t hst A hA

end Girsanov

/-- [INC-P001, Lemma `lem:g-like`(c)] For a limit policy `Q` and `h ∈ ℝ^K`, under `ℓ_h · Q` the
processes `X_k - h_k τ_k` and `(X_k - h_k τ_k)(X_j - h_j τ_j) - 1{k = j} τ_k` are martingales of
the coordinate filtration: Steps 1 and 2 (`setIntegral_lin_mul_likelihood_eq`,
`setIntegral_quad_mul_likelihood_eq`) and Step 3 (`martingale_withDensity_likelihood`). -/
theorem likelihood_girsanov
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q) (h : α → ℝ) :
    (∀ k, MeasureTheory.Martingale (fun t ω ↦ ω.1 t k - h k * ω.2 t k)
        (Incognita.StochasticBandits.LimitGame.filtration α)
        (Q.withDensity fun ω ↦
          ENNReal.ofReal (Incognita.StochasticBandits.LimitGame.likelihood α h ω))) ∧
      ∀ k j, MeasureTheory.Martingale
        (fun t ω ↦ (ω.1 t k - h k * ω.2 t k) * (ω.1 t j - h j * ω.2 t j) -
          if k = j then ω.2 t k else 0)
        (Incognita.StochasticBandits.LimitGame.filtration α)
        (Q.withDensity fun ω ↦
          ENNReal.ofReal (Incognita.StochasticBandits.LimitGame.likelihood α h ω)) := by
  refine ⟨fun k ↦ martingale_withDensity_likelihood hQ h (fun t ↦ ?_)
      (integrable_lin_mul_likelihood hQ h k)
      fun s t hst A hA ↦ setIntegral_lin_mul_likelihood_eq hQ h k hst hA,
    fun k j ↦ martingale_withDensity_likelihood hQ h (fun t ↦ ?_)
      (integrable_quad_mul_likelihood hQ h k j)
      fun s t hst A hA ↦ setIntegral_quad_mul_likelihood_eq hQ h k j hst hA⟩
  · exact stronglyMeasurable_comp_coord (g := fun p ↦ p.1 k - h k * p.2 k) (by fun_prop) t
  · by_cases hkj : k = j
    · simpa [hkj] using stronglyMeasurable_comp_coord
        (g := fun p ↦ (p.1 j - h j * p.2 j) * (p.1 j - h j * p.2 j) - p.2 j) (by fun_prop) t
    · simpa [hkj] using stronglyMeasurable_comp_coord
        (g := fun p ↦ (p.1 k - h k * p.2 k) * (p.1 j - h j * p.2 j)) (by fun_prop) t

end Incognita.P001
