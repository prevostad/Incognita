/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.KeyBound

/-! # P004, Lemma `lem:moments`: moments of the dual statistic

* `Incognita.P004.moments_exp_kinf` ([INC-P004, Lemma `lem:moments`(a)]): for `P ∈ 𝒮`,
  `μ < m(P)`, an i.i.d. sequence of law `P`, `s ≥ 1` and `γ ≥ 1`,
  `E exp(γ s 𝒦_inf(P̂_s, μ)) ≤ e^γ (2s + 1) max {1, φ(γ)}^s`, and
  `E exp(s 𝒦_inf(P̂_s, μ)) ≤ e (2s + 1)`;
* `Incognita.P004.moments_holder` ([INC-P004, Lemma `lem:moments`(b)]): under a moment of order
  `γ₀ > 1`, some `γ ∈ (1, γ₀]` has `φ(γ) ≤ 1`, and for every such `γ`,
  `E[s exp(s 𝒦_inf(P̂_s, μ)) 1_E] ≤ e s (2s + 1)^{1/γ} ℙ(E)^{1 - 1/γ}`.

The proof follows the paper. Pointwise (`exp_mul_dInf_empirical_le`), the dual identity
([INC-P004, Lemma `lem:dualfacts`(c)], `kinf_empirical_dual`) and the grid
([INC-P004, Lemma `lem:grid`], `grid_max_le`) bound `exp(γ s 𝒦_inf(P̂_s, μ))` by
`e^γ ∑_{k ≤ 2s} ∏_l (1 - λ_k (X_l - μ))^γ`, a measurable function of the sequence. Its
expectation is computed on the law `P^ℕ` of the sequence (`lintegral_gridSum_le`): by
independence each product has expectation `f(λ_k)^s`, and `f(λ) ≤ max {1, φ(γ)}` by convexity of
`u ↦ u^γ` (`lintegral_ofReal_one_sub_mul_rpow_le`).

For the exponent of (b) (`exists_lintegral_rpow_le_one`), the paper uses the continuity of `φ`
on `[1, γ₀]` (dominated convergence); we use instead the weighted AM-GM inequality
`u^{(1-t) + tγ₀} ≤ (1-t) u + t u^{γ₀}`, so that `φ(1 + t(γ₀ - 1)) ≤ (1-t) φ(1) + t φ(γ₀)`, which is
at most `1` for a small explicit `t > 0` since `φ(1) < 1` and `φ(γ₀) < ∞`. The Hölder bound
(`setLIntegral_exp_dInf_le`) is Hölder's inequality with the exponents `γ` and `γ/(γ - 1)`,
applied to the measurable bound of the pointwise step raised to the power `1/γ`.
-/

@[expose] public section

open MeasureTheory LMLExplore.Bandits Set Finset

open scoped ENNReal

namespace Incognita.P004

open Incognita.StochasticBandits

/-- The convexity step of [INC-P004, proof of Lemma `lem:moments`(a), Step 1], pointwise: for
`x ≤ 1`, `μ < 1`, `λ ∈ [0, 1/(1-μ)]` and `γ ≥ 1`, with `t = λ(1-μ) ∈ [0, 1]`,
`(1 - λ(x - μ))^γ ≤ (1 - t) + t ((1 - x)/(1 - μ))^γ`, since
`1 - λ(x - μ) = (1 - t) · 1 + t (1 - x)/(1 - μ)` and `u ↦ u^γ` is convex on `[0, ∞)`. -/
lemma one_sub_mul_rpow_le {x μ lam γ : ℝ} (hx : x ≤ 1) (hμ : μ < 1)
    (hlam : lam ∈ Icc 0 (1 / (1 - μ))) (hγ : 1 ≤ γ) :
    (1 - lam * (x - μ)) ^ γ ≤
      (1 - lam * (1 - μ)) + lam * (1 - μ) * ((1 - x) / (1 - μ)) ^ γ := by
  have hc : 0 < 1 - μ := by linarith
  have ht0 : 0 ≤ lam * (1 - μ) := mul_nonneg hlam.1 hc.le
  have ht1 : lam * (1 - μ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hlam.2 hc.le
    rwa [one_div, inv_mul_cancel₀ hc.ne'] at this
  have hu : 0 ≤ (1 - x) / (1 - μ) := div_nonneg (by linarith) hc.le
  have hconv := (convexOn_rpow hγ).2 (mem_Ici.2 zero_le_one) (mem_Ici.2 hu)
    (show 0 ≤ 1 - lam * (1 - μ) by linarith) ht0 (by ring)
  have heq : (1 - lam * (1 - μ)) • (1 : ℝ) + (lam * (1 - μ)) • ((1 - x) / (1 - μ)) =
      1 - lam * (x - μ) := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [heq] at hconv
  simpa only [smul_eq_mul, Real.one_rpow, mul_one] using hconv

variable {P : Measure ℝ} {μ : ℝ}

/-- [INC-P004, proof of Lemma `lem:moments`(a), Step 1, the convexity bound] For `P ∈ 𝒮`,
`μ < 1`, `γ ≥ 1` and `λ ∈ [0, 1/(1-μ)]`, `f(λ) = E_P (1 - λ(X - μ))^γ ≤ max {1, φ(γ)}` with
`φ(γ) = E_P ((1 - X)/(1 - μ))^γ`, in `[0, ∞]`: by `one_sub_mul_rpow_le`,
`f(λ) ≤ (1 - t) + t φ(γ)` with `t ∈ [0, 1]`. -/
lemma lintegral_ofReal_one_sub_mul_rpow_le (hP : P ∈ semiBoundedLaws) (hμ : μ < 1) {γ : ℝ}
    (hγ : 1 ≤ γ) {lam : ℝ} (hlam : lam ∈ Icc 0 (1 / (1 - μ))) :
    ∫⁻ x, ENNReal.ofReal (1 - lam * (x - μ)) ^ γ ∂P ≤
      max 1 (∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P) := by
  have := hP.1
  have hc : 0 < 1 - μ := by linarith
  have ht0 : 0 ≤ lam * (1 - μ) := mul_nonneg hlam.1 hc.le
  have ht1 : lam * (1 - μ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hlam.2 hc.le
    rwa [one_div, inv_mul_cancel₀ hc.ne'] at this
  set t := lam * (1 - μ) with ht
  set φ := ∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P with hφ
  have hm : Measurable fun x : ℝ ↦ ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ := by fun_prop
  calc ∫⁻ x, ENNReal.ofReal (1 - lam * (x - μ)) ^ γ ∂P
      ≤ ∫⁻ x, (ENNReal.ofReal (1 - t) +
          ENNReal.ofReal t * ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hP.2.1] with x hx
        have hb : 0 ≤ 1 - lam * (x - μ) := by
          have : lam * (x - μ) ≤ lam * (1 - μ) := mul_le_mul_of_nonneg_left (by linarith) hlam.1
          linarith
        have hu : 0 ≤ (1 - x) / (1 - μ) := div_nonneg (by linarith) hc.le
        rw [ENNReal.ofReal_rpow_of_nonneg hb (by linarith),
          ENNReal.ofReal_rpow_of_nonneg hu (by linarith), ← ENNReal.ofReal_mul ht0,
          ← ENNReal.ofReal_add (by linarith) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (one_sub_mul_rpow_le hx hμ hlam hγ)
    _ = ENNReal.ofReal (1 - t) + ENNReal.ofReal t * φ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hm]
    _ ≤ ENNReal.ofReal (1 - t) * max 1 φ + ENNReal.ofReal t * max 1 φ := by
        gcongr
        · exact le_mul_of_one_le_right' (le_max_left _ _)
        · exact le_max_right _ _
    _ = max 1 φ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by linarith) ht0, sub_add_cancel, ENNReal.ofReal_one,
          one_mul]

/-- The grid points `λ_k = k/(2cs)`, `k ≤ 2s`, lie in `[0, 1/c]`. -/
lemma grid_mem_Icc {c : ℝ} (hc : 0 < c) {s k : ℕ} (hk : k ≤ 2 * s) :
    (k : ℝ) / (2 * c * s) ∈ Icc 0 (1 / c) := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp only [Nat.cast_zero, mul_zero, div_zero]
    positivity
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hk' : (k : ℝ) ≤ 2 * s := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) hc]
  nlinarith

/-- For `x ≤ 1`, `μ < 1` and `λ ∈ [0, 1/(1-μ)]`, the factor `1 - λ(x - μ)` is nonnegative. -/
lemma one_sub_mul_sub_nonneg {x μ lam : ℝ} (hx : x ≤ 1) (hμ : μ < 1)
    (hlam : lam ∈ Icc 0 (1 / (1 - μ))) : 0 ≤ 1 - lam * (x - μ) := by
  have hc : 0 < 1 - μ := by linarith
  have ht1 : lam * (1 - μ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hlam.2 hc.le
    rwa [one_div, inv_mul_cancel₀ hc.ne'] at this
  have : lam * (x - μ) ≤ lam * (1 - μ) := mul_le_mul_of_nonneg_left (by linarith) hlam.1
  linarith

/-- `EReal.exp (r K) = exp (r K)` for a finite `K ∈ [0, ∞]` and a real `r`. -/
lemma ereal_exp_mul_coe_ennreal {K : ℝ≥0∞} (hK : K ≠ ⊤) (r : ℝ) :
    EReal.exp ((r : EReal) * (K : EReal)) = ENNReal.ofReal (Real.exp (r * K.toReal)) := by
  rw [← EReal.coe_ennreal_toReal hK, ← EReal.coe_mul, EReal.exp_coe]

/-- **The pointwise bound** [INC-P004, proof of Lemma `lem:moments`(a), Step 1]: for `μ < 1`,
`s ≥ 1`, points `x_0, …, x_{s-1} ≤ 1` with empirical law `P̂` and `γ ≥ 0`,
`exp(γ s 𝒦_inf(P̂, μ)) ≤ e^γ ∑_{k ≤ 2s} ∏_{l<s} (1 - λ_k (x_l - μ))^γ` with `λ_k = k/(2(1-μ)s)`:
by `kinf_empirical_dual`, `exp(s 𝒦_inf(P̂, μ))` is the maximum over `[0, 1/(1-μ)]` of the
product, which `grid_max_le` bounds by `e` times its value at a grid point. -/
lemma exp_mul_dInf_empirical_le (hμ : μ < 1) {s : ℕ} (hs : 1 ≤ s) {x : ℕ → ℝ}
    (hx : ∀ l < s, x l ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    EReal.exp (((γ * s : ℝ) : EReal) * ((dInf semiBoundedLaws
        ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l)) μ : ℝ≥0∞) : EReal)) ≤
      ENNReal.ofReal (Real.exp γ) * ∑ k ∈ range (2 * s + 1),
        ∏ l ∈ range s, ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (x l - μ)) ^ γ := by
  obtain ⟨hne, hgr⟩ := kinf_empirical_dual hμ hs hx
  set D := dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (x l)) μ
  have hc : 0 < 1 - μ := by linarith
  obtain ⟨lstar, hlstar, hFl⟩ := hgr.1
  obtain ⟨k, hk, hgrid⟩ := grid_max_le hc hs (z := fun l : Fin s ↦ x l - μ)
    (fun l ↦ by linarith [hx l l.isLt]) lstar hlstar
  have h1 : ∏ l : Fin s, (1 - lstar * (x l - μ)) = ∏ l ∈ range s, (1 - lstar * (x l - μ)) :=
    Fin.prod_univ_eq_prod_range (fun l ↦ 1 - lstar * (x l - μ)) s
  have h2 : ∏ l : Fin s, (1 - k / (2 * (1 - μ) * s) * (x l - μ)) =
      ∏ l ∈ range s, (1 - k / (2 * (1 - μ) * s) * (x l - μ)) :=
    Fin.prod_univ_eq_prod_range (fun l ↦ 1 - k / (2 * (1 - μ) * s) * (x l - μ)) s
  have hfac : ∀ l ∈ range s, 0 ≤ 1 - k / (2 * (1 - μ) * s) * (x l - μ) := fun l hl ↦
    one_sub_mul_sub_nonneg (hx l (mem_range.1 hl)) hμ (grid_mem_Icc hc hk)
  have hP0 : 0 ≤ ∏ l ∈ range s, (1 - k / (2 * (1 - μ) * s) * (x l - μ)) := prod_nonneg hfac
  have hM : Real.exp (s * D.toReal) ≤
      Real.exp 1 * ∏ l ∈ range s, (1 - k / (2 * (1 - μ) * s) * (x l - μ)) := by
    rw [← hFl, ← h2]
    exact (le_of_eq h1.symm).trans hgrid
  rw [ereal_exp_mul_coe_ennreal hne, show γ * s * D.toReal = s * D.toReal * γ by ring,
    Real.exp_mul]
  calc ENNReal.ofReal (Real.exp (s * D.toReal) ^ γ)
      ≤ ENNReal.ofReal ((Real.exp 1 *
          ∏ l ∈ range s, (1 - k / (2 * (1 - μ) * s) * (x l - μ))) ^ γ) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Real.exp_pos _).le hM hγ)
    _ = ENNReal.ofReal (Real.exp γ) *
          ∏ l ∈ range s, ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (x l - μ)) ^ γ := by
        rw [Real.mul_rpow (Real.exp_pos 1).le hP0, Real.exp_one_rpow,
          ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_rpow_of_nonneg hP0 hγ,
          ENNReal.ofReal_prod_of_nonneg hfac, ENNReal.prod_rpow_of_nonneg hγ]
    _ ≤ _ := by
        gcongr
        exact single_le_sum (f := fun k : ℕ ↦ ∏ l ∈ range s,
          ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (x l - μ)) ^ γ)
          (fun _ _ ↦ zero_le) (mem_range.2 (by omega))

/-- The bound of `exp_mul_dInf_empirical_le` is a measurable function of the sequence. -/
lemma measurable_gridSum (s : ℕ) (μ γ : ℝ) :
    Measurable fun y : ℕ → ℝ ↦ ∑ k ∈ range (2 * s + 1),
      ∏ l ∈ range s, ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (y l - μ)) ^ γ :=
  Finset.measurable_sum _ fun k _ ↦ Finset.measurable_prod _ fun l _ ↦ by fun_prop

/-- **The expectation of the bound** [INC-P004, proof of Lemma `lem:moments`(a), Step 1]: under
the law `P^ℕ` of an i.i.d. sequence, for `P ∈ 𝒮`, `μ < 1` and `γ ≥ 1`,
`E ∑_{k ≤ 2s} ∏_{l<s} (1 - λ_k (X_l - μ))^γ ≤ (2s + 1) max {1, φ(γ)}^s`: each product has
expectation `f(λ_k)^s` by independence (`lintegral_prod_infinitePi`), and
`f(λ_k) ≤ max {1, φ(γ)}` (`lintegral_ofReal_one_sub_mul_rpow_le`). -/
lemma lintegral_gridSum_le (hP : P ∈ semiBoundedLaws) (hμ : μ < 1) (s : ℕ) {γ : ℝ}
    (hγ : 1 ≤ γ) :
    ∫⁻ y, ∑ k ∈ range (2 * s + 1), ∏ l ∈ range s,
        ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (y l - μ)) ^ γ
          ∂(Measure.infinitePi fun _ : ℕ ↦ P) ≤
      ((2 * s + 1 : ℕ) : ℝ≥0∞) * max 1 (∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P) ^ s := by
  have := hP.1
  have hc : 0 < 1 - μ := by linarith
  rw [lintegral_finsetSum _ fun k _ ↦ Finset.measurable_prod _ fun l _ ↦ by fun_prop]
  calc ∑ k ∈ range (2 * s + 1), ∫⁻ y, ∏ l ∈ range s,
        ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (y l - μ)) ^ γ
          ∂(Measure.infinitePi fun _ : ℕ ↦ P)
      ≤ ∑ _k ∈ range (2 * s + 1),
          max 1 (∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P) ^ s := by
        refine sum_le_sum fun k hk ↦ ?_
        rw [lintegral_prod_infinitePi
          (h := fun y ↦ ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (y - μ)) ^ γ) (by fun_prop),
          card_range]
        exact pow_le_pow_left' (lintegral_ofReal_one_sub_mul_rpow_le hP hμ hγ
          (grid_mem_Icc hc (by have := mem_range.1 hk; omega))) s
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- `(2s + 1 : ℕ)` in `[0, ∞]` is `ENNReal.ofReal (2s + 1)`. -/
lemma natCast_two_mul_add_one (s : ℕ) :
    ((2 * s + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * s + 1) := by
  rw [← ENNReal.ofReal_natCast]
  push_cast
  rfl

/-- An i.i.d. sequence of law `P ∈ 𝒮`: almost surely, every sample is at most `1`. -/
lemma ae_forall_le_one {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    (hP : P ∈ semiBoundedLaws) {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ) :
    ∀ᵐ ω ∂ℙ, ∀ l, X l ω ≤ 1 := by
  rw [ae_all_iff]
  intro l
  have h0 : ℙ {ω | 1 < X l ω} = 0 := by
    rw [(hX l).measure_eq (p := fun x ↦ 1 < x) measurableSet_Ioi]
    exact measure_eq_zero_iff_ae_notMem.2 (hP.2.1.mono fun x hx h ↦ not_lt.2 hx h)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
  exact not_lt.1 hω

/-- **The expectation bound** [INC-P004, Lemma `lem:moments`(a), first claim] on a general
probability space: the pointwise bound `exp_mul_dInf_empirical_le` holds almost surely (every
sample is at most `1`), and its expectation is that of `lintegral_gridSum_le` under the law `P^ℕ`
of the sequence. -/
lemma lintegral_exp_dInf_le {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    (hP : P ∈ semiBoundedLaws) (hμ : μ < 1) {X : ℕ → Ω → ℝ}
    (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ) (hind : ProbabilityTheory.iIndepFun X ℙ)
    {s : ℕ} (hs : 1 ≤ s) {γ : ℝ} (hγ : 1 ≤ γ) :
    ∫⁻ ω, EReal.exp (((γ * s : ℝ) : EReal) *
        ((dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (X l ω)) μ :
          ℝ≥0∞) : EReal)) ∂ℙ ≤
      ENNReal.ofReal (Real.exp γ * (2 * s + 1)) *
        max 1 (∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P) ^ s := by
  have := hP.1
  have hY : ProbabilityTheory.HasLaw (fun ω i ↦ X i ω) (Measure.infinitePi fun _ : ℕ ↦ P) ℙ :=
    hind.hasLaw_infinitePi hX (aemeasurable_pi_iff.2 fun i ↦ (hX i).aemeasurable)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp γ) * ∑ k ∈ range (2 * s + 1), ∏ l ∈ range s,
          ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (X l ω - μ)) ^ γ ∂ℙ :=
        lintegral_mono_ae ((ae_forall_le_one hP hX).mono fun ω hω ↦
          exp_mul_dInf_empirical_le hμ hs (fun l _ ↦ hω l) (by linarith))
    _ = ∫⁻ y, ENNReal.ofReal (Real.exp γ) * ∑ k ∈ range (2 * s + 1), ∏ l ∈ range s,
          ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (y l - μ)) ^ γ
            ∂(Measure.infinitePi fun _ : ℕ ↦ P) :=
        hY.lintegral_comp ((measurable_gridSum s μ γ).const_mul _).aemeasurable
    _ ≤ ENNReal.ofReal (Real.exp γ) * (((2 * s + 1 : ℕ) : ℝ≥0∞) *
          max 1 (∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P) ^ s) := by
        rw [lintegral_const_mul _ (measurable_gridSum s μ γ)]
        gcongr
        exact lintegral_gridSum_le hP hμ s hγ
    _ = _ := by
        rw [← mul_assoc, natCast_two_mul_add_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- `φ(1) = E_P (1 - X)/(1 - μ) ≤ 1` for `P ∈ 𝒮` and `μ ≤ m(P)`, `μ < 1`: it is
`(1 - m(P))/(1 - μ)`. -/
lemma lintegral_ofReal_div_le_one (hP : P ∈ semiBoundedLaws) (hμ : μ ≤ ∫ x, id x ∂P)
    (hμ1 : μ < 1) : ∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ∂P ≤ 1 := by
  have := hP.1
  have hc : 0 < 1 - μ := by linarith
  have hint : Integrable (fun x ↦ (1 - x) / (1 - μ)) P :=
    ((integrable_const 1).sub hP.2.2).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (hP.2.1.mono fun x hx ↦ div_nonneg (by linarith) hc.le), ENNReal.ofReal_le_one,
    integral_div, integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ x) (integrable_const 1)
      hP.2.2, integral_const, probReal_univ, smul_eq_mul, mul_one, div_le_one hc]
  simp only [id] at hμ
  linarith

/-- [INC-P004, Lemma `lem:moments`(a)] Let `P ∈ 𝒮` and `μ < m(P)`; let `P̂_s` be the empirical law
of `X_1, …, X_s`, i.i.d. of law `P`, and `φ(γ) = E_P[((1 - X)/(1 - μ))^γ] ∈ [0, ∞]` for `γ ≥ 1`.
For every `s ≥ 1` and `γ ≥ 1`, `E exp(γ s 𝒦_inf(P̂_s, μ)) ≤ e^γ (2s + 1) max {1, φ(γ)}^s`
(`lintegral_exp_dInf_le`). In particular `E exp(s 𝒦_inf(P̂_s, μ)) ≤ e (2s + 1)`, since
`φ(1) = (1 - m(P))/(1 - μ) ≤ 1` (`lintegral_ofReal_div_le_one`). The hypothesis
`[IsProbabilityMeasure ℙ]` is not used, since the law of the sequence is a probability measure
(`nolint unusedArguments`: the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem moments_exp_kinf {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {P : MeasureTheory.Measure ℝ} (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws)
    {μ : ℝ} (hμ : μ < ∫ x, id x ∂P)
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ)
    (hind : ProbabilityTheory.iIndepFun X ℙ) :
    ∀ s : ℕ, 1 ≤ s →
      (∀ γ : ℝ, 1 ≤ γ →
        ∫⁻ ω, EReal.exp (((γ * s : ℝ) : EReal) *
            ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
              ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (X l ω)) μ :
                ENNReal) : EReal)) ∂ℙ ≤
          ENNReal.ofReal (Real.exp γ * (2 * s + 1)) *
            max 1 (∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P) ^ s) ∧
      ∫⁻ ω, EReal.exp (((s : ℝ) : EReal) *
          ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
            ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (X l ω)) μ :
              ENNReal) : EReal)) ∂ℙ ≤
        ENNReal.ofReal (Real.exp 1 * (2 * s + 1)) := by
  have hμ1 : μ < 1 := hμ.trans_le (integral_id_le_one hP)
  intro s hs
  refine ⟨fun γ hγ ↦ lintegral_exp_dInf_le hP hμ1 hX hind hs hγ, ?_⟩
  have h := lintegral_exp_dInf_le hP hμ1 hX hind hs le_rfl
  simp only [one_mul, ENNReal.rpow_one] at h
  rwa [max_eq_left (lintegral_ofReal_div_le_one hP hμ.le hμ1), one_pow, mul_one] at h

/-- **The exponent of (b)** [INC-P004, proof of Lemma `lem:moments`(b), Step 2]: for `P ∈ 𝒮`,
`μ < m(P)` and `E_P |X|^{γ₀} < ∞` with `γ₀ > 1`, some `γ ∈ (1, γ₀]` has `φ(γ) ≤ 1`. With
`u = (1 - X)/(1 - μ) ≥ 0`, `a = E u = φ(1) < 1` and `b = E u^{γ₀} < ∞` (`u` is in `L^{γ₀}`), the
weighted AM-GM inequality gives `u^{1 + t(γ₀ - 1)} ≤ (1 - t) u + t u^{γ₀}` for `t ∈ [0, 1]`, so
`φ(1 + t(γ₀ - 1)) ≤ (1 - t) a + t b ≤ 1` for `t = min {1, (1 - a)/(b + 1)} > 0`. The paper argues
by the continuity of `φ` (dominated convergence); this explicit choice avoids it. -/
lemma exists_lintegral_rpow_le_one (hP : P ∈ semiBoundedLaws) (hμ : μ < ∫ x, id x ∂P)
    {γ₀ : ℝ} (hγ₀ : 1 < γ₀) (hmom : Integrable (fun x ↦ |x| ^ γ₀) P) :
    ∃ γ : ℝ, 1 < γ ∧ γ ≤ γ₀ ∧ ∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P ≤ 1 := by
  have := hP.1
  have hm1 := integral_id_le_one hP
  have hc : 0 < 1 - μ := by linarith
  have hγ₀0 : 0 < γ₀ := by linarith
  have hu0 : ∀ᵐ x ∂P, 0 ≤ (1 - x) / (1 - μ) :=
    hP.2.1.mono fun x hx ↦ div_nonneg (by linarith) hc.le
  have hint1 : Integrable (fun x ↦ (1 - x) / (1 - μ)) P :=
    ((integrable_const 1).sub hP.2.2).div_const _
  have hintγ : Integrable (fun x ↦ ((1 - x) / (1 - μ)) ^ γ₀) P := by
    have hid : MemLp id (ENNReal.ofReal γ₀) P := by
      refine (integrable_norm_rpow_iff measurable_id.aestronglyMeasurable
        (ENNReal.ofReal_pos.2 hγ₀0).ne' ENNReal.ofReal_ne_top).1 ?_
      simpa only [id, Real.norm_eq_abs, ENNReal.toReal_ofReal hγ₀0.le] using hmom
    have hmu : MemLp (fun x ↦ (1 - x) / (1 - μ)) (ENNReal.ofReal γ₀) P := by
      simpa only [div_eq_mul_inv, Pi.sub_apply, id] using
        ((memLp_const 1).sub hid).mul_const (1 - μ)⁻¹
    refine (hmu.integrable_norm_rpow (ENNReal.ofReal_pos.2 hγ₀0).ne'
      ENNReal.ofReal_ne_top).congr ?_
    filter_upwards [hu0] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx, ENNReal.toReal_ofReal hγ₀0.le]
  set a := ∫ x, (1 - x) / (1 - μ) ∂P with ha
  set b := ∫ x, ((1 - x) / (1 - μ)) ^ γ₀ ∂P with hb
  have ha0 : 0 ≤ a := integral_nonneg_of_ae hu0
  have hb0 : 0 ≤ b := integral_nonneg_of_ae (hu0.mono fun x hx ↦ Real.rpow_nonneg hx _)
  have ha1 : a < 1 := by
    rw [ha, integral_div, integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ x)
      (integrable_const 1) hP.2.2, integral_const, probReal_univ, smul_eq_mul, mul_one,
      div_lt_one hc]
    simp only [id] at hμ
    linarith
  set t := min 1 ((1 - a) / (b + 1)) with ht
  have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htb : t * b ≤ 1 - a := by
    have h1 : t ≤ (1 - a) / (b + 1) := min_le_right _ _
    calc t * b ≤ (1 - a) / (b + 1) * b := mul_le_mul_of_nonneg_right h1 hb0
      _ ≤ 1 - a := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
  refine ⟨1 + t * (γ₀ - 1), by nlinarith, by nlinarith, ?_⟩
  have hpt : ∀ v : ℝ, 0 ≤ v → v ^ (1 + t * (γ₀ - 1)) ≤ (1 - t) * v + t * v ^ γ₀ := by
    intro v hv
    have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - t) (w₂ := t) (p₁ := v)
      (p₂ := v ^ γ₀) (by linarith) ht0.le hv (Real.rpow_nonneg hv _) (by ring)
    rwa [← Real.rpow_mul hv, ← Real.rpow_add' hv (by nlinarith),
      show 1 - t + γ₀ * t = 1 + t * (γ₀ - 1) by ring] at h
  have hintF : Integrable (fun x ↦ (1 - t) * ((1 - x) / (1 - μ)) +
      t * ((1 - x) / (1 - μ)) ^ γ₀) P := (hint1.const_mul _).add (hintγ.const_mul _)
  calc ∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ (1 + t * (γ₀ - 1)) ∂P
      ≤ ∫⁻ x, ENNReal.ofReal ((1 - t) * ((1 - x) / (1 - μ)) +
          t * ((1 - x) / (1 - μ)) ^ γ₀) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hu0] with x hx
        rw [ENNReal.ofReal_rpow_of_nonneg hx (by nlinarith)]
        exact ENNReal.ofReal_le_ofReal (hpt _ hx)
    _ = ENNReal.ofReal ((1 - t) * a + t * b) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hintF ?_,
          integral_add (hint1.const_mul _) (hintγ.const_mul _), integral_const_mul,
          integral_const_mul]
        filter_upwards [hu0] with x hx
        exact add_nonneg (mul_nonneg (by linarith) hx) (mul_nonneg ht0.le (Real.rpow_nonneg hx _))
    _ ≤ 1 := by
        rw [ENNReal.ofReal_le_one]
        nlinarith

/-- **The Hölder bound** [INC-P004, proof of Lemma `lem:moments`(b), Step 3]: for `P ∈ 𝒮`,
`μ < 1`, an i.i.d. sequence of law `P`, `γ > 1` with `φ(γ) ≤ 1`, `s ≥ 1` and a measurable event
`E`, `E[s exp(s 𝒦_inf(P̂_s, μ)) 1_E] ≤ e s (2s + 1)^{1/γ} ℙ(E)^{1 - 1/γ}`. Almost surely
`exp(s 𝒦_inf(P̂_s, μ)) ≤ H = G^{1/γ}`, with `G` the measurable bound of
`exp_mul_dInf_empirical_le`, whose expectation is at most `e^γ (2s + 1)`
(`lintegral_gridSum_le`); Hölder's inequality with the exponents `γ` and `γ/(γ - 1)` bounds
`E[H 1_E]` by `(E G)^{1/γ} ℙ(E)^{1 - 1/γ}`. -/
lemma setLIntegral_exp_dInf_le {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    (hP : P ∈ semiBoundedLaws) (hμ : μ < 1) {X : ℕ → Ω → ℝ}
    (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ) (hind : ProbabilityTheory.iIndepFun X ℙ)
    {γ : ℝ} (hγ : 1 < γ) (hφ : ∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P ≤ 1)
    {s : ℕ} (hs : 1 ≤ s) {E : Set Ω} (hE : MeasurableSet E) :
    ∫⁻ ω in E, (s : ℝ≥0∞) * EReal.exp (((s : ℝ) : EReal) *
        ((dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (X l ω)) μ :
          ℝ≥0∞) : EReal)) ∂ℙ ≤
      ENNReal.ofReal (Real.exp 1 * s * (2 * s + 1) ^ (1 / γ)) * ℙ E ^ (1 - 1 / γ) := by
  have := hP.1
  have hγ0 : 0 < γ := by linarith
  have hY : ProbabilityTheory.HasLaw (fun ω i ↦ X i ω) (Measure.infinitePi fun _ : ℕ ↦ P) ℙ :=
    hind.hasLaw_infinitePi hX (aemeasurable_pi_iff.2 fun i ↦ (hX i).aemeasurable)
  set K : Ω → ℝ≥0∞ := fun ω ↦
    dInf semiBoundedLaws ((s : ℝ≥0∞)⁻¹ • ∑ l ∈ range s, Measure.dirac (X l ω)) μ with hK
  set G : (ℕ → ℝ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp γ) * ∑ k ∈ range (2 * s + 1),
    ∏ l ∈ range s, ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (y l - μ)) ^ γ with hG
  have hGm : Measurable G := (measurable_gridSum s μ γ).const_mul _
  set H : Ω → ℝ≥0∞ := fun ω ↦ G (fun i ↦ X i ω) ^ γ⁻¹ with hH
  have hHm : AEMeasurable H ℙ := (hGm.pow_const _).comp_aemeasurable hY.aemeasurable
  -- almost surely, `exp(s 𝒦_inf) ≤ H`
  have hpt : ∀ᵐ ω ∂ℙ, EReal.exp (((s : ℝ) : EReal) * (K ω : EReal)) ≤ H ω := by
    filter_upwards [ae_forall_le_one hP hX] with ω hω
    have hx : ∀ l < s, X l ω ≤ 1 := fun l _ ↦ hω l
    have hne : K ω ≠ ⊤ := (kinf_empirical_dual hμ hs hx).1
    have h := exp_mul_dInf_empirical_le hμ hs hx hγ0.le
    rw [ereal_exp_mul_coe_ennreal hne] at h ⊢
    rw [show γ * s * (K ω).toReal = s * (K ω).toReal * γ by ring, Real.exp_mul,
      ← ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hγ0.le] at h
    calc ENNReal.ofReal (Real.exp (s * (K ω).toReal))
        = (ENNReal.ofReal (Real.exp (s * (K ω).toReal)) ^ γ) ^ γ⁻¹ :=
          (ENNReal.rpow_rpow_inv hγ0.ne' _).symm
      _ ≤ H ω := ENNReal.rpow_le_rpow h (by positivity)
  -- Hölder's inequality with the exponents `γ` and `q = (1 - 1/γ)⁻¹`
  have hθ0 : 0 < 1 - γ⁻¹ := by
    have : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
    linarith
  have hθ1 : 1 - γ⁻¹ < 1 := by
    have : 0 < γ⁻¹ := inv_pos.2 hγ0
    linarith
  have hpq := Real.HolderConjugate.one_sub_inv_inv hθ0 hθ1
  rw [sub_sub_cancel, inv_inv] at hpq
  have hq0 : 0 < (1 - γ⁻¹)⁻¹ := inv_pos.2 hθ0
  have hGint : ∫⁻ ω, H ω ^ γ ∂ℙ ≤ ENNReal.ofReal (Real.exp γ * (2 * s + 1)) := by
    calc ∫⁻ ω, H ω ^ γ ∂ℙ = ∫⁻ ω, G (fun i ↦ X i ω) ∂ℙ := by
          simp only [hH, ENNReal.rpow_inv_rpow hγ0.ne']
      _ = ∫⁻ y, G y ∂(Measure.infinitePi fun _ : ℕ ↦ P) := hY.lintegral_comp hGm.aemeasurable
      _ ≤ ENNReal.ofReal (Real.exp γ) * (((2 * s + 1 : ℕ) : ℝ≥0∞) *
            max 1 (∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P) ^ s) := by
          rw [hG, lintegral_const_mul _ (measurable_gridSum s μ γ)]
          gcongr
          exact lintegral_gridSum_le hP hμ s hγ.le
      _ = ENNReal.ofReal (Real.exp γ * (2 * s + 1)) := by
          rw [max_eq_left hφ, one_pow, mul_one, natCast_two_mul_add_one,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hEint : ∫⁻ ω, E.indicator 1 ω ^ (1 - γ⁻¹)⁻¹ ∂ℙ = ℙ E := by
    have heq : (fun ω ↦ E.indicator (1 : Ω → ℝ≥0∞) ω ^ (1 - γ⁻¹)⁻¹) = E.indicator 1 := by
      ext ω
      by_cases hω : ω ∈ E <;> simp [hω, ENNReal.zero_rpow_of_pos hq0]
    rw [heq, lintegral_indicator_one hE]
  have hexp : 1 / (1 - γ⁻¹)⁻¹ = 1 - 1 / γ := by rw [one_div, inv_inv, one_div]
  calc ∫⁻ ω in E, (s : ℝ≥0∞) * EReal.exp (((s : ℝ) : EReal) * (K ω : EReal)) ∂ℙ
      ≤ ∫⁻ ω, (s : ℝ≥0∞) * (H * E.indicator (1 : Ω → ℝ≥0∞)) ω ∂ℙ := by
        rw [← lintegral_indicator hE]
        refine lintegral_mono_ae ?_
        filter_upwards [hpt] with ω hω
        by_cases hωE : ω ∈ E
        · simp only [indicator_of_mem hωE, Pi.mul_apply, Pi.one_apply, mul_one]
          gcongr
        · simp [indicator_of_notMem hωE]
    _ = s * ∫⁻ ω, (H * E.indicator (1 : Ω → ℝ≥0∞)) ω ∂ℙ :=
        lintegral_const_mul' _ _ (ENNReal.natCast_ne_top s)
    _ ≤ s * ((∫⁻ ω, H ω ^ γ ∂ℙ) ^ (1 / γ) *
          (∫⁻ ω, E.indicator 1 ω ^ (1 - γ⁻¹)⁻¹ ∂ℙ) ^ (1 / (1 - γ⁻¹)⁻¹)) := by
        gcongr
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq ℙ hpq hHm
          (measurable_one.indicator hE).aemeasurable
    _ ≤ s * (ENNReal.ofReal (Real.exp γ * (2 * s + 1)) ^ (1 / γ) * ℙ E ^ (1 - 1 / γ)) := by
        rw [hEint, hexp]
        gcongr
    _ = ENNReal.ofReal (Real.exp 1 * s * (2 * s + 1) ^ (1 / γ)) * ℙ E ^ (1 - 1 / γ) := by
        rw [← mul_assoc]
        congr 1
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
          mul_one_div_cancel hγ0.ne', ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- [INC-P004, Lemma `lem:moments`(b)] Let `P ∈ 𝒮` and `μ < m(P)`; let `P̂_s` be the empirical law
of `X_1, …, X_s`, i.i.d. of law `P`, and `φ(γ) = E_P[((1 - X)/(1 - μ))^γ] ∈ [0, ∞]`. If
`E_P |X|^{γ₀} < ∞` for some `γ₀ > 1`, there is `γ ∈ (1, γ₀]` with `φ(γ) ≤ 1`
(`exists_lintegral_rpow_le_one`). For such `γ`, every `s ≥ 1` and every event `E`,
`E[s exp(s 𝒦_inf(P̂_s, μ)) 1_E] ≤ e s (2s + 1)^{1/γ} ℙ(E)^{1 - 1/γ}`
(`setLIntegral_exp_dInf_le`; the bound `γ ≤ γ₀` is not used there). The hypothesis
`[IsProbabilityMeasure ℙ]` is not used (`nolint unusedArguments`: the signature is fixed by the
frozen statement). -/
@[nolint unusedArguments]
theorem moments_holder {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ]
    {P : MeasureTheory.Measure ℝ} (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws)
    {μ : ℝ} (hμ : μ < ∫ x, id x ∂P)
    {X : ℕ → Ω → ℝ} (hX : ∀ n, ProbabilityTheory.HasLaw (X n) P ℙ)
    (hind : ProbabilityTheory.iIndepFun X ℙ)
    {γ₀ : ℝ} (hγ₀ : 1 < γ₀) (hmom : MeasureTheory.Integrable (fun x ↦ |x| ^ γ₀) P) :
    (∃ γ : ℝ, 1 < γ ∧ γ ≤ γ₀ ∧ ∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P ≤ 1) ∧
    ∀ γ : ℝ, 1 < γ → γ ≤ γ₀ → ∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P ≤ 1 →
      ∀ s : ℕ, 1 ≤ s → ∀ E : Set Ω, MeasurableSet E →
        ∫⁻ ω in E, (s : ENNReal) * EReal.exp (((s : ℝ) : EReal) *
            ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws
              ((s : ENNReal)⁻¹ • ∑ l ∈ Finset.range s, MeasureTheory.Measure.dirac (X l ω)) μ :
                ENNReal) : EReal)) ∂ℙ ≤
          ENNReal.ofReal (Real.exp 1 * s * (2 * s + 1) ^ (1 / γ)) * ℙ E ^ (1 - 1 / γ) := by
  have hμ1 : μ < 1 := hμ.trans_le (integral_id_le_one hP)
  exact ⟨exists_lintegral_rpow_le_one hP hμ hγ₀ hmom, fun γ hγ _ hφ s hs E hE ↦
    setLIntegral_exp_dInf_le hP hμ1 hX hind hγ hφ hs hE⟩

end Incognita.P004
