/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.Tools
public import Incognita.P004.KInfEmpirical
public import Incognita.StochasticBandits.IMED
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Probability.Independence.InfinitePi

/-! # P004, Proposition `prop:key`: tools for the key deviation bound

Tools of the proof of [INC-P004, Proposition `prop:key`] that do not see the deviation functional:

* `rpow_le_add_mul_sq`: `u^γ ≤ u + (γ - 1) u²` for `u ≥ 0` and `γ ∈ [1, 2]` (Bernoulli's
  inequality for the exponent `γ - 1`).
* `lintegral_rpow_one_sub_mul_le_one`: for `P ∈ 𝒮`, `μ < m(P)`, `λ ∈ [0, 1/(1-μ)]` and
  `γ ∈ [1, 2]` with `(γ - 1) E_P(1-X)² ≤ (1-μ)(m(P) - μ)`, `E_P (1 - λ(X - μ))^γ ≤ 1`: the
  convexity step of the proof of [INC-P004, Lemma `lem:moments`(a)], and an explicit exponent for
  [INC-P004, Lemma `lem:moments`(b)] (with `φ(γ) ≤ φ(1) + (γ - 1) φ(2)` instead of continuity).
* `lintegral_prod_infinitePi`: `E ∏_{l ∈ B} h(X_l) = (E h(X_0))^{|B|}` for an i.i.d. sequence.
* `tsum_ofReal_ite_le`: `∑_{l ≥ 0} y 1{β(l+1) < y} ≤ y²/β`, the count of Step 3 of the proof of
  [INC-P004, Proposition `prop:key`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal

namespace Incognita.P004

open Incognita.StochasticBandits

/-- `u^γ ≤ u + (γ - 1) u²` for `u ≥ 0` and `γ ∈ [1, 2]`: Bernoulli's inequality
`u^{γ-1} ≤ 1 + (γ - 1)(u - 1)` for the exponent `γ - 1 ∈ [0, 1]`. -/
lemma rpow_le_add_mul_sq {u γ : ℝ} (hu : 0 ≤ u) (h1 : 1 ≤ γ) (h2 : γ ≤ 2) :
    u ^ γ ≤ u + (γ - 1) * u ^ 2 := by
  have hb := rpow_one_add_le_one_add_mul_self (s := u - 1) (by linarith) (p := γ - 1)
    (by linarith) (by linarith)
  rw [add_sub_cancel] at hb
  have hsplit : u ^ γ = u * u ^ (γ - 1) := by
    rcases hu.eq_or_lt with rfl | hu0
    · rw [Real.zero_rpow (by linarith), zero_mul]
    · rw [← Real.rpow_one_add' hu0.le (by linarith)]
      congr 1
      ring
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hb hu, sq_nonneg (u - 1)]

variable {P : Measure ℝ} {μ : ℝ}

/-- **The convexity step** [INC-P004, proof of Lemma `lem:moments`(a), Step 1, and (b), Step 2]:
for `P ∈ 𝒮`, `μ < m(P)`, `λ ∈ [0, 1/(1-μ)]` and an exponent `γ ∈ [1, 2]` with
`(γ - 1) E_P(1-X)² ≤ (1-μ)(m(P) - μ)`, `E_P (1 - λ(X - μ))^γ ≤ 1`. With `t = λ(1-μ)` and
`u = (1-X)/(1-μ)`, `1 - λ(X - μ) = (1 - t) + t u`, so the integrand is at most
`1 - t + t (u + (γ - 1) u²)` (convexity and `rpow_le_add_mul_sq`), of expectation
`1 - t (m(P) - μ)/(1-μ) + t (γ - 1) E(1-X)²/(1-μ)² ≤ 1`. -/
lemma lintegral_rpow_one_sub_mul_le_one (hP : P ∈ semiBoundedLaws) (hμ : μ < ∫ x, id x ∂P)
    (h2 : Integrable (fun x ↦ (1 - x) ^ 2) P) {γ : ℝ} (hγ1 : 1 ≤ γ) (hγ2 : γ ≤ 2)
    (hγ : (γ - 1) * ∫ x, (1 - x) ^ 2 ∂P ≤ (1 - μ) * (∫ x, id x ∂P - μ))
    {lam : ℝ} (hlam : lam ∈ Icc 0 (1 / (1 - μ))) :
    ∫⁻ x, ENNReal.ofReal ((1 - lam * (x - μ)) ^ γ) ∂P ≤ 1 := by
  have := hP.1
  have hm1 : ∫ x, id x ∂P ≤ 1 := integral_id_le_one hP
  have hc : 0 < 1 - μ := by linarith
  set c := 1 - μ with hcdef
  set t := lam * c with ht
  have ht0 : 0 ≤ t := mul_nonneg hlam.1 hc.le
  have ht1 : t ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hlam.2 hc.le
    rwa [one_div, inv_mul_cancel₀ hc.ne'] at this
  set F : ℝ → ℝ := fun x ↦ 1 - t + t * ((1 - x) / c + (γ - 1) * ((1 - x) / c) ^ 2) with hF
  have hpt : ∀ x, x ≤ 1 → (1 - lam * (x - μ)) ^ γ ≤ F x := by
    intro x hx
    have hu : 0 ≤ (1 - x) / c := div_nonneg (by linarith) hc.le
    have hconv := (convexOn_rpow hγ1).2 (mem_Ici.2 zero_le_one) (mem_Ici.2 hu)
      (show 0 ≤ 1 - t by linarith) ht0 (by ring)
    have heq : (1 - t) • (1 : ℝ) + t • ((1 - x) / c) = 1 - lam * (x - μ) := by
      simp only [smul_eq_mul, ht]
      field_simp
      ring
    rw [heq] at hconv
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at hconv
    refine hconv.trans ?_
    have := rpow_le_add_mul_sq hu hγ1 hγ2
    simp only [hF]
    nlinarith
  have hint1 : Integrable (fun x ↦ 1 - x) P := (integrable_const 1).sub hP.2.2
  have hFint : Integrable F P := by
    have : Integrable (fun x ↦ (1 - t) + (t / c) * (1 - x) + (t * (γ - 1) / c ^ 2) * (1 - x) ^ 2)
        P := ((integrable_const _).add (hint1.const_mul _)).add (h2.const_mul _)
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    simp only [hF]
    field_simp
    ring
  have hFval : ∫ x, F x ∂P =
      1 - t + t / c * (1 - ∫ x, id x ∂P) + t * (γ - 1) / c ^ 2 * ∫ x, (1 - x) ^ 2 ∂P := by
    have hcongr :
        F = fun x ↦ (1 - t) + (t / c) * (1 - x) + (t * (γ - 1) / c ^ 2) * (1 - x) ^ 2 := by
      ext x
      simp only [hF]
      field_simp
      ring
    have e1 := integral_add (μ := P) ((integrable_const (1 - t)).add (hint1.const_mul (t / c)))
      (h2.const_mul (t * (γ - 1) / c ^ 2))
    have e2 := integral_add (μ := P) (integrable_const (1 - t)) (hint1.const_mul (t / c))
    have e3 := integral_sub (μ := P) (integrable_const (1 : ℝ)) hP.2.2
    simp only [Pi.add_apply, id] at e1 e2 e3
    rw [hcongr, e1, e2, integral_const_mul, integral_const_mul, e3]
    simp [id]
  calc ∫⁻ x, ENNReal.ofReal ((1 - lam * (x - μ)) ^ γ) ∂P
      ≤ ∫⁻ x, ENNReal.ofReal (F x) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hP.2.1] with x hx
        exact ENNReal.ofReal_le_ofReal (hpt x hx)
    _ = ENNReal.ofReal (∫ x, F x ∂P) := by
        refine (ofReal_integral_eq_lintegral_ofReal hFint ?_).symm
        filter_upwards [hP.2.1] with x hx
        have hxc : lam * (x - μ) ≤ lam * c := mul_le_mul_of_nonneg_left (by linarith) hlam.1
        have hbase : 0 ≤ 1 - lam * (x - μ) := by linarith
        exact (Real.rpow_nonneg hbase _).trans (hpt x hx)
    _ ≤ 1 := by
        rw [ENNReal.ofReal_le_one, hFval]
        have hδ : t / c * (1 - ∫ x, id x ∂P) = t - t / c * (∫ x, id x ∂P - μ) := by
          field_simp
          ring
        have hkey : t * (γ - 1) / c ^ 2 * ∫ x, (1 - x) ^ 2 ∂P ≤
            t / c * (∫ x, id x ∂P - μ) := by
          have : t * (γ - 1) / c ^ 2 * ∫ x, (1 - x) ^ 2 ∂P =
              t / c ^ 2 * ((γ - 1) * ∫ x, (1 - x) ^ 2 ∂P) := by ring
          rw [this]
          calc t / c ^ 2 * ((γ - 1) * ∫ x, (1 - x) ^ 2 ∂P)
              ≤ t / c ^ 2 * (c * (∫ x, id x ∂P - μ)) :=
                mul_le_mul_of_nonneg_left hγ (by positivity)
            _ = t / c * (∫ x, id x ∂P - μ) := by field_simp
        linarith

/-- **Products of i.i.d. factors**: for an i.i.d. sequence of law `P` (the coordinates under
`Measure.infinitePi`), `E ∏_{l ∈ B} h(X_l) = (E h(X_0))^{|B|}`. -/
lemma lintegral_prod_infinitePi [IsProbabilityMeasure P] {h : ℝ → ℝ≥0∞} (hh : Measurable h)
    (B : Finset ℕ) :
    ∫⁻ x, ∏ l ∈ B, h (x l) ∂(Measure.infinitePi fun _ : ℕ ↦ P) = (∫⁻ y, h y ∂P) ^ B.card := by
  have hind : iIndepFun (fun (l : ℕ) (x : ℕ → ℝ) ↦ h (x l)) (Measure.infinitePi fun _ : ℕ ↦ P) :=
    iIndepFun_infinitePi (X := fun _ y ↦ h y) fun _ ↦ hh
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun B _ hind fun l ↦ hh.comp (measurable_pi_apply l)]
  rw [Finset.prod_congr rfl fun l _ ↦ (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ P) l).lintegral_comp hh, Finset.prod_const]

/-- **The count of Step 3** [INC-P004, proof of Proposition `prop:key`]: for `β > 0` and a real
`y`, `∑_{l ≥ 0} y 1{β(l+1) < y} ≤ y²/β`: at most `⌊y/β⌋` indices `l` have `β(l+1) < y`. -/
lemma tsum_ofReal_ite_le {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    ∑' l : ℕ, ENNReal.ofReal (if β * (l + 1) < y then y else 0) ≤ ENNReal.ofReal (y ^ 2 / β) := by
  rcases le_or_gt y 0 with hy | hy
  · have : ∀ l : ℕ, ENNReal.ofReal (if β * (l + 1) < y then y else 0) = 0 := fun l ↦ by
      split_ifs <;> simp [hy]
    simp [this]
  set N := ⌊y / β⌋₊ with hN
  have hsupp : ∀ l ∉ Finset.range N, ENNReal.ofReal (if β * (l + 1) < y then y else 0) = 0 := by
    intro l hl
    rw [Finset.mem_range, not_lt] at hl
    have : ¬ β * (l + 1) < y := by
      intro h
      have h1 : ((l : ℝ) + 1) < y / β := by rw [lt_div_iff₀ hβ]; linarith
      have h2 : l + 1 ≤ N := Nat.le_floor (by exact_mod_cast h1.le)
      omega
    simp [this]
  rw [tsum_eq_sum hsupp]
  calc ∑ l ∈ Finset.range N, ENNReal.ofReal (if β * (l + 1) < y then y else 0)
      ≤ ∑ _l ∈ Finset.range N, ENNReal.ofReal y :=
        Finset.sum_le_sum fun l _ ↦ ENNReal.ofReal_le_ofReal (by split_ifs <;> linarith)
    _ = ENNReal.ofReal (N * y) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (y ^ 2 / β) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hNle : (N : ℝ) ≤ y / β := Nat.floor_le (div_nonneg hy.le hβ.le)
        calc (N : ℝ) * y ≤ y / β * y := mul_le_mul_of_nonneg_right hNle hy.le
          _ = y ^ 2 / β := by ring

end Incognita.P004
