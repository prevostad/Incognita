/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TransferPerturbation
public import Incognita.P019.GuardTilt
public import Incognita.P019.HeavyTailsEstimator
public import LMLExplore.Analysis.SpecialFunctions.Log.Basic

/-! # P019, `prop:guards`(a): a strong guard for heavy tails

The class is the set of the laws with `∫ |y|^{1+γ} dP ≤ D` and mean smaller than `M = D^{1/(1+γ)}`.
With the clamps `χ_t` and the level `τ_n` of `Incognita/P019/HeavyTailsEstimator.lean`, let `X(y)`
and `Y(y)` be the means over the sample `y` of `χ_τ` and of `|χ_τ|^{1+γ}`, and `U(z)` the upper
estimator of the mean. The guard is `Ψ(y; z) = n (1 + log (2M / (M - U(z))))` if `U(z) < M`,
`X(y) ≤ U(z)` and `Y(y) ≤ D + n^{-1/8}`, and `0` otherwise.

* `exists_tilt_slope`, `eventually_tilt_mem`: the law `R' = (1 + s v) R` of (G2), where
  `v = v₀ + l (∫ Φ_κ dR - Φ_κ)`, `Φ_κ = |χ_κ|^{1+γ}`: the coefficient `l` is such that the moment of
  `R'` is at most `D`.
* `exists_tilt_reserve`: if `X(y) ≤ m(Q) + δ` and `Y(y) ≤ D + n^{-1/8}`, the log-likelihood ratio of
  `y` is at least `g n - C`, with `g > 0`.
* `guard_heavy_tails`: the frozen statement. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.BatchedBandits Incognita.StochasticBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P019

variable {γ D : ℝ} {R : Measure ℝ}

/-! ### The tilted law -/

/-- **The coefficient of the moment in the tilt** [INC-P019, proof of Proposition `prop:guards`(a),
heavy tails, Step 3, (`eq:tiltok`)]: for a bounded `v₀` with `∫ v₀ dR = 0`, there are `l ≥ 0` and a
level `κ` such that `v = v₀ + l (∫ Φ_κ dR - Φ_κ)` satisfies `∫ v Φ dR ≤ 0`, unless `∫ Φ dR < D`, and
`l (D - ∫ Φ_κ dR)` is small. If `∫ Φ dR = D`, the covariance of `Φ_κ` and `Φ` is at least that of
`Φ_κ₁` and `Φ` for `κ ≥ κ₁`, where `κ₁^{1+γ} > D`. -/
lemma exists_tilt_slope (hγ : 0 < γ) (hD : 0 < D) (hR : R ∈ momentLaws γ D) {v₀ : ℝ → ℝ}
    (hv : Measurable v₀) {b : ℝ} (hb : ∀ y, |v₀ y| ≤ b) (h0 : ∫ y, v₀ y ∂R = 0) {g : ℝ}
    (hg : 0 < g) : ∃ l : ℝ, 0 ≤ l ∧ ∃ κ : ℝ, 0 < κ ∧
      l * (D - ∫ x, |max (-κ) (min x κ)| ^ (1 + γ) ∂R) ≤ g ∧
      (∫ y, |y| ^ (1 + γ) ∂R < D ∨
        ∫ y, (v₀ y + l * (∫ x, |max (-κ) (min x κ)| ^ (1 + γ) ∂R -
          |max (-κ) (min y κ)| ^ (1 + γ))) * |y| ^ (1 + γ) ∂R ≤ 0) := by
  have := hR.1
  obtain ⟨hint, hle⟩ := integrable_moment hD hR
  rcases hle.lt_or_eq with hlt | heq
  · exact ⟨0, le_rfl, 1, one_pos, by simpa using hg.le, .inl hlt⟩
  have hp : 0 < 1 + γ := by linarith
  have hv0 : Integrable (fun y ↦ v₀ y * |y| ^ (1 + γ)) R :=
    hint.bdd_mul hv.aestronglyMeasurable (.of_forall hb)
  set F : ℝ → ℝ → ℝ := fun κ y ↦ |max (-κ) (min y κ)| ^ (1 + γ) with hF
  have hFm (κ : ℝ) : Measurable (F κ) := Measurable.pow_const (by fun_prop) _
  have hFi {κ : ℝ} (hκ : 0 ≤ κ) : Integrable (F κ) R := integrable_clamp_rpow hγ hκ
  have hFΦ {κ : ℝ} (hκ : 0 ≤ κ) : Integrable (fun y ↦ F κ y * |y| ^ (1 + γ)) R :=
    hint.bdd_mul (c := κ ^ (1 + γ)) (hFm κ).aestronglyMeasurable (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact clamp_rpow_le' hγ hκ y)
  -- the covariance of `Φ_κ` and `Φ`
  have hcovi {κ : ℝ} (hκ : 0 ≤ κ) : Integrable (fun y ↦ (F κ y - D) * (|y| ^ (1 + γ) - D)) R := by
    refine ((hFΦ hκ).sub (((hFi hκ).const_mul D).add (hint.const_mul D))).add
      (integrable_const (D * D)) |>.congr (.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hcov {κ : ℝ} (hκ : 0 ≤ κ) : ∫ y, (F κ y - D) * (|y| ^ (1 + γ) - D) ∂R =
      ∫ y, F κ y * |y| ^ (1 + γ) ∂R - D * ∫ y, F κ y ∂R := by
    have h1 (y : ℝ) : (F κ y - D) * (|y| ^ (1 + γ) - D) =
        F κ y * |y| ^ (1 + γ) - D * F κ y - D * (|y| ^ (1 + γ) - D) := by ring
    have h2 : Integrable (fun y ↦ F κ y * |y| ^ (1 + γ) - D * F κ y) R :=
      (hFΦ hκ).sub ((hFi hκ).const_mul D)
    have h3 : Integrable (fun y ↦ D * (|y| ^ (1 + γ) - D)) R :=
      (hint.sub (integrable_const D)).const_mul D
    simp_rw [h1]
    rw [integral_sub h2 h3, integral_sub (hFΦ hκ) ((hFi hκ).const_mul D), integral_const_mul,
      integral_const_mul, integral_sub hint (integrable_const D), heq]
    simp
  obtain ⟨κ₁, hκ₁, hκ₁0⟩ := (((tendsto_rpow_atTop hp).eventually_gt_atTop D).and
    (eventually_gt_atTop 0)).exists
  have hkey (κ : ℝ) (hκ : κ₁ ≤ κ) (y : ℝ) : (F κ₁ y - D) * (|y| ^ (1 + γ) - D) ≤
      (F κ y - D) * (|y| ^ (1 + γ) - D) := by
    simp only [hF]
    rw [abs_clamp hκ₁0.le, abs_clamp (hκ₁0.le.trans hκ)]
    rcases le_total |y| κ₁ with h | h
    · rw [min_eq_left h, min_eq_left (h.trans hκ)]
    · have h1 : κ₁ ^ (1 + γ) ≤ |y| ^ (1 + γ) := Real.rpow_le_rpow hκ₁0.le h hp.le
      have h2 : 0 ≤ |y| ^ (1 + γ) - D := by linarith
      gcongr
  have hpos (y : ℝ) : 0 ≤ (F κ₁ y - D) * (|y| ^ (1 + γ) - D) ∧
      ((F κ₁ y - D) * (|y| ^ (1 + γ) - D) = 0 → |y| ^ (1 + γ) = D) := by
    simp only [hF]
    rw [abs_clamp hκ₁0.le]
    rcases le_total |y| κ₁ with h | h
    · rw [min_eq_left h]
      exact ⟨mul_self_nonneg _, fun h1 ↦ sub_eq_zero.1 (mul_self_eq_zero.1 h1)⟩
    · have h1 : κ₁ ^ (1 + γ) ≤ |y| ^ (1 + γ) := Real.rpow_le_rpow hκ₁0.le h hp.le
      rw [min_eq_right h]
      have h2 : 0 < (κ₁ ^ (1 + γ) - D) * (|y| ^ (1 + γ) - D) :=
        mul_pos (by linarith) (by linarith)
      exact ⟨h2.le, fun h3 ↦ absurd h3 h2.ne'⟩
  set c := ∫ y, (F κ₁ y - D) * (|y| ^ (1 + γ) - D) ∂R with hc
  rcases (integral_nonneg fun y ↦ (hpos y).1 : 0 ≤ c).eq_or_lt with hc0 | hc0
  · -- `Φ` is constant
    have h1 := (integral_eq_zero_iff_of_nonneg (fun y ↦ (hpos y).1) (hcovi hκ₁0.le)).1 hc0.symm
    refine ⟨0, le_rfl, 1, one_pos, by simpa using hg.le, .inr (le_of_eq ?_)⟩
    rw [integral_congr_ae (g := fun y ↦ v₀ y * D), integral_mul_const, h0, zero_mul]
    filter_upwards [h1] with y hy
    rw [zero_mul, add_zero, (hpos y).2 hy]
  · set l := |∫ y, v₀ y * |y| ^ (1 + γ) ∂R| / c with hl
    have hlim : Tendsto (fun κ ↦ l * (D - ∫ y, F κ y ∂R)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun κ ↦ ∫ y, F κ y ∂R) atTop (𝓝 D) := by
        rw [← heq]
        refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ |y| ^ (1 + γ))
          (.of_forall fun κ ↦ (hFm κ).aestronglyMeasurable) ?_ hint (.of_forall fun y ↦ ?_)
        · filter_upwards [eventually_ge_atTop 0] with κ hκ
          refine .of_forall fun y ↦ ?_
          rw [Real.norm_of_nonneg (by positivity)]
          exact clamp_rpow_le hγ hκ y
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop |y|] with κ hκ
          simp only [hF]
          rw [abs_clamp ((abs_nonneg y).trans hκ), min_eq_left hκ]
      simpa using (h1.const_sub D).const_mul l
    obtain ⟨κ, hκ, hκ'⟩ := ((hlim.eventually_lt_const hg).and (eventually_ge_atTop κ₁)).exists
    have hκ0 : 0 < κ := hκ₁0.trans_le hκ'
    refine ⟨l, by positivity, κ, hκ0, hκ.le, .inr ?_⟩
    set I := ∫ x, F κ x ∂R
    have h1 : c ≤ ∫ y, F κ y * |y| ^ (1 + γ) ∂R - D * I := by
      rw [← hcov hκ0.le]
      exact integral_mono (hcovi hκ₁0.le) (hcovi hκ0.le) (hkey κ hκ')
    have h2 (y : ℝ) : (v₀ y + l * (I - F κ y)) * |y| ^ (1 + γ) =
        v₀ y * |y| ^ (1 + γ) + l * (I * |y| ^ (1 + γ) - F κ y * |y| ^ (1 + γ)) := by ring
    change ∫ y, (v₀ y + l * (I - F κ y)) * |y| ^ (1 + γ) ∂R ≤ 0
    have h6 : Integrable (fun y ↦ l * (I * |y| ^ (1 + γ) - F κ y * |y| ^ (1 + γ))) R :=
      ((hint.const_mul I).sub (hFΦ hκ0.le)).const_mul l
    simp_rw [h2]
    rw [integral_add hv0 h6, integral_const_mul,
      integral_sub (hint.const_mul I) (hFΦ hκ0.le), integral_const_mul, heq]
    have h3 : l * c = |∫ y, v₀ y * |y| ^ (1 + γ) ∂R| := div_mul_cancel₀ _ hc0.ne'
    have h4 : 0 ≤ l := by positivity
    have h5 := le_abs_self (∫ y, v₀ y * |y| ^ (1 + γ) ∂R)
    nlinarith

/-- **The tilted law stays in the class** [INC-P019, proof of Proposition `prop:guards`(a), heavy
tails, Step 3]: for a bounded `v` with `∫ v dR = 0`, and `∫ v Φ dR ≤ 0` unless `∫ Φ dR < D`, the law
`(1 + s v) R` has a moment at most `D` and a mean close to `m(R)`, for `s > 0` small. -/
lemma eventually_tilt_mem (hγ : 0 < γ) (hD : 0 < D) (hR : R ∈ momentLaws γ D) {v : ℝ → ℝ}
    (hv : Measurable v) {W : ℝ} (hW : ∀ y, |v y| ≤ W) (h0 : ∫ y, v y ∂R = 0)
    (h : ∫ y, |y| ^ (1 + γ) ∂R < D ∨ ∫ y, v y * |y| ^ (1 + γ) ∂R ≤ 0) {u M : ℝ} (hu : u < R[id])
    (hM : R[id] < M) : ∀ᶠ s in 𝓝[>] (0 : ℝ), (∀ y, |s * v y| ≤ 1 / 2) →
      R.withDensity (fun y ↦ ENNReal.ofReal (1 + s * v y)) ∈ {P ∈ momentLaws γ D | P[id] < M} ∧
        u < (R.withDensity fun y ↦ ENNReal.ofReal (1 + s * v y))[id] := by
  have := hR.1
  obtain ⟨hint, hle⟩ := integrable_moment hD hR
  have hid : Integrable id R := (isLawClass_momentLaws hγ hD).integrable R hR
  have hvΦ : Integrable (fun y ↦ v y * |y| ^ (1 + γ)) R :=
    hint.bdd_mul hv.aestronglyMeasurable (.of_forall hW)
  have hvid : Integrable (fun y ↦ v y * id y) R :=
    hid.bdd_mul hv.aestronglyMeasurable (.of_forall hW)
  have hlin (φ : ℝ → ℝ) (hφ : Integrable φ R) (hvφ : Integrable (fun y ↦ v y * φ y) R) (s : ℝ) :
      Integrable (fun y ↦ (1 + s * v y) * φ y) R ∧
        ∫ y, (1 + s * v y) * φ y ∂R = ∫ y, φ y ∂R + s * ∫ y, v y * φ y ∂R := by
    have h1 (y : ℝ) : (1 + s * v y) * φ y = φ y + s * (v y * φ y) := by ring
    simp_rw [h1]
    exact ⟨hφ.add (hvφ.const_mul s), by rw [integral_add hφ (hvφ.const_mul s), integral_const_mul]⟩
  have hlim (a b : ℝ) : Tendsto (fun s : ℝ ↦ a + s * b) (𝓝[>] 0) (𝓝 a) := by
    have h1 : Continuous fun s : ℝ ↦ a + s * b := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmom : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∫ y, |y| ^ (1 + γ) ∂R + s * ∫ y, v y * |y| ^ (1 + γ) ∂R ≤ D := by
    rcases h with h | h
    · exact ((hlim _ _).eventually_lt_const h).mono fun _ ↦ le_of_lt
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (show (0 : ℝ) < s from hs)) h
      linarith
  filter_upwards [hmom, (hlim R[id] (∫ y, v y * id y ∂R)).eventually_lt_const hM,
    (hlim R[id] (∫ y, v y * id y ∂R)).eventually_const_lt hu] with s h1 h2 h3 hs
  have hpos (y : ℝ) : 0 ≤ 1 + s * v y := by linarith [(abs_le.1 (hs y)).1]
  have hmean : (R.withDensity fun y ↦ ENNReal.ofReal (1 + s * v y))[id] =
      R[id] + s * ∫ y, v y * id y ∂R := by
    rw [P001.integral_withDensity_one_add hv hpos, (hlin id hid hvid s).2]
  refine ⟨⟨⟨P001.isProbabilityMeasure_withDensity_one_add_of_nonneg hv ⟨W, hW⟩ h0 hpos, ?_⟩,
    hmean.trans_lt h2⟩, h3.trans_eq hmean.symm⟩
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (Measurable.ennreal_ofReal (Measurable.pow_const (by fun_prop) _))]
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hpos _)]
  rw [← ofReal_integral_eq_lintegral_ofReal (hlin _ hint hvΦ s).1
    (.of_forall fun y ↦ mul_nonneg (hpos y) (by positivity)), (hlin _ hint hvΦ s).2]
  exact ENNReal.ofReal_le_ofReal h1

/-- The log-likelihood ratio of a sample for the density `1 + s v`, `|v| ≤ W`, when the mean of `v`
over the sample is at least `g` [INC-P019, (`eq:logtilt`)]. -/
lemma le_sum_log_one_add {v : ℝ → ℝ} {W g s : ℝ} (hW : ∀ y, |v y| ≤ W) (hs : 0 < s)
    (hs1 : s * W ≤ 1 / 2) (hs2 : s * W ^ 2 ≤ g / 2) {n : ℕ} {y : Fin n → ℝ}
    (h : n * g ≤ ∑ i, v (y i)) : n * (s * g / 2) ≤ ∑ i, Real.log (1 + s * v (y i)) := by
  have h1 (i : Fin n) : s * v (y i) - s * (g / 2) ≤ Real.log (1 + s * v (y i)) := by
    have h2 : |s * v (y i)| ≤ s * W := by
      rw [abs_mul, abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left (hW _) hs.le
    have h3 := Real.sub_sq_le_log_one_add (x := s * v (y i))
      (by linarith [(abs_le.1 h2).1])
    have h4 : v (y i) ^ 2 ≤ W ^ 2 := sq_le_sq' (abs_le.1 (hW _)).1 (abs_le.1 (hW _)).2
    nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg s), mul_le_mul_of_nonneg_left hs2 hs.le]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ h1 i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  nlinarith

/-- **The gain of (G2)** [INC-P019, proof of Proposition `prop:guards`(a), heavy tails, Steps 3
and 4]: for a law `R` of the class and `u < m(R)`, there are a law `R' = f R` of the class with
`u < m(R')` and constants `δ, g > 0` and `C` such that, for every sample `y` of size `n ≥ 1` whose
clamped mean is at most `u + δ` and whose clamped moment is at most `D + n^{-1/8}`,
`∑ log f(y_i) ≥ g n - C`. -/
lemma exists_tilt_reserve (hγ : 0 < γ) (hD : 0 < D) (hR : R ∈ momentLaws γ D) {u M : ℝ}
    (hu : u < R[id]) (hM : R[id] < M) : ∃ f : ℝ → ℝ, Measurable f ∧ (∀ y, 0 < f y) ∧
      R.withDensity (fun y ↦ ENNReal.ofReal (f y)) ∈ {P ∈ momentLaws γ D | P[id] < M} ∧
      u < (R.withDensity fun y ↦ ENNReal.ofReal (f y))[id] ∧
      ∃ δ : ℝ, 0 < δ ∧ u + δ < M ∧ ∃ g : ℝ, 0 < g ∧ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ τ : ℝ,
        τ = (n : ℝ) ^ (1 / (8 * (1 + γ))) → ∀ y : Fin n → ℝ,
          (∑ i, max (-τ) (min (y i) τ)) / n ≤ u + δ →
          (∑ i, |max (-τ) (min (y i) τ)| ^ (1 + γ)) / n ≤ D + ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹ →
            g * n - C ≤ ∑ i, Real.log (f (y i)) := by
  have := hR.1
  set G := (R[id] - u) / 4 with hG
  have hG0 : 0 < G := by rw [hG]; linarith
  -- the level `t` of `v₀`
  obtain ⟨t, ht, ht0⟩ := ((((tendsto_rpow_atTop hγ).const_div_atTop (2 * D + 1)).eventually_lt_const
    hG0).and (eventually_gt_atTop 0)).exists
  set m := ∫ x, max (-t) (min x t) ∂R with hm
  have hm' : |m| ≤ t := by
    have h := norm_integral_le_of_norm_le_const (μ := R) (f := fun x ↦ max (-t) (min x t)) (C := t)
      (.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_clamp ht0.le]; exact min_le_right _ _)
    rwa [probReal_univ, mul_one] at h
  have hv₀ (y : ℝ) : |m - max (-t) (min y t)| ≤ 2 * t := by
    refine (abs_sub _ _).trans ?_
    have : |max (-t) (min y t)| ≤ t := by rw [abs_clamp ht0.le]; exact min_le_right _ _
    linarith
  obtain ⟨l, hl, κ, hκ, hslope, hsign⟩ := exists_tilt_slope hγ hD hR
    (v₀ := fun y ↦ m - max (-t) (min y t)) (by fun_prop) hv₀
    (by rw [integral_sub (integrable_const m) (integrable_clamp ht0.le), integral_const,
      probReal_univ, one_smul, sub_self]) (half_pos hG0)
  set I := ∫ x, |max (-κ) (min x κ)| ^ (1 + γ) ∂R with hI
  set v : ℝ → ℝ := fun y ↦ m - max (-t) (min y t) + l * (I - |max (-κ) (min y κ)| ^ (1 + γ)) with hv
  have hvm : Measurable v := by
    have : Measurable fun y : ℝ ↦ |max (-κ) (min y κ)| ^ (1 + γ) :=
      Measurable.pow_const (by fun_prop) _
    fun_prop
  have hI0 : 0 ≤ I := integral_nonneg fun y ↦ by positivity
  have hID : I ≤ D := integral_clamp_rpow_le hγ hD hR hκ.le
  set W := 2 * t + l * (D + κ ^ (1 + γ)) with hW
  have hW0 : 0 < W := by positivity
  have hvW (y : ℝ) : |v y| ≤ W := by
    refine (abs_add_le _ _).trans (add_le_add (hv₀ y) ?_)
    rw [abs_mul, abs_of_nonneg hl]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hl
    · linarith [clamp_rpow_le' hγ hκ.le y]
    · have h1 : 0 ≤ |max (-κ) (min y κ)| ^ (1 + γ) := by positivity
      have h2 : 0 ≤ κ ^ (1 + γ) := by positivity
      linarith
  have hv0 : ∫ y, v y ∂R = 0 := by
    have h1 : Integrable (fun y ↦ m - max (-t) (min y t)) R :=
      (integrable_const m).sub (integrable_clamp ht0.le)
    have h2 := integrable_clamp_rpow (L := R) hγ hκ.le
    have h3 : Integrable (fun y ↦ l * (I - |max (-κ) (min y κ)| ^ (1 + γ))) R :=
      ((integrable_const I).sub h2).const_mul l
    change ∫ y, (m - max (-t) (min y t) + l * (I - |max (-κ) (min y κ)| ^ (1 + γ))) ∂R = 0
    rw [integral_add h1 h3, integral_const_mul,
      integral_sub (integrable_const m) (integrable_clamp ht0.le),
      integral_sub (integrable_const I) h2, integral_const, integral_const, probReal_univ,
      one_smul, one_smul, sub_self, sub_self, mul_zero, add_zero]
  -- the size `s` of the tilt
  have hlim (c : ℝ) : Tendsto (fun s : ℝ ↦ s * c) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun s : ℝ ↦ s * c := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨s, ⟨⟨hs, hs1⟩, hs2⟩, hs0⟩ := (((eventually_tilt_mem hγ hD hR hvm hvW hv0 hsign hu hM).and
    ((hlim W).eventually_lt_const (half_pos one_pos))).and
      ((hlim (W ^ 2)).eventually_lt_const (half_pos hG0)) |>.and self_mem_nhdsWithin).exists
  have hs0 : 0 < s := hs0
  have hsv (y : ℝ) : |s * v y| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hs0]
    exact (mul_le_mul_of_nonneg_left (hvW y) hs0.le).trans hs1.le
  obtain ⟨hmem, hmean⟩ := hs hsv
  -- the sizes `n` for which the levels `t` and `κ` are below `τ_n`
  have hw : Tendsto (fun n : ℕ ↦ l * ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.const_mul l
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1
    (((tendsto_clampLevel hγ).eventually_ge_atTop (max t κ)).and
    (hw.eventually_lt_const (half_pos hG0)))
  refine ⟨fun y ↦ 1 + s * v y, by fun_prop, fun y ↦ by linarith [(abs_le.1 (hsv y)).1], hmem, hmean,
    G, hG0, by rw [hG]; linarith, s * G / 2, by positivity, n₁ * (Real.log 2 + s * G / 2),
    fun n hn τ hτ y hX hY ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_or_ge n n₁ with hnn | hnn
  · have h1 : ∑ _i : Fin n, -Real.log 2 ≤ ∑ i, Real.log (1 + s * v (y i)) :=
      Finset.sum_le_sum fun i _ ↦ (abs_le.1 (Real.abs_log_one_add_le_log_two (hsv (y i)))).1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (n : ℝ) ≤ n₁ := by exact_mod_cast hnn.le
    have h3 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h4 : 0 < s * G / 2 := by positivity
    nlinarith
  · obtain ⟨h1, h2⟩ := hn₁ n hnn
    rw [← hτ] at h1
    have hτt : t ≤ τ := (le_max_left _ _).trans h1
    have hτκ : κ ≤ τ := (le_max_right _ _).trans h1
    have h3 := (abs_le.1 (abs_integral_sub_clamp_le hγ hD hR ht0)).2
    have h4 := (abs_le.1 (abs_mean_clamp_sub_le hγ ht0 hτt y)).1
    have htγ : 0 < t ^ γ := by positivity
    have h5 : (∑ i, |max (-τ) (min (y i) τ)| ^ (1 + γ)) / n / t ^ γ ≤ (D + 1) / t ^ γ := by
      refine div_le_div_of_nonneg_right (hY.trans (add_le_add_right ?_ D)) htγ.le
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))
    have h6 : (2 * D + 1) / t ^ γ = D / t ^ γ + (D + 1) / t ^ γ := by ring
    have h7 : (∑ i, |max (-κ) (min (y i) κ)| ^ (1 + γ)) / n ≤ D + ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹ := by
      refine le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) hn0.le) hY
      rw [abs_clamp hκ.le, abs_clamp (hκ.le.trans hτκ)]
      exact Real.rpow_le_rpow (le_min (abs_nonneg _) hκ.le) (min_le_min_left _ hτκ) (by linarith)
    have h8 := mul_le_mul_of_nonneg_left h7 hl
    have h9 : ∑ i, v (y i) = n * (m - (∑ i, max (-t) (min (y i) t)) / n +
        l * (I - (∑ i, |max (-κ) (min (y i) κ)| ^ (1 + γ)) / n)) := by
      simp only [hv, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have h10 : n * G ≤ ∑ i, v (y i) := by
      rw [h9]
      refine mul_le_mul_of_nonneg_left ?_ hn0.le
      have h11 : R[id] = 4 * G + u := by rw [hG]; ring
      linarith
    have h12 := le_sum_log_one_add hvW hs0 hs1.le hs2.le h10
    have h13 : 0 ≤ n₁ * (Real.log 2 + s * G / 2) := by
      have := Real.log_pos one_lt_two
      positivity
    linarith

/-! ### The guard -/

/-- `K e^{-β √n}` is at most `C e^{-n^{1/C}}` for some `C`: the form of (G1). -/
lemma exists_exp_neg_sqrt_le (K : ℝ) {β : ℝ} (hβ : 0 < β) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    1 ≤ n → K * Real.exp (-(β * √n)) ≤ C * Real.exp (-(n : ℝ) ^ (1 / C)) := by
  refine ⟨max 4 (K * Real.exp (1 / (4 * β))), by positivity, fun n hn ↦ ?_⟩
  set C := max 4 (K * Real.exp (1 / (4 * β))) with hC
  have hC4 : 4 ≤ C := le_max_left _ _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ (1 / C) ≤ β * √n + 1 / (4 * β) := by
    have h2 : (n : ℝ) ^ (1 / C) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (one_div_le_one_div_of_le (by norm_num) hC4)
    have h3 : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]
      norm_num
    rw [← h3]
    refine h2.trans ?_
    have h4 : β * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 + 1 / (4 * β) - (n : ℝ) ^ (1 / 4 : ℝ) =
        β * ((n : ℝ) ^ (1 / 4 : ℝ) - 1 / (2 * β)) ^ 2 := by
      field_simp
      ring
    have h5 : 0 ≤ β * ((n : ℝ) ^ (1 / 4 : ℝ) - 1 / (2 * β)) ^ 2 := by positivity
    linarith
  calc K * Real.exp (-(β * √n))
      = K * Real.exp (1 / (4 * β)) * Real.exp (-(β * √n + 1 / (4 * β))) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ C * Real.exp (-(n : ℝ) ^ (1 / C)) := by
        gcongr
        exact le_max_right _ _

/-- [INC-P019, Proposition `prop:guards`(a), heavy tails] For `γ, D > 0`, the class of the laws `P`
with `∫ |y|^{1+γ} P(dy) ≤ D` and mean smaller than `D^{1/(1+γ)}` has a strong guard. -/
theorem guard_heavy_tails {γ D : ℝ} (hγ : 0 < γ) (hD : 0 < D) :
    ∃ Ψ : TwoSampleStatistic,
      IsStrongGuard {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))} Ψ := by
  obtain ⟨U, hUm, hU⟩ := exists_upperEstimator hγ hD
  set M := D ^ (1 / (1 + γ)) with hM
  have hM0 : 0 < M := by positivity
  set X : (n : ℕ) → (Fin n → ℝ) → ℝ := fun n y ↦ (∑ i, max (-(n : ℝ) ^ (1 / (8 * (1 + γ))))
    (min (y i) ((n : ℝ) ^ (1 / (8 * (1 + γ)))))) / n with hX
  set Y : (n : ℕ) → (Fin n → ℝ) → ℝ := fun n y ↦ (∑ i, |max (-(n : ℝ) ^ (1 / (8 * (1 + γ))))
    (min (y i) ((n : ℝ) ^ (1 / (8 * (1 + γ)))))| ^ (1 + γ)) / n with hY
  have hXm (n : ℕ) : Measurable (X n) := by fun_prop
  have hYm (n : ℕ) : Measurable (Y n) :=
    (Finset.measurable_sum _ fun i _ ↦ Measurable.pow_const (by fun_prop) _).div_const _
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : TwoSampleStatistic, ∀ (n n' : ℕ) (y : Fin n → ℝ) (z : Fin n' → ℝ),
      Ψ n n' y z = if U n' z < M ∧ X n y ≤ U n' z ∧ Y n y ≤ D + ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹ then
        (n * (1 + Real.log (2 * M / (M - U n' z)))).toNNReal else 0 := by
    refine ⟨⟨fun n n' y z ↦ if U n' z < M ∧ X n y ≤ U n' z ∧ Y n y ≤ D + ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹
      then (n * (1 + Real.log (2 * M / (M - U n' z)))).toNNReal else 0, fun n n' ↦ ?_⟩,
      fun _ _ _ _ ↦ rfl⟩
    have h1 : Measurable fun x : (Fin n → ℝ) × (Fin n' → ℝ) ↦ U n' x.2 :=
      (hUm n').comp measurable_snd
    have h2 : Measurable fun x : (Fin n → ℝ) × (Fin n' → ℝ) ↦ X n x.1 := (hXm n).comp measurable_fst
    have h3 : Measurable fun x : (Fin n → ℝ) × (Fin n' → ℝ) ↦ Y n x.1 := (hYm n).comp measurable_fst
    exact Measurable.ite ((measurableSet_lt h1 measurable_const).inter
      ((measurableSet_le h2 h1).inter (measurableSet_le h3 measurable_const))) (by fun_prop)
      measurable_const
  have hmean (P : Measure ℝ) (hP : P ∈ momentLaws γ D) : -M ≤ P[id] :=
    (abs_le.1 (abs_integral_le_integral_abs.trans ((P007.momentLaws_basic hγ hD).1 P hP).2.2)).1
  -- (G1), with a constant larger than the information constant
  have key (P : Measure ℝ) (hP : P ∈ {P ∈ momentLaws γ D | P[id] < M}) (Q : Measure ℝ)
      (hQ : Q ∈ {P ∈ momentLaws γ D | P[id] < M}) (hPQ : P[id] < Q[id]) :
      ∃ c, LMLExplore.Bandits.dInf {P ∈ momentLaws γ D | P[id] < M} P Q[id] < ENNReal.ofReal c ∧
        Ψ.Detects P Q c := by
    have := hP.1.1
    have := hQ.1.1
    have hQM : 0 < M - Q[id] := sub_pos.2 hQ.2
    have hP' := hmean P hP.1
    have hQ' := hmean Q hQ.1
    have hlog0 : 0 ≤ Real.log (2 * M / (M - Q[id])) :=
      Real.log_nonneg ((one_le_div hQM).2 (by linarith))
    refine ⟨1 / 2 + Real.log (2 * M / (M - Q[id])), ?_, by linarith, ?_⟩
    · refine dInf_mean_lt_lt (isLawClass_momentLaws hγ hD) convex_momentLaws
        (dirac_mem_momentLaws hγ hD) hP.1 hPQ hQ.2 (lt_of_le_of_lt ?_ (by linarith :
          Real.log (2 * M / (M - Q[id])) < _))
      exact Real.log_le_log (div_pos (by linarith) hQM)
        (div_le_div_of_nonneg_right (by linarith) hQM.le)
    obtain ⟨hlo, hup⟩ := hU Q hQ.1
    obtain ⟨b, hb, L, hL, hup⟩ := hup ((M - Q[id]) / 2) (half_pos hQM)
    have hlim : Tendsto (fun n : ℕ ↦ D / ((n : ℝ) ^ (1 / (8 * (1 + γ)))) ^ γ +
        ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹) atTop (𝓝 (0 + 0)) :=
      (((tendsto_rpow_atTop hγ).comp (tendsto_clampLevel hγ)).const_div_atTop D).add
        ((tendsto_rpow_atTop (by norm_num)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
    rw [add_zero] at hlim
    obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (hlim.eventually_lt_const (sub_pos.2 hPQ))
    set β := min (1 / 2) b with hβ
    have hβ0 : 0 < β := lt_min (by norm_num) hb
    obtain ⟨C, hC0, hC⟩ := exists_exp_neg_sqrt_le (4 + (4 + L) + Real.exp (β * √n₂)) hβ0
    refine ⟨C, hC0, fun n n' hn hnn' ↦ le_trans ?_ (hC n hn)⟩
    have hn' := hn.trans hnn'
    have hnn : √(n : ℝ) ≤ √n' := Real.sqrt_le_sqrt (by exact_mod_cast hnn')
    rcases lt_or_ge n n₂ with hlt | hge
    · refine measureReal_le_one.trans ?_
      have h1 : √(n : ℝ) ≤ √n₂ := Real.sqrt_le_sqrt (by exact_mod_cast hlt.le)
      calc (1 : ℝ) ≤ Real.exp (β * √n₂) * Real.exp (-(β * √n)) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp (by nlinarith)
        _ ≤ _ := by
            gcongr
            linarith
    -- the exceptional sets of `y` and of `z`
    have hS := measureReal_atypical_le hγ (P := P) hn rfl
      (S := {y | Q[id] < X n y ∨ D + ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹ < Y n y}) fun y h1 h2 ↦ by
        have h3 := (abs_le.1 (abs_integral_sub_clamp_le hγ hD hP.1
          (one_pos.trans_le (clampLevel_spec hγ hn).1))).1
        have h4 := integral_clamp_rpow_le hγ hD hP.1 (zero_le_one.trans (clampLevel_spec hγ hn).1)
        have h5 := hn₂ n hge
        have h6 := (abs_lt.1 h1).2
        have h7 := (abs_lt.1 h2).2
        rintro (h | h)
        · dsimp only [X] at h
          linarith
        · dsimp only [Y] at h
          linarith
    have hsub : {x : (Fin n → ℝ) × (Fin n' → ℝ) |
        (Ψ n n' x.1 x.2 : ℝ) < (1 / 2 + Real.log (2 * M / (M - Q[id]))) * n} ⊆
        {y | Q[id] < X n y ∨ D + ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹ < Y n y} ×ˢ Set.univ ∪
          Set.univ ×ˢ ({z | U n' z < Q[id]} ∪ {z | Q[id] + (M - Q[id]) / 2 < U n' z}) := by
      rintro ⟨y, z⟩ h
      by_contra hout
      simp only [Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, true_and,
        not_or, not_lt] at hout
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hout
      have h : (Ψ n n' y z : ℝ) < (1 / 2 + Real.log (2 * M / (M - Q[id]))) * n := h
      have h5 : 0 < M - U n' z := by linarith
      rw [hΨ, ite_eq_left ⟨sub_pos.1 h5, h1.trans h3, h2⟩] at h
      have h6 := (Real.le_coe_toNNReal _).trans_lt h
      have h7 : Real.log (2 * M / (M - Q[id])) ≤ Real.log (2 * M / (M - U n' z)) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by linarith) h5 (by linarith))
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith
    have hexp (a : ℝ) (ha : β ≤ a) (k : ℝ) (hk : √(n : ℝ) ≤ k) :
        Real.exp (-(a * k)) ≤ Real.exp (-(β * √n)) := by
      have : 0 ≤ a := hβ0.le.trans ha
      gcongr
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ, mul_one,
      one_mul]
    have h1 := hexp (1 / 2) (min_le_left _ _) √n le_rfl
    have h2 := hexp (1 / 2) (min_le_left _ _) √n' hnn
    have h3 := hexp b (min_le_right _ _) n' (hnn.trans
      (Real.sqrt_le_self_iff.2 (.inr (by exact_mod_cast hn'))))
    rw [one_div_mul_eq_div] at h1 h2
    have h4 := hlo n' hn'
    have h5 := hup n' hn'
    have h6 := measureReal_union_le (μ := Measure.pi fun _ : Fin n' ↦ Q) {z | U n' z < Q[id]}
      {z | Q[id] + (M - Q[id]) / 2 < U n' z}
    have h7 := mul_le_mul_of_nonneg_left h3 hL.le
    have h8 : 0 ≤ Real.exp (β * √n₂) * Real.exp (-(β * √n)) := by positivity
    linarith
  refine ⟨Ψ, ⟨⟨fun P hP Q hQ h ↦ ?_, fun P hP Q hQ h ↦ ?_, fun R hR Q hQ hQR ↦ ?_⟩, key⟩⟩
  · obtain ⟨c, hc, -⟩ := key P hP Q hQ h
    exact hc.ne_top
  · obtain ⟨c, -, hc⟩ := key P hP Q hQ h
    exact ⟨c, hc⟩
  · -- (G2)
    have := hQ.1.1
    obtain ⟨f, hf, hf0, hmem, hmean', δ, hδ, hδM, g, hg, C, hgain⟩ :=
      exists_tilt_reserve hγ hD hR.1 hQR hR.2
    refine ⟨_, hmem, hmean', f, hf, hf0, rfl, ?_⟩
    obtain ⟨b, hb, L, hL, hup⟩ := (hU Q hQ.1).2 δ hδ
    have hQ' := hmean Q hQ.1
    set q := 1 + Real.log (2 * M / (M - (Q[id] + δ))) with hq
    have hd : 0 < M - (Q[id] + δ) := sub_pos.2 hδM
    have hq0 : 0 < q := by
      have := Real.log_nonneg ((one_le_div hd).2 (by linarith : M - (Q[id] + δ) ≤ 2 * M))
      linarith
    refine exists_reserve (Ψ := Ψ) hf0 (A := fun n' ↦ {z | U n' z ≤ Q[id] + δ})
      (fun n' ↦ measurableSet_le (hUm n') measurable_const) hb hL (div_pos hg hq0) (C := C)
      (fun n' hn' ↦ ?_) fun n' _ z hz n hn y hne ↦ ?_
    · refine le_trans (le_of_eq ?_) (hup n' hn')
      congr 1
      ext z
      simp
    · have hz : U n' z ≤ Q[id] + δ := hz
      rw [hΨ] at hne ⊢
      split_ifs at hne ⊢ with h
      · have h1 : 0 < n * (1 + Real.log (2 * M / (M - U n' z))) := by
          by_contra hle
          exact hne (Real.toNNReal_of_nonpos (not_lt.1 hle))
        rw [Real.coe_toNNReal _ h1.le]
        refine le_trans (sub_le_sub_right ?_ C)
          (hgain n hn _ rfl y (h.2.1.trans hz) h.2.2)
        have h2 : Real.log (2 * M / (M - U n' z)) ≤ Real.log (2 * M / (M - (Q[id] + δ))) :=
          Real.log_le_log (div_pos (by linarith) (sub_pos.2 h.1))
            (div_le_div_of_nonneg_left (by linarith) hd (by linarith))
        calc g / q * (n * (1 + Real.log (2 * M / (M - U n' z)))) ≤ g / q * (n * q) := by
              rw [hq]
              gcongr
          _ = g * n := by field_simp
      · exact absurd rfl hne

end Incognita.P019
