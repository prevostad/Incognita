/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.BoundsValue
public import Incognita.P017.ScalingTranslate
public import Incognita.P017.ValueWindow
public import Mathlib.NumberTheory.Real.GoldenRatio

/-! # P017, `prop:value`(iii): the anytime value is at most `φ^{5/2}` times the known-horizon value

The proof of the frozen statement `Incognita.Statements.P017.value_bounds` [INC-P017, Proposition
`prop:value`(iii)]. The bounds `0 < V_K < ∞` are [INC-P001, Theorem `thm:bounds`]
(`P001.bounds`), and `V_K ≤ W_K` follows from (ii). For the upper bound on `W_K`, a minimiser for
`V_K` is restarted at geometric times of ratio `x²`, as in the paper.

Two choices are for convenience. The blocks are added one at a time, in front of a policy on
`[0, ∞)` (`exists_restart`), and time is counted from the start of the first block, whose length is
`s (x² - 1)`: there is no initial block with one arm. With `D² (x - 1) = x + 1`, the induction
(`exists_geometric_restarts`) carries the bound
`r_t(R, h) + D √s V ≤ x D √(s + t) V`, which is the sum of the paper's geometric series. Then
`s → 0`, and `x = φ` gives `x D = φ^{5/2}`.

## Main statements

* `lintegral_likelihoodAt_halfLine`: the likelihood at time `t` has mean `1`.
* `riskAt_le_risk`: the risk at time `t ≤ 1` is at most the risk at time `1`.
* `riskAt_map_add_le`: the risk of two independent policies run on two clocks.
* `anytimeValue_le_mul_value`: `W_K ≤ x D V_K`.
* `Incognita.P017.value_bounds` [INC-P017, Proposition `prop:value`(iii)].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Risk

variable {α : Type*} [Fintype α]

/-- The likelihood at time `t` is measurable, for paths on `[0, 1]` or on `[0, ∞)`. -/
lemma measurable_ofReal_likelihoodAt' {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    [SecondCountableTopology T] (h : α → ℝ) (t : T) :
    Measurable fun ω : C(T, α → ℝ) × C(T, α → ℝ) ↦ ENNReal.ofReal (likelihoodAt h t ω) :=
  ENNReal.measurable_ofReal.comp (Continuous.measurable (by unfold likelihoodAt; fun_prop))

/-- The likelihood at time `t = L u` on `[0, ∞)` is the likelihood at time `u` of the rescaled path,
in the instance `√L h`. -/
lemma likelihoodAt_rescaleMap_unitToHalfLine {L : ℝ≥0} (hL : 0 < L) (h : α → ℝ) (u : I)
    (ω : OmegaHalfLine α) :
    likelihoodAt (√(L : ℝ) • h) u (rescaleMap (L : ℝ) (unitToHalfLine L) ω) =
      likelihoodAt h (unitToHalfLine L u) ω := by
  have hL' : 0 < (L : ℝ) := NNReal.coe_pos.2 hL
  have hs : √(L : ℝ) ≠ 0 := (Real.sqrt_pos.2 hL').ne'
  simp only [likelihoodAt, rescaleMap, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
    Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt hL'.le]
  refine congrArg Real.exp (congrArg₂ _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    (congrArg (· / 2) (Finset.sum_congr rfl fun k _ ↦ ?_))) <;> field_simp

variable [DecidableEq α]

/-- The likelihood at time `t` of a policy on `[0, 1]` has mean `1`. -/
lemma lintegral_likelihoodAt_unit [Nontrivial α] {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) (t : I) : ∫⁻ ω, ENNReal.ofReal (likelihoodAt h t ω) ∂Q = 1 := by
  have h1 := lintegral_likelihood_mul hQ h t (G := fun _ ↦ 1) measurable_const
  simp only [mul_one] at h1
  have := Incognita.P001.isProbabilityMeasure_withDensity_likelihood hQ h
  rw [← h1, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, measure_univ]

/-- The likelihood at time `t` of a policy on `[0, ∞)` has mean `1`. -/
lemma lintegral_likelihoodAt_halfLine [Nontrivial α] {R : Measure (OmegaHalfLine α)}
    (hR : IsHalfLinePolicy α R) (h : α → ℝ) (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (likelihoodAt h t ω) ∂R = 1 := by
  have hL : 0 < t + 1 := by positivity
  obtain ⟨u, hu⟩ := exists_unitToHalfLine_eq hL (le_add_of_nonneg_right zero_le_one : t ≤ t + 1)
  have h1 := lintegral_likelihoodAt_unit (isLimitPolicy_rescaleHalfLine hR hL)
    (√((t + 1 : ℝ≥0) : ℝ) • h) u
  rw [rescaleHalfLine, lintegral_map (measurable_ofReal_likelihoodAt' _ u)
    (measurable_rescaleMap _ _)] at h1
  simpa only [likelihoodAt_rescaleMap_unitToHalfLine hL, hu] using h1

/-- The risk of a policy on `[0, 1]` at time `t` is at most its risk at time `1`: the clocks are
nondecreasing and the likelihood is a martingale. -/
lemma riskAt_le_risk [Nontrivial α] {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (h : α → ℝ)
    (t : I) : riskAt Q h t ≤ risk α Q h := by
  have hsplit : riskAt Q h t = ∫⁻ ω, ENNReal.ofReal (likelihoodAt h t ω) *
      ENNReal.ofReal (lossAt h t ω) ∂Q :=
    lintegral_congr fun ω ↦ ENNReal.ofReal_mul (Real.exp_nonneg _)
  have hG : Measurable[filtration α t] fun ω : Omega α ↦ ENNReal.ofReal (lossAt h t ω) :=
    ENNReal.measurable_ofReal.comp (stronglyMeasurable_comp_coord
      (g := fun p ↦ ∑ k, ((⨆ i, h i) - h k) * p.2 k) (by fun_prop) t).measurable
  rw [hsplit, ← lintegral_likelihood_mul hQ h t hG, risk]
  refine lintegral_mono_ae (hQ.ae_mem.mono fun ω hω ↦ ?_)
  rw [ENNReal.ofReal_mul (p := likelihood α h ω) (Real.exp_nonneg _)]
  gcongr
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hω.2.1 k unitInterval.le_one')
    (sub_nonneg.2 (le_ciSup (Set.finite_range h).bddAbove k))

/-- The risk at time `0` is `0`. -/
lemma riskAt_time_zero {R : Measure (OmegaHalfLine α)} (hR : IsHalfLinePolicy α R) (h : α → ℝ) :
    riskAt R h 0 = 0 := by
  rw [riskAt, lintegral_congr_ae (g := fun _ ↦ 0) (hR.ae_mem.mono fun ω hω ↦ ?_), lintegral_zero]
  simp [lossAt, hω.2.2.1]

/-- **The risk of two independent policies run on two clocks**
(`isHalfLinePolicy_map_add`): `r_t ≤ √L r_{a(t)}(Q, √L h) + r_{b(t)}(R, h)`. The likelihood is the
product of the two likelihoods, which have mean `1`. -/
lemma riskAt_map_add_le [Nontrivial α] {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    {R : Measure (OmegaHalfLine α)} (hR : IsHalfLinePolicy α R) (L : ℝ≥0) (a : C(ℝ≥0, I))
    (b : C(ℝ≥0, ℝ≥0)) (h : α → ℝ) (t : ℝ≥0) :
    riskAt ((Q.prod R).map fun ω ↦
        rescaleMap (α := α) (L : ℝ)⁻¹ a ω.1 + rescaleMap (α := α) 1 b ω.2) h t ≤
      ENNReal.ofReal √(L : ℝ) * riskAt Q (√(L : ℝ) • h) (a t) + riskAt R h (b t) := by
  have := hQ.isProbabilityMeasure
  have := hR.isProbabilityMeasure
  have hsq : √(L : ℝ) * √(L : ℝ) = L := Real.mul_self_sqrt L.coe_nonneg
  have hsup : (⨆ i, √(L : ℝ) * h i) = √(L : ℝ) * ⨆ i, h i :=
    (Real.mul_iSup_of_nonneg (Real.sqrt_nonneg _) _).symm
  -- the likelihood factorizes and the regret is a sum
  have hlik : ∀ ω : Omega α × OmegaHalfLine α, likelihoodAt h t
      (rescaleMap (α := α) (L : ℝ)⁻¹ a ω.1 + rescaleMap (α := α) 1 b ω.2) =
        likelihoodAt (√(L : ℝ) • h) (a t) ω.1 * likelihoodAt h (b t) ω.2 := fun ω ↦ by
    simp only [likelihoodAt, (rescaleMap_add_apply a b ω t _).1,
      (rescaleMap_add_apply a b ω t _).2, ← Real.exp_add, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, mul_pow, Real.sq_sqrt L.coe_nonneg]
    have e1 : ∑ k, h k * (√(L : ℝ) * ω.1.1 (a t) k) = ∑ k, √(L : ℝ) * h k * ω.1.1 (a t) k :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    have e2 : ∑ k, h k ^ 2 * (L * ω.1.2 (a t) k) = ∑ k, L * h k ^ 2 * ω.1.2 (a t) k :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [e1, e2]
    congr 1
    ring
  have hloss : ∀ ω : Omega α × OmegaHalfLine α, lossAt h t
      (rescaleMap (α := α) (L : ℝ)⁻¹ a ω.1 + rescaleMap (α := α) 1 b ω.2) =
        √(L : ℝ) * lossAt (√(L : ℝ) • h) (a t) ω.1 + lossAt h (b t) ω.2 := fun ω ↦ by
    simp only [lossAt, (rescaleMap_add_apply a b ω t _).2, Pi.smul_apply, smul_eq_mul, hsup,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    linear_combination (-((⨆ i, h i) - h k) * ω.1.2 (a t) k) * hsq
  rw [riskAt, lintegral_map (measurable_likelihoodAt_mul_lossAt h t)
    (measurable_rescaleMap_add _ a b)]
  let f₁ : Omega α → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
    (likelihoodAt (√(L : ℝ) • h) (a t) ω * lossAt (√(L : ℝ) • h) (a t) ω)
  let l₁ : Omega α → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (likelihoodAt (√(L : ℝ) • h) (a t) ω)
  let f₂ : OmegaHalfLine α → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal
    (likelihoodAt h (b t) ω * lossAt h (b t) ω)
  let l₂ : OmegaHalfLine α → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (likelihoodAt h (b t) ω)
  have hf₁ : Measurable f₁ := measurable_likelihoodAt_mul_lossAt _ _
  have hl₁ : Measurable l₁ := measurable_ofReal_likelihoodAt' _ _
  have hf₂ : Measurable f₂ := measurable_likelihoodAt_mul_lossAt _ _
  have hl₂ : Measurable l₂ := measurable_ofReal_likelihoodAt' _ _
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal √(L : ℝ) * (f₁ ω.1 * l₂ ω.2) + l₁ ω.1 * f₂ ω.2 ∂Q.prod R := by
        refine lintegral_mono fun ω ↦ ?_
        have hp₁ : 0 ≤ likelihoodAt (√(L : ℝ) • h) (a t) ω.1 := Real.exp_nonneg _
        have hp₂ : 0 ≤ likelihoodAt h (b t) ω.2 := Real.exp_nonneg _
        have heq : likelihoodAt (√(L : ℝ) • h) (a t) ω.1 * likelihoodAt h (b t) ω.2 *
            (√(L : ℝ) * lossAt (√(L : ℝ) • h) (a t) ω.1 + lossAt h (b t) ω.2) =
          √(L : ℝ) * (likelihoodAt (√(L : ℝ) • h) (a t) ω.1 *
            lossAt (√(L : ℝ) • h) (a t) ω.1 * likelihoodAt h (b t) ω.2) +
          likelihoodAt (√(L : ℝ) • h) (a t) ω.1 *
            (likelihoodAt h (b t) ω.2 * lossAt h (b t) ω.2) := by ring
        simp only [hlik, hloss, heq]
        refine ENNReal.ofReal_add_le.trans_eq ?_
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul' hp₂,
          ENNReal.ofReal_mul (q := likelihoodAt h (b t) ω.2 * lossAt h (b t) ω.2) hp₁]
    _ = _ := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_prod_mul hf₁.aemeasurable hl₂.aemeasurable,
          lintegral_prod_mul hl₁.aemeasurable hf₂.aemeasurable,
          lintegral_likelihoodAt_halfLine hR, lintegral_likelihoodAt_unit hQ, mul_one, one_mul]
        rfl

end Risk

section Restarts

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]

/-- **One restart.** If the risk of `Q ∈ 𝒲` is at most `V`, playing `Q` on `[0, L]` and then an
independent `R ∈ 𝒲_∞` has a risk at most `√L V + r_{(t - L)⁺}(R, h)` at every time `t`. -/
lemma exists_restart {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) {V : ℝ≥0∞}
    (hV : ∀ h, risk α Q h ≤ V) {R : Measure (OmegaHalfLine α)} (hR : IsHalfLinePolicy α R)
    {L : ℝ≥0} (hL : 0 < L) :
    ∃ R' : Measure (OmegaHalfLine α), IsHalfLinePolicy α R' ∧
      ∀ h t, riskAt R' h t ≤ ENNReal.ofReal √(L : ℝ) * V + riskAt R h (t - L) := by
  obtain ⟨a, b, hma, hmb, ha0, hb0, hb, hab⟩ := exists_clocks hL
  refine ⟨_, isHalfLinePolicy_map_add hQ hR hma hmb ha0 hb0 hab, fun h t ↦ ?_⟩
  refine (riskAt_map_add_le hQ hR L a b h t).trans ?_
  rw [hb]
  gcongr
  exact (riskAt_le_risk hQ _ _).trans (hV _)

/-- **Restarts at geometric times.** Let the risk of `Q ∈ 𝒲` be at most `V`, `x > 1`, `D ≥ 0` and
`D² (x - 1) = x + 1`. After `n` restarts, with blocks of lengths `s x^{2i} (x² - 1)`, the policy `R`
satisfies `r_t(R, h) + D √s V ≤ x D √(s + t) V` as long as `s + t ≤ s x^{2n}`. -/
lemma exists_geometric_restarts {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) {V : ℝ≥0∞}
    (hV : ∀ h, risk α Q h ≤ V) {x D : ℝ} (hx : 1 < x) (hD : 0 ≤ D)
    (hxD : D ^ 2 * (x - 1) = x + 1) (n : ℕ) :
    ∀ s : ℝ≥0, 0 < s → ∃ R : Measure (OmegaHalfLine α), IsHalfLinePolicy α R ∧
      ∀ (h : α → ℝ) (t : ℝ≥0), (s : ℝ) + t ≤ s * (x ^ 2) ^ n →
        riskAt R h t + ENNReal.ofReal (D * √(s : ℝ)) * V ≤
          ENNReal.ofReal (x * D * √((s : ℝ) + t)) * V := by
  have hx0 : 0 < x := one_pos.trans hx
  have hx2 : 1 < x ^ 2 := one_lt_pow₀ hx two_ne_zero
  have hDx : D ≤ x * D := le_mul_of_one_le_left hD hx.le
  induction n with
  | zero =>
    intro s hs
    obtain ⟨R, hR⟩ := exists_isHalfLinePolicy (α := α)
    refine ⟨R, hR, fun h t ht ↦ ?_⟩
    obtain rfl : t = 0 := by
      rw [pow_zero, mul_one] at ht
      exact NNReal.coe_injective (le_antisymm (by simpa using ht) t.coe_nonneg)
    rw [riskAt_time_zero hR, zero_add, NNReal.coe_zero, add_zero]
    gcongr
  | succ n ih =>
    intro s hs
    have hs' : 0 < (s : ℝ) := NNReal.coe_pos.2 hs
    -- the length of the first block, and the parameter of the next ones
    let L : ℝ≥0 := ⟨s * (x ^ 2 - 1), mul_nonneg hs'.le (by linarith)⟩
    let s₁ : ℝ≥0 := ⟨s * x ^ 2, by positivity⟩
    have hLc : (L : ℝ) = s * (x ^ 2 - 1) := rfl
    have hs₁c : (s₁ : ℝ) = s * x ^ 2 := rfl
    have hL : 0 < L := NNReal.coe_pos.1 (by rw [hLc]; exact mul_pos hs' (by linarith))
    obtain ⟨R, hR, hRb⟩ := ih s₁ (NNReal.coe_pos.1 (by rw [hs₁c]; positivity))
    obtain ⟨R', hR', hR'b⟩ := exists_restart hQ hV hR hL
    have hsqL : √(L : ℝ) = D * (x - 1) * √(s : ℝ) := by
      rw [Real.sqrt_eq_iff_mul_self_eq L.coe_nonneg
        (mul_nonneg (mul_nonneg hD (by linarith)) (Real.sqrt_nonneg _)), hLc]
      have h1 : √(s : ℝ) * √(s : ℝ) = s := Real.mul_self_sqrt hs'.le
      linear_combination -(D ^ 2 * (x - 1) ^ 2) * h1 - (s : ℝ) * (x - 1) * hxD
    have hsqs : √(s₁ : ℝ) = x * √(s : ℝ) := by
      rw [hs₁c, Real.sqrt_mul hs'.le, Real.sqrt_sq hx0.le, mul_comm]
    -- the cost of the first block is absorbed
    have habs : ENNReal.ofReal √(L : ℝ) * V + ENNReal.ofReal (D * √(s : ℝ)) * V =
        ENNReal.ofReal (D * √(s₁ : ℝ)) * V := by
      rw [← add_mul, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity), hsqL, hsqs]
      congr 2
      ring
    refine ⟨R', hR', fun h t ht ↦ ?_⟩
    calc riskAt R' h t + ENNReal.ofReal (D * √(s : ℝ)) * V
        ≤ ENNReal.ofReal √(L : ℝ) * V + riskAt R h (t - L) +
            ENNReal.ofReal (D * √(s : ℝ)) * V := by
          gcongr
          exact hR'b h t
      _ = riskAt R h (t - L) + ENNReal.ofReal (D * √(s₁ : ℝ)) * V := by
          rw [← habs]
          ring
      _ ≤ ENNReal.ofReal (x * D * √((s : ℝ) + t)) * V := by
          rcases le_total t L with htL | htL
          · rw [tsub_eq_zero_of_le htL, riskAt_time_zero hR, zero_add, hsqs]
            have : D * (x * √(s : ℝ)) ≤ x * D * √((s : ℝ) + t) := by
              rw [← mul_assoc, mul_comm D x]
              gcongr
              exact le_add_of_nonneg_right t.coe_nonneg
            gcongr
          · have hst : (s₁ : ℝ) + (t - L : ℝ≥0) = s + t := by
              rw [NNReal.coe_sub htL, hs₁c, hLc]
              ring
            rw [← hst]
            refine hRb h (t - L) ?_
            rw [hst, hs₁c]
            exact ht.trans_eq (by ring)

/-- `W_K ≤ x D V_K` for `x > 1`, `D ≥ 0` and `D² (x - 1) = x + 1`, that is, for the factor
`x √((x + 1)/(x - 1))` of the paper. -/
lemma anytimeValue_le_mul_value {x D : ℝ} (hx : 1 < x) (hD : 0 ≤ D)
    (hxD : D ^ 2 * (x - 1) = x + 1) :
    anytimeValue α ≤ ENNReal.ofReal (x * D) * value α := by
  have hxD0 : 0 ≤ x * D := mul_nonneg (by linarith) hD
  have hVtop : value α ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Incognita.P001.bounds (α := α)).2
  obtain ⟨Q, hQ, hQV⟩ := (Incognita.P001.values_attained (α := α) Set.univ_nonempty
    (Measure.dirac 0)).2.2
  have hV : ∀ h, risk α Q h ≤ value α := fun h ↦ (le_iSup (risk α Q) h).trans_eq hQV
  -- the first block has a length of order `1 / (m + 1)`, and the last one ends after `m`
  have hex : ∀ m : ℕ, ∃ R : Measure (OmegaHalfLine α), IsHalfLinePolicy α R ∧
      ∀ (h : α → ℝ) (t : ℝ≥0), (t : ℝ) ≤ m → riskAt R h t ≤
        ENNReal.ofReal (x * D * √(1 / ((m : ℝ) + 1) + t)) * value α := fun m ↦ by
    let s : ℝ≥0 := 1 / ((m : ℝ≥0) + 1)
    have hsc : (s : ℝ) = 1 / ((m : ℝ) + 1) := by simp [s]
    have hs : 0 < s := by positivity
    have hs' : 0 < (s : ℝ) := NNReal.coe_pos.2 hs
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (((s : ℝ) + m) / s) (one_lt_pow₀ hx two_ne_zero)
    obtain ⟨R, hR, hRb⟩ := exists_geometric_restarts hQ hV hx hD hxD n s hs
    refine ⟨R, hR, fun h t ht ↦ ?_⟩
    rw [← hsc]
    refine le_self_add.trans (hRb h t ?_)
    rw [div_lt_iff₀ hs'] at hn
    linarith
  choose Rs hRs hb using hex
  obtain ⟨φ, hφ, R, hR, hlim⟩ := scaling_compact Rs hRs
  refine iInf₂_le_of_le R hR (iSup₂_le fun t ht ↦ iSup_le fun h ↦ ?_)
  refine ENNReal.div_le_of_le_mul ?_
  have hlim' : Tendsto (fun m ↦ ENNReal.ofReal (x * D * √(1 / (((φ m : ℕ) : ℝ) + 1) + t)) *
      value α) atTop (𝓝 (ENNReal.ofReal (x * D * √(0 + (t : ℝ))) * value α)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (Tendsto.const_mul _
      ((Real.continuous_sqrt.tendsto _).comp (Tendsto.add_const _
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))))) (Or.inr hVtop)
  refine (le_of_tendsto_of_tendsto (hlim t ht h) hlim' ?_).trans_eq ?_
  · obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
    filter_upwards [eventually_ge_atTop N] with m hm
    exact hb (φ m) h t (hN.trans (Nat.cast_le.2 (hm.trans (hφ.id_le m))))
  · rw [zero_add, ENNReal.ofReal_mul hxD0]
    ring

end Restarts

/-- [INC-P017, Proposition `prop:value`(iii)] For every `K ≥ 2`,
`0 < V_K ≤ W_K ≤ φ^{5/2} V_K < ∞`, where `φ = (1 + √5)/2`, and `φ^{5/2} < 3.34`. -/
theorem value_bounds
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] :
    0 < Incognita.StochasticBandits.LimitGame.value α ∧
      Incognita.StochasticBandits.LimitGame.value α ≤
        Incognita.StochasticBandits.LimitGame.anytimeValue α ∧
      Incognita.StochasticBandits.LimitGame.anytimeValue α ≤
        ENNReal.ofReal (Real.goldenRatio ^ (5 / 2 : ℝ)) *
          Incognita.StochasticBandits.LimitGame.value α ∧
      ENNReal.ofReal (Real.goldenRatio ^ (5 / 2 : ℝ)) *
          Incognita.StochasticBandits.LimitGame.value α < ⊤ ∧
      Real.goldenRatio ^ (5 / 2 : ℝ) < 3.34 := by
  have hφ := Real.goldenRatio_pos
  have hsq := Real.goldenRatio_sq
  have hb := Incognita.P001.bounds (α := α)
  have hK : (1 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.one_lt_card
  have hsq' : ∀ y : ℝ, (Real.goldenRatio ^ y) ^ 2 = Real.goldenRatio ^ (y * 2) := fun y ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hφ.le, Nat.cast_ofNat]
  refine ⟨(ENNReal.ofReal_pos.2 (mul_pos (mul_pos Incognita.StochasticBandits.kappa_pos
      (Incognita.StochasticBandits.lambdaK_pos _)) (Real.sqrt_pos.2 (by linarith)))).trans_le hb.1,
    (windowValue_one α).symm.trans_le (windowValue_le_anytimeValue one_pos), ?_,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hb.2.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  · -- `D = φ^{3/2}`
    have h32 : (Real.goldenRatio ^ (3 / 2 : ℝ)) ^ 2 = Real.goldenRatio ^ 3 := by
      rw [hsq', ← Real.rpow_natCast]
      norm_num
    have hmul : Real.goldenRatio ^ (5 / 2 : ℝ) =
        Real.goldenRatio * Real.goldenRatio ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' hφ.le (by norm_num)]
      norm_num
    rw [hmul]
    refine anytimeValue_le_mul_value Real.one_lt_goldenRatio (by positivity) ?_
    rw [h32]
    linear_combination (Real.goldenRatio ^ 2 + 1) * hsq
  · have h52 : (Real.goldenRatio ^ (5 / 2 : ℝ)) ^ 2 = 5 * Real.goldenRatio + 3 := by
      have : (Real.goldenRatio ^ (5 / 2 : ℝ)) ^ 2 = Real.goldenRatio ^ 5 := by
        rw [hsq', ← Real.rpow_natCast]
        norm_num
      rw [this]
      linear_combination (Real.goldenRatio ^ 3 + Real.goldenRatio ^ 2 + 2 * Real.goldenRatio + 3)
        * hsq
    have h5 : √5 < 2.25 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have hlt : Real.goldenRatio < 1.625 := by
      rw [Real.goldenRatio]
      linarith
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [h52]
    linarith

end Incognita.P017
