/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.JumpDynkin
public import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-! # The payoff of a spider

[INC-P017, Lemma `lem:spider`, (iv)] (`spider_payoff`). For a spider with the rewards `χ`, the
clocks `ω` and the weights `w`, let `X(s) = |p|` be the distance to the tie on the leg
`-L w + p e_j`:

* `exists_spider_dist`: `E cos(t X(r)) = 1 - ½ t² ∫_0^r E cos(t X(s)) ds`, because the clocks of the
  legs add up to the time; so `X(r)` is the absolute value of a Gaussian variable of variance `r`,
  and `E X(r) = √(2 r / π)`;
* `inner_eq_of_leg`: on every leg, the integrand of the payoff is the same linear function of `X`
  and of the rewards, and the rewards are centred.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal unitInterval InnerProductSpace

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Spider

variable {α : Type*} [Fintype α] [DecidableEq α] {R : Measure (Omega α)}

/-- The rewards are integrable in the pair of the path and the time. -/
lemma integrable_reward_prod (hR : IsLimitPolicy α R) (l : α) (r : I) :
    Integrable (fun q : Omega α × I ↦ q.1.1 q.2 l) (R.prod (volume.restrict (Set.Ioc 0 r))) := by
  have := hR.isProbabilityMeasure
  have hm : AEStronglyMeasurable (fun q : Omega α × I ↦ q.1.1 q.2 l)
      (R.prod (volume.restrict (Set.Ioc 0 r))) :=
    (by fun_prop : Continuous fun q : Omega α × I ↦ q.1.1 q.2 l).measurable.aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod_symm _ hm.eNorm]
  refine (lintegral_mono fun s ↦ Incognita.P001.lintegral_enorm_le_of_le hR s
    fun p _ ↦ Incognita.P001.abs_coord_le p s l).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

omit [DecidableEq α] in
/-- The clocks add up to the time: a sum of integrals against the clocks, whose integrands agree
with one function `F` when their clocks run, is the integral of `F`. -/
lemma sum_setIntegral_clock_eq {p : Omega α} (hp : p.2 ∈ allocations α) {f : α → I → ℝ} {F : I → ℝ}
    (hF : Continuous F) (h : ∀ j, ∀ᵐ s ∂clockMeasure p.2 j, f j s = F s) (r : I) :
    ∑ j, ∫ s in Set.Ioc 0 r, f j s ∂clockMeasure p.2 j = ∫ s in Set.Ioc 0 r, F s := by
  have hfin : ∀ j, IsFiniteMeasure (clockMeasure p.2 j) := fun j ↦
    ⟨by rw [clockMeasure_univ hp]; exact ENNReal.ofReal_lt_top⟩
  rw [Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (ae_restrict_of_ae (h j)),
    ← integral_finsetSum_measure fun j _ ↦ (hF.integrableOn_Icc (a := 0) (b := r)).mono_set
      Set.Ioc_subset_Icc_self, ← Measure.sum_fintype, ← Measure.restrict_sum_of_countable,
    Measure.sum_fintype, sum_clockMeasure hp]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : α → E} {w : α → ℝ}

/-- **The legs of a spider and its clocks**: at each time the rewards are on the leg of an arm `j`
with `w_j ≠ 0`, and while the clock of `j` runs they are on the leg of `j`, outside the tie. -/
lemma exists_spider_form_clock [Nontrivial α] (hv : AffineIndependent ℝ v) (hw : IsLocalWeights v w)
    (hne : ∀ j, w ≠ Pi.single j 1) (hR : IsSpider v w R) :
    ∃ θ : ℝ, θ ≠ 0 ∧ ∀ᵐ p ∂R,
      (∀ s, ∃ j, w j ≠ 0 ∧ ∃ m q : ℝ, 0 ≤ q ∧
        ∀ l, θ * p.1 s l = w l * (m + if l = j then q else 0)) ∧
      ∀ j, ∀ᵐ s ∂clockMeasure p.2 j, w j ≠ 0 ∧ ∃ m q : ℝ, 0 < q ∧
        ∀ l, θ * p.1 s l = w l * (m + if l = j then q else 0) := by
  have hother := exists_ne_weight_ne_zero hw hne
  obtain ⟨θ, hθ, hform⟩ := exists_spider_form hv hw hne hR
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [ae_clockMeasure_eq_restrict hR hθ (hform.mono fun p h ↦ h.2), hform, hR.mem_leg,
    hR.isLimitPolicy.ae_mem] with p hclock ⟨h0, hform⟩ hleg hp
  refine ⟨fun s ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hleg s
    obtain ⟨m, q, hq, hx⟩ := hform s i hi
    by_cases hi0 : w i = 0
    · obtain ⟨j, -, hj⟩ := hother i
      refine ⟨j, hj, m, 0, le_rfl, fun l ↦ ?_⟩
      rw [hx, ite_self]
      split_ifs with h
      · rw [h, hi0, zero_mul, zero_mul]
      · rfl
    · exact ⟨i, hi0, m, q, hq, hx⟩
  · by_cases hj : w j = 0
    · have h1 : clockMeasure p.2 j = 0 := by
        rw [← Measure.measure_univ_eq_zero, clockMeasure_univ hp.2, h0 j hj, ENNReal.ofReal_zero]
      simp [h1]
    obtain ⟨k, hjk, hk⟩ := hother j
    rw [hclock j k hjk hj hk]
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_const (by fun_prop)).measurableSet]
      with s hs
    obtain ⟨i, hi⟩ := hleg s
    obtain ⟨m, q, hq, hx⟩ := hform s i hi
    have h1 : 0 < θ / w j * p.1 s j - θ / w k * p.1 s k := hs
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, hx, hx, mul_div_cancel_left₀ _ hj,
      mul_div_cancel_left₀ _ hk] at h1
    have hji : j = i := by
      by_contra hne
      rw [ite_eq_right hne] at h1
      split_ifs at h1 <;> linarith
    subst hji
    rw [ite_eq_left rfl, ite_eq_right hjk.symm] at h1
    exact ⟨hj, m, q, by linarith, hx⟩

/-- **The distance to the tie of a spider**: there is a function `X` of the rewards, equal to
`|w_j| q / |θ|` on the leg of the arm `j`, such that `X(s)` has the mean `√(2 s / π)`. -/
lemma exists_spider_dist [Nontrivial α] (hother : ∀ j, ∃ k, j ≠ k ∧ w k ≠ 0)
    (hR : IsLimitPolicy α R) {θ : ℝ} (hθ : θ ≠ 0) (hform : ∀ᵐ p ∂R,
      (∀ s, ∃ j, w j ≠ 0 ∧ ∃ m q : ℝ, 0 ≤ q ∧
        ∀ l, θ * p.1 s l = w l * (m + if l = j then q else 0)) ∧
      ∀ j, ∀ᵐ s ∂clockMeasure p.2 j, w j ≠ 0 ∧ ∃ m q : ℝ, 0 < q ∧
        ∀ l, θ * p.1 s l = w l * (m + if l = j then q else 0)) :
    ∃ X : (α → ℝ) → ℝ, Continuous X ∧
      (∀ x j m q, w j ≠ 0 → 0 ≤ q → (∀ l, θ * x l = w l * (m + if l = j then q else 0)) →
        X x = |θ / w j|⁻¹ * q) ∧
      (∀ r, Integrable (fun q : Omega α × I ↦ X (q.1.1 q.2)) (R.prod (volume.restrict
        (Set.Ioc 0 r)))) ∧
      ∀ s, Integrable (fun p ↦ X (p.1 s)) R ∧ ∫ p, X (p.1 s) ∂R = √(2 * s / Real.pi) := by
  have := hR.isProbabilityMeasure
  choose k hjk hk using hother
  let M : α → (α → ℝ) → ℝ := fun j x ↦ θ / w j * x j - θ / w (k j) * x (k j)
  let Y : α → (α → ℝ) → ℝ := fun j x ↦ |θ / w j|⁻¹ * max (M j x) 0
  have hYc : ∀ j, Continuous (Y j) := fun j ↦ by simp only [Y, M]; fun_prop
  have hXc : Continuous fun x ↦ ∑ j, Y j x := continuous_finsetSum _ fun j _ ↦ hYc j
  -- the values on a leg
  have hdiv : ∀ {x : α → ℝ} {j m q}, (∀ l, θ * x l = w l * (m + if l = j then q else 0)) → ∀ l,
      w l ≠ 0 → θ / w l * x l = m + if l = j then q else 0 := fun hx l hl ↦ by
    rw [div_mul_eq_mul_div, hx, mul_div_cancel_left₀ _ hl]
  have hMj : ∀ {x : α → ℝ} {j m q}, w j ≠ 0 →
      (∀ l, θ * x l = w l * (m + if l = j then q else 0)) → M j x = q := fun {x j m q} hj hx ↦ by
    simp only [M]
    rw [hdiv hx _ hj, hdiv hx _ (hk j), ite_eq_left rfl, ite_eq_right (hjk j).symm]
    ring
  have hMi : ∀ {x : α → ℝ} {j m q}, 0 ≤ q → (∀ l, θ * x l = w l * (m + if l = j then q else 0)) →
      ∀ i ≠ j, w i ≠ 0 → M i x ≤ 0 := fun {x j m q} hq hx i hij hi ↦ by
    simp only [M]
    rw [hdiv hx _ hi, hdiv hx _ (hk i), ite_eq_right hij]
    split_ifs <;> linarith
  have hYi : ∀ {x : α → ℝ} {j m q}, w j ≠ 0 → 0 ≤ q →
      (∀ l, θ * x l = w l * (m + if l = j then q else 0)) →
        ∀ i, Y i x = if i = j then |θ / w j|⁻¹ * q else 0 := fun {x j m q} hj hq hx i ↦ by
    split_ifs with h
    · subst h; simp only [Y, hMj hj hx, max_eq_left hq]
    · by_cases hi : w i = 0
      · simp [Y, hi]
      · simp only [Y, max_eq_right (hMi hq hx i h hi), mul_zero]
  have hX : ∀ x j m q, w j ≠ 0 → 0 ≤ q → (∀ l, θ * x l = w l * (m + if l = j then q else 0)) →
      ∑ i, Y i x = |θ / w j|⁻¹ * q := fun x j m q hj hq hx ↦ by simp [hYi hj hq hx]
  have hint : ∀ s, Integrable (fun p : Omega α ↦ ∑ j, Y j (p.1 s)) R := fun s ↦
    integrable_finsetSum _ fun j _ ↦ ((((hR.martingale j).integrable s).const_mul _).sub
      (((hR.martingale (k j)).integrable s).const_mul _)).pos_part.const_mul _
  refine ⟨fun x ↦ ∑ j, Y j x, hXc, hX, fun r ↦ integrable_finsetSum _ fun j _ ↦
    (((integrable_reward_prod hR j r).const_mul _).sub
      ((integrable_reward_prod hR (k j) r).const_mul _)).pos_part.const_mul _, fun s ↦ ⟨hint s, ?_⟩⟩
  -- the cosine transform of `X(r)` solves a linear equation
  have hcosc : ∀ t : ℝ, Continuous fun x : α → ℝ ↦ Real.cos (t * ∑ j, Y j x) := fun t ↦
    Real.continuous_cos.comp (hXc.const_mul t)
  have hstep : ∀ t r j, Integrable (fun p : Omega α ↦ t ^ 2 * ∫ s in Set.Ioc 0 r,
      Real.cos (t * ∑ i, Y i (p.1 s)) ∂clockMeasure p.2 j) R ∧
      ∫ p, (1 - Real.cos (t * Y j (p.1 r))) ∂R = (∫ p, t ^ 2 * ∫ s in Set.Ioc 0 r,
        Real.cos (t * ∑ i, Y i (p.1 s)) ∂clockMeasure p.2 j ∂R) / 2 := fun t r j ↦ by
    by_cases hj : w j = 0
    · have h0 : ∀ᵐ p ∂R, t ^ 2 * ∫ s in Set.Ioc 0 r,
          Real.cos (t * ∑ i, Y i (p.1 s)) ∂clockMeasure p.2 j = 0 := hform.mono fun p hp ↦ by
        have h1 : clockMeasure p.2 j = 0 := ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1
          ((hp.2 j).mono fun s hs ↦ hs.1 hj))
        simp [h1]
      refine ⟨(integrable_zero _ _ _).congr (h0.mono fun p hp ↦ hp.symm), ?_⟩
      rw [integral_congr_ae h0]
      simp [Y, hj]
    have ha : θ / w j ≠ 0 := div_ne_zero hθ hj
    set c : α → ℝ := Pi.single j (θ / w j) - Pi.single (k j) (θ / w (k j))
    have hc : ∀ x : α → ℝ, ∑ l, c l * x l = M j x := fun x ↦ by
      simp [c, M, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
    obtain ⟨h1, h2⟩ := integral_one_sub_cos_pos_part hR c (t * |θ / w j|⁻¹) r
    simp only [hc] at h1 h2
    have h3 : ∀ᵐ p ∂R, ∑ l, c l ^ 2 * ∫ s in Set.Ioc 0 r, (if 0 < M j (p.1 s) then
        (t * |θ / w j|⁻¹) ^ 2 * Real.cos (t * |θ / w j|⁻¹ * M j (p.1 s)) else 0)
          ∂clockMeasure p.2 l = t ^ 2 * ∫ s in Set.Ioc 0 r,
            Real.cos (t * ∑ i, Y i (p.1 s)) ∂clockMeasure p.2 j := by
      filter_upwards [hform] with p hp
      rw [Finset.sum_eq_single j (fun l _ hl ↦ ?_) (by simp)]
      · have hcj : c j = θ / w j := by simp [c, hjk j]
        rw [hcj, integral_congr_ae (g := fun s ↦ (t * |θ / w j|⁻¹) ^ 2 *
          Real.cos (t * ∑ i, Y i (p.1 s))) (ae_restrict_of_ae ((hp.2 j).mono
            fun s ⟨_, m, q, hq, hx⟩ ↦ ?_)), integral_const_mul, ← mul_assoc]
        · congr 1
          rw [mul_pow, inv_pow, sq_abs]
          field_simp
        · dsimp only
          rw [hMj hj hx, ite_eq_left hq, hX _ j m q hj hq.le hx, mul_assoc t]
      · exact mul_eq_zero_of_right _ (integral_eq_zero_of_ae (ae_restrict_of_ae ((hp.2 l).mono
          fun s ⟨_, m, q, hq, hx⟩ ↦ ite_eq_right (not_lt.2 (hMi hq.le hx j hl.symm hj)))))
    refine ⟨h1.congr h3, ?_⟩
    rw [← integral_congr_ae h3, ← h2]
    simp only [Y, mul_assoc]
  have hcos : ∀ t r, ∫ p, Real.cos (t * ∑ j, Y j (p.1 r)) ∂R =
      1 + -(t ^ 2 / 2) * ∫ s in Set.Ioc 0 r, ∫ p, Real.cos (t * ∑ j, Y j (p.1 s)) ∂R := fun t r ↦ by
    have hb : ∀ {f : Omega α → ℝ}, Continuous f → Integrable (fun p ↦ Real.cos (f p)) R := fun hf ↦
      (integrable_const (1 : ℝ)).mono' (Real.continuous_cos.comp hf).measurable.aestronglyMeasurable
        (ae_of_all _ fun p ↦ Real.abs_cos_le_one _)
    have hev : Continuous fun p : Omega α ↦ p.1 r := by fun_prop
    have hi : ∀ j, Integrable (fun p : Omega α ↦ 1 - Real.cos (t * Y j (p.1 r))) R := fun j ↦
      (integrable_const 1).sub (hb (((hYc j).comp hev).const_mul t))
    have hi' : Integrable (fun p : Omega α ↦ Real.cos (t * ∑ j, Y j (p.1 r))) R :=
      hb ((hXc.comp hev).const_mul t)
    have h1 : ∫ p, (1 - Real.cos (t * ∑ j, Y j (p.1 r))) ∂R =
        ∑ j, ∫ p, (1 - Real.cos (t * Y j (p.1 r))) ∂R := by
      rw [← integral_finsetSum _ fun j _ ↦ hi j]
      refine integral_congr_ae (hform.mono fun p hp ↦ ?_)
      obtain ⟨j, hj, m, q, hq, hx⟩ := hp.1 r
      dsimp only
      rw [hX _ j m q hj hq hx, Finset.sum_eq_single j (fun i _ hi ↦ by
        rw [hYi hj hq hx, ite_eq_right hi]; simp) (by simp), hYi hj hq hx, ite_eq_left rfl]
    have hswap := integral_integral_swap (μ := R) (ν := volume.restrict (Set.Ioc 0 r))
      (f := fun p s ↦ Real.cos (t * ∑ j, Y j (p.1 s))) ((integrable_const (1 : ℝ)).mono'
        ((hcosc t).comp (by fun_prop : Continuous fun q : Omega α × I ↦
          q.1.1 q.2)).measurable.aestronglyMeasurable (ae_of_all _ fun q ↦ Real.abs_cos_le_one _))
    have h2 : ∑ j, ∫ p, (1 - Real.cos (t * Y j (p.1 r))) ∂R =
        t ^ 2 / 2 * ∫ s in Set.Ioc 0 r, ∫ p, Real.cos (t * ∑ j, Y j (p.1 s)) ∂R := by
      rw [Finset.sum_congr rfl fun j _ ↦ (hstep t r j).2, ← Finset.sum_div,
        ← integral_finsetSum _ fun j _ ↦ (hstep t r j).1, ← hswap, div_mul_eq_mul_div,
        ← integral_const_mul]
      congr 1
      refine integral_congr_ae (hR.ae_mem.mono fun p hp ↦ ?_)
      dsimp only
      rw [← Finset.mul_sum, sum_setIntegral_clock_eq hp.2 (F := fun s ↦
        Real.cos (t * ∑ j, Y j (p.1 s))) ((hcosc t).comp p.1.continuous) fun j ↦ ae_of_all _
          fun s ↦ rfl]
    rw [integral_sub (integrable_const 1) hi', h2] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    linarith
  have hexp := fun t ↦ eq_exp_of_eq_one_add_mul_integral (continuous_of_dominated
    (bound := fun _ ↦ 1) (fun s ↦ ((hcosc t).comp (by fun_prop : Continuous fun p : Omega α ↦
      p.1 s)).measurable.aestronglyMeasurable) (fun s ↦ ae_of_all _ fun p ↦ Real.abs_cos_le_one _)
    (integrable_const _) (ae_of_all R fun p ↦ (hcosc t).comp p.1.continuous)) (hcos t) s
  have h := integral_eq_sqrt_of_integral_cos (P := R) (X := fun p ↦ ∑ j, Y j (p.1 s))
    (v := ⟨s, s.property.1⟩) (hXc.comp (by fun_prop : Continuous fun p : Omega α ↦
      p.1 s)).measurable (fun p ↦ Finset.sum_nonneg fun j _ ↦ by simp only [Y]; positivity)
    (hint s) fun t ↦ (hexp t).trans (congrArg Real.exp
      (show -(t ^ 2 / 2) * (s : ℝ) = -((s : ℝ) * t ^ 2 / 2) by ring))
  exact h

/-- **The integrand of the payoff on the leg of the arm `j`**, with `d = |w_j| q / |θ|` the distance
to the tie, is a linear function of `d` and of the rewards that does not depend on `j`. -/
lemma inner_eq_of_leg (hw : IsLocalWeights v w) (hN : ∑ l, |w l| ≠ 0) {θ : ℝ} (hθ : θ ≠ 0)
    {x : α → ℝ} {j : α} {m q : ℝ}
    (hx : ∀ l, θ * x l = w l * (m + if l = j then q else 0)) :
    ⟪∑ l, x l • v l, v j⟫_ℝ = ∑ l, x l * ‖v l‖ ^ 2 + (∑ i, w i * ‖v i - ∑ l, w l • v l‖ ^ 2) /
      (∑ l, |w l|) * (θ / |θ| * (|θ / w j|⁻¹ * q) - ∑ l, w l / |w l| * x l) := by
  have hsum : ∀ c : α → ℝ, θ * ∑ l, c l * x l = m * ∑ l, w l * c l + w j * c j * q := fun c ↦ by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun l _ ↦ show θ * (c l * x l) =
      m * (w l * c l) + if l = j then w l * c l * q else 0 by
        rw [mul_left_comm, hx]; split_ifs <;> ring]
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hin : ⟪∑ l, x l • v l, v j⟫_ℝ = ∑ l, ⟪v l, v j⟫_ℝ * x l := by
    simp only [sum_inner, real_inner_smul_left, mul_comm]
  have hv : ∑ l, w l * ⟪v l, v j⟫_ℝ = ‖∑ l, w l • v l‖ ^ 2 := by
    rw [← hw.inner_eq j]; simp only [sum_inner, real_inner_smul_left]
  have habs : ∀ l, w l * (w l / |w l|) = |w l| := fun l ↦ by
    rw [mul_div_assoc', ← abs_mul_abs_self, mul_self_div_self]
  have h1 : θ * (θ / |θ| * (|θ / w j|⁻¹ * q)) = |w j| * q := by
    rw [abs_div, inv_div, show θ * (θ / |θ| * (|w j| / |θ| * q)) = θ * θ / (|θ| * |θ|) *
      (|w j| * q) by ring, abs_mul_abs_self, div_self (mul_self_ne_zero.2 hθ), one_mul]
  -- the weighted variance decomposition, seen from the origin
  have hvar : ∑ i, w i * ‖v i - ∑ l, w l • v l‖ ^ 2 =
      ∑ i, w i * ‖v i‖ ^ 2 - ‖∑ l, w l • v l‖ ^ 2 := by
    have h := Finset.sum_mul_norm_sub_sq_eq Finset.univ hw.sum_eq_one 0 v
    simp only [zero_sub, norm_neg, norm_sub_rev (∑ l, w l • v l)] at h
    linarith
  refine mul_left_cancel₀ hθ ?_
  rw [hin, hsum, hv, real_inner_self_eq_norm_sq, mul_add, show ∑ l, x l * ‖v l‖ ^ 2 =
    ∑ l, ‖v l‖ ^ 2 * x l from Finset.sum_congr rfl fun l _ ↦ mul_comm _ _, hsum, mul_left_comm θ,
    mul_sub, h1, hsum, hvar]
  simp only [habs]
  field_simp
  ring

end Spider

/-- [INC-P017, Lemma `lem:spider`(iv)] For a spider `R` whose weights `w` are not one of the `e_j`,
there is a sign `θ ∈ {-1, 1}` such that, for all `r ∈ [0, 1]`,
`Γ_r(R) = (θ / ∑_l |w_l|) (∑_j w_j |v_j - v̂|²) ∫_0^r √(2 s / π) ds`. -/
theorem spider_payoff
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : α → E} (hv : AffineIndependent ℝ v) {w : α → ℝ}
    (hw : Incognita.StochasticBandits.LimitGame.IsLocalWeights v w)
    (hne : ∀ j : α, w ≠ Pi.single j 1)
    {R : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hR : Incognita.StochasticBandits.LimitGame.IsSpider v w R) :
    ∃ θ : ℝ, (θ = -1 ∨ θ = 1) ∧ ∀ r : unitInterval,
      Incognita.StochasticBandits.LimitGame.localPayoff v r R =
        θ / (∑ l, |w l|) * (∑ j, w j * ‖v j - ∑ l, w l • v l‖ ^ 2) *
          ∫ s in (0 : ℝ)..r, Real.sqrt (2 * s / Real.pi) := by
  have hL := hR.isLimitPolicy
  have := hL.isProbabilityMeasure
  -- another arm with a nonzero weight
  have hother := exists_ne_weight_ne_zero hw hne
  have hN : ∑ l, |w l| ≠ 0 := by
    obtain ⟨j, -, hj⟩ := hother (Classical.arbitrary α)
    exact (Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨j, Finset.mem_univ j, abs_pos.2 hj⟩).ne'
  obtain ⟨θ, hθ, hform⟩ := exists_spider_form_clock hv hw hne hR
  obtain ⟨X, hXc, hX, hXi, hXm⟩ := exists_spider_dist hother hL hθ hform
  refine ⟨θ / |θ|, ?_, fun r ↦ ?_⟩
  · rcases lt_or_gt_of_ne hθ with h | h
    · left; rw [abs_of_neg h, div_neg, div_self hθ]
    · right; rw [abs_of_pos h, div_self hθ]
  set κ := ∑ j, w j * ‖v j - ∑ l, w l • v l‖ ^ 2
  set N := ∑ l, |w l|
  let F : (α → ℝ) → ℝ := fun x ↦ ∑ l, x l * ‖v l‖ ^ 2 +
    κ / N * (θ / |θ| * X x - ∑ l, w l / |w l| * x l)
  have hFc : Continuous F := by simp only [F]; fun_prop
  -- the integrand of the payoff is `F` on every leg
  have h1 : localPayoff v r R = ∫ p : Omega α, (∫ s in Set.Ioc 0 r, F (p.1 s)) ∂R := by
    refine integral_congr_ae ?_
    filter_upwards [hform, hL.ae_mem] with p hp hp2
    refine sum_setIntegral_clock_eq hp2.2 (hFc.comp p.1.continuous) (fun j ↦ ?_) r
    filter_upwards [hp.2 j] with s ⟨hj, m, q, hq, hx⟩
    simp only [F, Function.comp_apply]
    rw [hX _ j m q hj hq.le hx]
    exact inner_eq_of_leg hw hN hθ hx
  have hi : ∀ l, Integrable (fun q : Omega α × I ↦ q.1.1 q.2 l)
    (R.prod (volume.restrict (Set.Ioc 0 r))) := fun l ↦ integrable_reward_prod hL l r
  have hswap := integral_integral_swap (μ := R) (ν := volume.restrict (Set.Ioc 0 r))
    (f := fun p s ↦ F (p.1 s)) ((integrable_finsetSum _ fun l _ ↦ (hi l).mul_const _).add
      ((((hXi r).const_mul _).sub (integrable_finsetSum _ fun l _ ↦ (hi l).const_mul _)).const_mul
        _))
  -- the rewards are centred
  have hF : ∀ s : I, ∫ p, F (p.1 s) ∂R =
      θ / |θ| / N * κ * √(2 * s / Real.pi) := fun s ↦ by
    have hj : ∀ l, Integrable (fun p : Omega α ↦ p.1 s l) R := fun l ↦
      (hL.martingale l).integrable s
    have hs : ∀ c : α → ℝ, Integrable (fun p : Omega α ↦ ∑ l, c l * p.1 s l) R ∧
        ∫ p : Omega α, ∑ l, c l * p.1 s l ∂R = 0 := fun c ↦ by
      refine ⟨integrable_finsetSum _ fun l _ ↦ (hj l).const_mul _, ?_⟩
      rw [integral_finsetSum _ fun l _ ↦ (hj l).const_mul _]
      simp [integral_const_mul, Incognita.P001.integral_coord_eq_zero hL]
    have h2 := hs fun l ↦ ‖v l‖ ^ 2
    have h3 := hs fun l ↦ w l / |w l|
    have h4 : Integrable (fun p : Omega α ↦ θ / |θ| * X (p.1 s) - ∑ l, w l / |w l| * p.1 s l) R :=
      ((hXm s).1.const_mul _).sub h3.1
    simp only [F, mul_comm _ (‖v _‖ ^ 2)]
    rw [integral_add h2.1 (h4.const_mul _), h2.2,
      integral_const_mul, integral_sub ((hXm s).1.const_mul _) h3.1, h3.2, integral_const_mul,
      (hXm s).2]
    ring
  rw [h1, hswap, ← setIntegral_Ioc_unitInterval fun s ↦ √(2 * s / Real.pi), ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ hF)

end Incognita.P017
