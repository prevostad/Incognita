/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.TvDualIntegrand

/-! # P013: the dual objective for total variation

[INC-P013, Theorem `thm:tv-dual`(b)], the claims on `G` alone, without the programme.

With `a = x p`, `b = c p'`, a maximiser of `a log (r/x) + b log ((A + v - r)/c)` over
`[A, A + η] ∩ [0, A + v]` is `a (A + v)/(a + b)` clipped to this interval
(`tvDualIntegrand_eq_clip`): one formula for the three regimes of `tv_dual_integrand`. It is
measurable in `y`, so `y ↦ Φ_{x,c}` is measurable (`aemeasurable_tvDualIntegrand`). Hence:

* `G` does not depend on the dominating measure (`tvDualObjective_eq_of_ac`), because `Φ_{x,c}` is
  homogeneous in `(p, p')`;
* `G` is concave on the polytope (`add_tvDualObjective_le`), because a mixture of two maximisers is
  feasible for the mixture of the parameters;
* the polytope is compact (`isCompact_tvDualPolytope`).
-/

@[expose] public section

open MeasureTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P013

/-! ### The integrand -/

section Integrand

variable {x c p p' A v η r s : ℝ}

/-- A feasible point bounds `Φ_{x,c}` from below. -/
lemma le_tvDualIntegrand (hA : A ≤ r) (hAη : r ≤ A + η) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : r + s = A + v) :
    ((x * p : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (r / x)) +
        ((c * p' : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (s / c)) ≤
      tvDualIntegrand x c p p' A v η := by
  obtain ⟨g, hg, hgr⟩ := exists_mem_tvDualFeasible hA hAη hr (by linarith : r ≤ A + v)
  have hgs : v - η * g = s := by linarith
  refine le_of_eq_of_le ?_ (le_iSup₂ g hg)
  rw [hgr, hgs]

/-- [INC-P013, Theorem `thm:tv-dual`(a)] One formula for the three regimes: the maximiser is the
critical point `x p (A + v)/(x p + c p')` clipped to the interval `[A, A + η] ∩ [0, A + v]`. -/
lemma tvDualIntegrand_eq_clip (hx : 0 < x) (hc : 0 < c) (hp : 0 ≤ p) (hp' : 0 ≤ p') (hη : 0 ≤ η)
    (hv : 0 ≤ v) (hAη : 0 ≤ A + η) (hAv : 0 ≤ A + v)
    (hr : r = max (max A 0) (min (min (A + η) (A + v)) (x * p * (A + v) / (x * p + c * p')))) :
    (A ≤ r ∧ r ≤ A + η ∧ 0 ≤ r ∧ r ≤ A + v) ∧ tvDualIntegrand x c p p' A v η =
      ((x * p : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (r / x)) +
        ((c * p' : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ((A + v - r) / c)) := by
  have hle : max A 0 ≤ min (A + η) (A + v) :=
    max_le (le_min (by linarith) (by linarith)) (le_min hAη hAv)
  have hr1 : max A 0 ≤ r := hr ▸ le_max_left _ _
  have hr2 : r ≤ min (A + η) (A + v) := hr ▸ max_le hle (min_le_left _ _)
  refine ⟨⟨(le_max_left _ _).trans hr1, hr2.trans (min_le_left _ _), (le_max_right _ _).trans hr1,
    hr2.trans (min_le_right _ _)⟩, ?_⟩
  obtain ⟨-, h1, h2, h3⟩ := tv_dual_integrand hx hc hp hp' hη hv hAη hAv
  have ha : 0 ≤ x * p := mul_nonneg hx.le hp
  have hb : 0 ≤ c * p' := mul_nonneg hc.le hp'
  by_cases hc1 : η < v ∧ (A + η) * (c * p') < (v - η) * (x * p)
  · have hab : 0 < x * p + c * p' := by
      rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
      · have ha0 : x * p = 0 := by linarith
        have hb0 : c * p' = 0 := by linarith
        simp [ha0, hb0] at hc1
      · exact h0
    have hcr : A + η ≤ x * p * (A + v) / (x * p + c * p') := by
      rw [le_div_iff₀ hab]
      linarith [hc1.2]
    have hrA : r = A + η := by
      rw [hr, min_eq_left (by linarith [hc1.1] : A + η ≤ A + v), min_eq_left hcr,
        max_eq_right (max_le (by linarith) hAη)]
    rw [h1 hc1, hrA]
    congr 5
    ring
  by_cases hc2 : 0 < A ∧ v * (x * p) < A * (c * p')
  · have hab : 0 < x * p + c * p' := by
      rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
      · have ha0 : x * p = 0 := by linarith
        have hb0 : c * p' = 0 := by linarith
        simp [ha0, hb0] at hc2
      · exact h0
    have hcr : x * p * (A + v) / (x * p + c * p') ≤ A := by
      rw [div_le_iff₀ hab]
      linarith [hc2.2]
    have hrA : r = A := by
      rw [hr, max_eq_left hc2.1.le, max_eq_left ((min_le_right _ _).trans hcr)]
    rw [h2 hc2, hrA, add_sub_cancel_left]
  rw [h3 hc1 hc2]
  rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
  · have ha0 : x * p = 0 := by linarith
    have hb0 : c * p' = 0 := by linarith
    simp [ha0, hb0]
  have h4 : max A 0 ≤ x * p * (A + v) / (x * p + c * p') := by
    rw [le_div_iff₀ h0]
    rcases le_or_gt A 0 with hA | hA
    · rw [max_eq_right hA]
      nlinarith [mul_nonneg ha hAv]
    · rw [max_eq_left hA.le]
      have := not_lt.1 fun h ↦ hc2 ⟨hA, h⟩
      linarith
  have h5 : x * p * (A + v) / (x * p + c * p') ≤ min (A + η) (A + v) := by
    refine le_min ?_ ?_ <;> rw [div_le_iff₀ h0]
    · rcases le_or_gt v η with hvη | hvη
      · nlinarith [mul_nonneg hb hAη]
      · have := not_lt.1 fun h ↦ hc1 ⟨hvη, h⟩
        linarith
    · nlinarith [mul_nonneg hb hAv]
  have hrc : r = x * p * (A + v) / (x * p + c * p') := by
    rw [hr, min_eq_right h5, max_eq_right h4]
  have h6 : p * (A + v) / (x * p + c * p') = r / x := by
    rw [hrc]
    field_simp
  have h7 : p' * (A + v) / (x * p + c * p') = (A + v - r) / c := by
    rw [hrc]
    have h8 := h0.ne'
    rw [div_eq_div_iff h8 hc.ne', sub_mul, div_mul_cancel₀ _ h8]
    ring
  rw [h6, h7]

/-- `a log (r/k) ≤ (a/k) r`. -/
lemma mul_log_ofReal_div_le {a k r : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    ((k * a : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (r / k)) ≤ ((a * r : ℝ) : EReal) := by
  refine (mul_log_le hk (mul_nonneg hk.le ha) hr hk.le fun _ h ↦ absurd h hk.ne').trans ?_
  rw [div_self hk.ne', ENNReal.ofReal_one, ENNReal.log_one, mul_zero, zero_add,
    EReal.coe_le_coe_iff]
  have h : k * a * ((r - k) / k) = a * r - k * a := by
    field_simp
  linarith [mul_nonneg hk.le ha]

/-- An upper bound on `Φ_{x,c}`. -/
lemma tvDualIntegrand_le (hx : 0 < x) (hc : 0 < c) (hp : 0 ≤ p) (hp' : 0 ≤ p') :
    tvDualIntegrand x c p p' A v η ≤ (((p + p') * (A + v) : ℝ) : EReal) := by
  refine iSup₂_le fun g hg ↦ (add_le_add (mul_log_ofReal_div_le hx hp hg.2.1)
    (mul_log_ofReal_div_le hc hp' hg.2.2)).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith [mul_nonneg hp hg.2.2, mul_nonneg hp' hg.2.1]

/-- `Φ_{x,c}` is homogeneous in `(p, p')`. -/
lemma tvDualIntegrand_mul (hx : 0 < x) (hc : 0 < c) (hp : 0 ≤ p) (hp' : 0 ≤ p') (hη : 0 ≤ η)
    (hv : 0 ≤ v) (hAη : 0 ≤ A + η) (hAv : 0 ≤ A + v) {t : ℝ} (ht : 0 ≤ t) :
    tvDualIntegrand x c (p * t) (p' * t) A v η = (t : EReal) * tvDualIntegrand x c p p' A v η := by
  have hmul : ∀ (k d : ℝ) (L : EReal), ((k * (d * t) : ℝ) : EReal) * L =
      (t : EReal) * (((k * d : ℝ) : EReal) * L) := fun k d L ↦ by
    rw [← mul_assoc (t : EReal), ← EReal.coe_mul, mul_left_comm k d t, ← mul_assoc d k t,
      mul_comm d k, mul_comm (k * d) t]
  have hdist : ∀ y z : EReal, (t : EReal) * (y + z) = t * y + t * z :=
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ht) (EReal.coe_ne_top _)
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ :=
    tvDualIntegrand_eq_clip (A := A) (v := v) (η := η) hx hc hp hp' hη hv hAη hAv rfl
  refine le_antisymm (iSup₂_le fun g hg ↦ ?_) ?_
  · rw [hmul, hmul, ← hdist]
    exact mul_le_mul_of_nonneg_left (le_iSup₂ (f := fun g (_ : g ∈ tvDualFeasible A v η) ↦
      ((x * p : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ((A + η * g) / x)) +
        ((c * p' : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ((v - η * g) / c))) g hg)
      (EReal.coe_nonneg.2 ht)
  · rw [h5, hdist, ← hmul, ← hmul]
    exact le_tvDualIntegrand h1 h2 h3 (sub_nonneg.2 h4) (by ring)

/-- Concavity of `r ↦ a log (r/k)` in `EReal`, for `a ≥ 0`. -/
lemma mul_log_ofReal_mix_le {a k r r' α β : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hr' : 0 ≤ r') (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    (α : EReal) * ((a : EReal) * ENNReal.log (ENNReal.ofReal (r / k))) +
        (β : EReal) * ((a : EReal) * ENNReal.log (ENNReal.ofReal (r' / k))) ≤
      (a : EReal) * ENNReal.log (ENNReal.ofReal ((α * r + β * r') / k)) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  rcases hα.eq_or_lt with rfl | hα
  · obtain rfl : β = 1 := by linarith
    simp
  rcases hβ.eq_or_lt with rfl | hβ
  · obtain rfl : α = 1 := by linarith
    simp
  rcases hr.eq_or_lt with rfl | hr
  · rw [mul_log_ofReal_zero_div ha, EReal.coe_mul_bot_of_pos hα, EReal.bot_add]
    exact bot_le
  rcases hr'.eq_or_lt with rfl | hr'
  · rw [mul_log_ofReal_zero_div ha, EReal.coe_mul_bot_of_pos hβ, EReal.add_bot]
    exact bot_le
  have hm : 0 < α * r + β * r' := by positivity
  rw [mul_log_ofReal_div hk hr, mul_log_ofReal_div hk hr', mul_log_ofReal_div hk hm,
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have h := mul_le_mul_of_nonneg_left (strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.2 (div_pos hr hk)) (Set.mem_Ioi.2 (div_pos hr' hk)) hα.le hβ.le hαβ) ha.le
  simp only [smul_eq_mul] at h
  have h2 : (α * r + β * r') / k = α * (r / k) + β * (r' / k) := by ring
  rw [h2]
  linarith

/-- [INC-P013, proof of Theorem `thm:tv-dual`, Step 1] `Φ_{x,c}` is jointly concave in
`(A, v, η)`: the mixture of two maximisers is feasible. -/
lemma tvDualIntegrand_mix_le (hx : 0 < x) (hc : 0 < c) (hp : 0 ≤ p) (hp' : 0 ≤ p')
    {A' v' η' α β : ℝ} (hη : 0 ≤ η) (hv : 0 ≤ v) (hAη : 0 ≤ A + η) (hAv : 0 ≤ A + v)
    (hη' : 0 ≤ η') (hv' : 0 ≤ v') (hAη' : 0 ≤ A' + η') (hAv' : 0 ≤ A' + v')
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    (α : EReal) * tvDualIntegrand x c p p' A v η + (β : EReal) * tvDualIntegrand x c p p' A' v' η' ≤
      tvDualIntegrand x c p p' (α * A + β * A') (α * v + β * v') (α * η + β * η') := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ :=
    tvDualIntegrand_eq_clip (A := A) (v := v) (η := η) hx hc hp hp' hη hv hAη hAv rfl
  obtain ⟨⟨h1', h2', h3', h4'⟩, h5'⟩ :=
    tvDualIntegrand_eq_clip (A := A') (v := v') (η := η') hx hc hp hp' hη' hv' hAη' hAv' rfl
  set r := max (max A 0) (min (min (A + η) (A + v)) (x * p * (A + v) / (x * p + c * p')))
  set r' := max (max A' 0) (min (min (A' + η') (A' + v')) (x * p * (A' + v') / (x * p + c * p')))
  rw [h5, h5', EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hα) (EReal.coe_ne_top _),
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hβ) (EReal.coe_ne_top _),
    add_add_add_comm]
  refine (add_le_add
    (mul_log_ofReal_mix_le hx (mul_nonneg hx.le hp) h3 h3' hα hβ hαβ)
    (mul_log_ofReal_mix_le hc (mul_nonneg hc.le hp') (sub_nonneg.2 h4) (sub_nonneg.2 h4')
      hα hβ hαβ)).trans (le_tvDualIntegrand ?_ ?_ (by positivity) ?_ (by ring))
  · exact add_le_add (mul_le_mul_of_nonneg_left h1 hα) (mul_le_mul_of_nonneg_left h1' hβ)
  · linarith [mul_le_mul_of_nonneg_left h2 hα, mul_le_mul_of_nonneg_left h2' hβ]
  · exact add_nonneg (mul_nonneg hα (sub_nonneg.2 h4)) (mul_nonneg hβ (sub_nonneg.2 h4'))

end Integrand

/-! ### The polytope -/

section Polytope

variable {l μ x c : ℝ} {z : ℝ × ℝ × ℝ}

/-- On `[0, 1]`, the parameters `(A(y), v, η)` of a point of the polytope satisfy the conditions of
`tv_dual_integrand`, and `A(y) + v` is bounded. -/
lemma tvDualPolytope_bounds (hl : 0 ≤ l) (hμ1 : μ ≤ 1) (hz : z ∈ tvDualPolytope l μ x c) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ((x + c - z.2.2 - z.2.1 * l) - z.1 * (y - μ)) + z.2.1 ∧
      0 ≤ ((x + c - z.2.2 - z.2.1 * l) - z.1 * (y - μ)) + z.2.2 ∧
      ((x + c - z.2.2 - z.2.1 * l) - z.1 * (y - μ)) + z.2.2 ≤ x + c + z.1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hz
  have h6 := mul_le_mul_of_nonneg_left hy.2 h1
  have h7 := mul_nonneg h1 hy.1
  have h8 := mul_le_mul_of_nonneg_left hμ1 h1
  have h9 := mul_nonneg h2 hl
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- [INC-P013, proof of Theorem `thm:tv-dual`, Step 2] The polytope `𝒟_{x,c}(μ)` is compact. -/
lemma isCompact_tvDualPolytope (hl : l ∈ Set.Ioo (0 : ℝ) 1) (hμ1 : μ < 1) :
    IsCompact (tvDualPolytope l μ x c) := by
  have hμ' : 0 < 1 - μ := sub_pos.2 hμ1
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ℝ × ℝ × ℝ))
    (b := ((x + c) / (1 - μ), (x + c) / l, (x + c) / l + (x + c)))) ?_ fun z hz ↦ ?_
  · simp only [tvDualPolytope, Set.ofPred_and]
    refine .inter (isClosed_le (by fun_prop) (by fun_prop)) (.inter ?_ (.inter ?_ (.inter ?_ ?_)))
    all_goals exact isClosed_le (by fun_prop) (by fun_prop)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hz
    have h6 := mul_nonneg h2 hl.1.le
    have h7 := mul_nonneg h1 hμ'.le
    have h8 : z.2.1 ≤ (x + c) / l := by
      rw [le_div_iff₀ hl.1]
      linarith
    refine ⟨⟨h1, h2, h3⟩, ?_, h8, ?_⟩
    · change z.1 ≤ (x + c) / (1 - μ)
      rw [le_div_iff₀ hμ']
      linarith
    · change z.2.2 ≤ (x + c) / l + (x + c)
      linarith

end Polytope

/-! ### The objective -/

section Objective

variable {l μ x c : ℝ} {P P' : ProbabilityMeasure ℝ} {z z' : ℝ × ℝ × ℝ}

/-- The clipped formula for `Φ_{x,c}` is measurable in `y`. -/
lemma measurable_clip {q q' A : ℝ → ℝ} (hq : Measurable q) (hq' : Measurable q')
    (hA : Measurable A) (x c v η : ℝ) : Measurable fun y ↦
      ((x * q y : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal
          (max (max (A y) 0) (min (min (A y + η) (A y + v))
            (x * q y * (A y + v) / (x * q y + c * q' y))) / x)) +
        ((c * q' y : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal
          ((A y + v - max (max (A y) 0) (min (min (A y + η) (A y + v))
            (x * q y * (A y + v) / (x * q y + c * q' y)))) / c)) := by
  fun_prop

/-- `y ↦ Φ_{x,c}(p(y), p'(y); A(y), v, η)` is measurable. -/
lemma aemeasurable_tvDualIntegrand {τ : Measure ℝ} {q q' : ℝ → ℝ} (hx : 0 < x) (hc : 0 < c)
    (hl : 0 ≤ l) (hμ1 : μ ≤ 1) (hz : z ∈ tvDualPolytope l μ x c) (hq : Measurable q)
    (hq' : Measurable q') (hq0 : ∀ y, 0 ≤ q y) (hq0' : ∀ y, 0 ≤ q' y)
    (hτ : ∀ᵐ y ∂τ, y ∈ Set.Icc (0 : ℝ) 1) :
    AEMeasurable (fun y ↦ tvDualIntegrand x c (q y) (q' y)
      ((x + c - z.2.2 - z.2.1 * l) - z.1 * (y - μ)) z.2.2 z.2.1) τ :=
  ⟨_, measurable_clip hq hq' (A := fun y ↦ (x + c - z.2.2 - z.2.1 * l) - z.1 * (y - μ))
    (by fun_prop) x c z.2.2 z.2.1, hτ.mono fun y hy ↦ by
      obtain ⟨h1, h2, -⟩ := tvDualPolytope_bounds hl hμ1 hz hy
      exact (tvDualIntegrand_eq_clip hx hc (hq0 y) (hq0' y) hz.2.1 hz.2.2.1 h1 h2 rfl).2⟩

/-- [INC-P013, Theorem `thm:tv-dual`(b)] `G` does not depend on the dominating measure. -/
lemma tvDualObjective_eq_of_ac (hx : 0 < x) (hc : 0 < c) (hl : 0 ≤ l) (hμ1 : μ ≤ 1)
    (hz : z ∈ tvDualPolytope l μ x c) {σ : Measure ℝ} [SigmaFinite σ] (hPσ : (P : Measure ℝ) ≪ σ)
    (hP'σ : (P' : Measure ℝ) ≪ σ) :
    tvDualObjective l μ x c P P' σ z =
      tvDualObjective l μ x c P P' ((P : Measure ℝ) + (P' : Measure ℝ)) z := by
  set τ : Measure ℝ := (P : Measure ℝ) + (P' : Measure ℝ) with hτ
  have hτσ : τ ≪ σ := Measure.AbsolutelyContinuous.add_left hPσ hP'σ
  have hPτ : (P : Measure ℝ) ≪ τ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hP'τ : (P' : Measure ℝ) ≪ τ :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  set F : ℝ → EReal := fun y ↦ tvDualIntegrand x c ((P : Measure ℝ).rnDeriv τ y).toReal
    ((P' : Measure ℝ).rnDeriv τ y).toReal ((x + c - z.2.2 - z.2.1 * l) - z.1 * (y - μ)) z.2.2 z.2.1
    with hF
  have hFm : AEMeasurable F (σ.restrict (Set.Icc 0 1)) :=
    aemeasurable_tvDualIntegrand hx hc hl hμ1 hz (by fun_prop) (by fun_prop)
      (fun y ↦ ENNReal.toReal_nonneg) (fun y ↦ ENNReal.toReal_nonneg)
      (ae_restrict_mem measurableSet_Icc)
  have hint : ∀ᵐ y ∂σ.restrict (Set.Icc 0 1),
      tvDualIntegrand x c ((P : Measure ℝ).rnDeriv σ y).toReal ((P' : Measure ℝ).rnDeriv σ y).toReal
        ((x + c - z.2.2 - z.2.1 * l) - z.1 * (y - μ)) z.2.2 z.2.1 =
          (τ.rnDeriv σ y : EReal) * F y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (τ.rnDeriv_ne_top σ),
      ae_restrict_of_ae (Measure.rnDeriv_mul_rnDeriv (κ := σ) hPτ),
      ae_restrict_of_ae (Measure.rnDeriv_mul_rnDeriv (κ := σ) hP'τ)] with y hy hfin h1 h2
    obtain ⟨h3, h4, -⟩ := tvDualPolytope_bounds hl hμ1 hz hy
    rw [← h1, ← h2, Pi.mul_apply, Pi.mul_apply, ENNReal.toReal_mul, ENNReal.toReal_mul,
      tvDualIntegrand_mul hx hc ENNReal.toReal_nonneg ENNReal.toReal_nonneg hz.2.1 hz.2.2.1 h3 h4
        ENNReal.toReal_nonneg, EReal.coe_ennreal_toReal hfin]
  have hdens (g : ℝ → ℝ≥0∞) (hg : AEMeasurable g (σ.restrict (Set.Icc 0 1))) :
      ∫⁻ y in Set.Icc 0 1, τ.rnDeriv σ y * g y ∂σ = ∫⁻ y in Set.Icc 0 1, g y ∂τ := by
    rw [← Measure.withDensity_rnDeriv_eq τ σ hτσ, restrict_withDensity measurableSet_Icc,
      lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) hg,
      Measure.withDensity_rnDeriv_eq τ σ hτσ]
    rfl
  rw [tvDualObjective, eintegral_congr_ae hint, tvDualObjective, ← hF]
  simp only [eintegral, ← mul_neg, EReal.toENNReal_mul (EReal.coe_ennreal_nonneg _),
    EReal.toENNReal_coe]
  rw [hdens (fun y ↦ (F y).toENNReal) hFm.ereal_toENNReal,
    hdens (fun y ↦ (-F y).toENNReal) hFm.neg.ereal_toENNReal]

/-- The integrand of `G` is bounded above when `P, P' ≤ σ`. -/
lemma ae_tvDualIntegrand_le (hx : 0 < x) (hc : 0 < c) (hl : 0 ≤ l) (hμ1 : μ ≤ 1)
    (hz : z ∈ tvDualPolytope l μ x c) {σ : Measure ℝ} [IsFiniteMeasure σ]
    (hPσ : (P : Measure ℝ) ≤ σ) (hP'σ : (P' : Measure ℝ) ≤ σ) : ∀ᵐ y ∂σ.restrict (Set.Icc 0 1),
      tvDualIntegrand x c ((P : Measure ℝ).rnDeriv σ y).toReal ((P' : Measure ℝ).rnDeriv σ y).toReal
        ((x + c - z.2.2 - z.2.1 * l) - z.1 * (y - μ)) z.2.2 z.2.1 ≤
          ((2 * (x + c + z.1) : ℝ) : EReal) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Measure.rnDeriv_le_one_of_le hPσ),
    ae_restrict_of_ae (Measure.rnDeriv_le_one_of_le hP'σ)] with y hy h1 h2
  obtain ⟨h3, h4, h5⟩ := tvDualPolytope_bounds hl hμ1 hz hy
  have h6 : ((P : Measure ℝ).rnDeriv σ y).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
  have h7 : ((P' : Measure ℝ).rnDeriv σ y).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h2)
  refine (tvDualIntegrand_le hx hc ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans
    (EReal.coe_le_coe_iff.2 (mul_le_mul (by linarith) h5 h4 zero_le_two))

/-- [INC-P013, Theorem `thm:tv-dual`(b)] `G` is concave on the polytope. -/
lemma add_tvDualObjective_le (hx : 0 < x) (hc : 0 < c) (hl : 0 ≤ l) (hμ1 : μ ≤ 1)
    (hz : z ∈ tvDualPolytope l μ x c) (hz' : z' ∈ tvDualPolytope l μ x c) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hαβ : α + β = 1) :
    (α : EReal) * tvDualObjective l μ x c P P' ((P : Measure ℝ) + (P' : Measure ℝ)) z +
        (β : EReal) * tvDualObjective l μ x c P P' ((P : Measure ℝ) + (P' : Measure ℝ)) z' ≤
      tvDualObjective l μ x c P P' ((P : Measure ℝ) + (P' : Measure ℝ)) (α • z + β • z') := by
  set σ : Measure ℝ := (P : Measure ℝ) + (P' : Measure ℝ) with hσ
  have hPσ : (P : Measure ℝ) ≤ σ := Measure.le_add_right le_rfl
  have hP'σ : (P' : Measure ℝ) ≤ σ := Measure.le_add_left le_rfl
  set F : ℝ × ℝ × ℝ → ℝ → EReal := fun z y ↦ tvDualIntegrand x c
    ((P : Measure ℝ).rnDeriv σ y).toReal ((P' : Measure ℝ).rnDeriv σ y).toReal
    ((x + c - z.2.2 - z.2.1 * l) - z.1 * (y - μ)) z.2.2 z.2.1 with hF
  have hm : ∀ w ∈ tvDualPolytope l μ x c, AEMeasurable (F w) (σ.restrict (Set.Icc 0 1)) :=
    fun w hw ↦ aemeasurable_tvDualIntegrand hx hc hl hμ1 hw (by fun_prop) (by fun_prop)
      (fun y ↦ ENNReal.toReal_nonneg) (fun y ↦ ENNReal.toReal_nonneg)
      (ae_restrict_mem measurableSet_Icc)
  have hb : ∀ w ∈ tvDualPolytope l μ x c, ∀ t : ℝ, 0 ≤ t →
      ∀ᵐ y ∂σ.restrict (Set.Icc 0 1),
        (t : EReal) * F w y ≤ ((t * (2 * (x + c + w.1)) : ℝ) : EReal) :=
    fun w hw t ht ↦ (ae_tvDualIntegrand_le hx hc hl hμ1 hw hPσ hP'σ).mono fun y hy ↦ by
      rw [EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left hy (EReal.coe_nonneg.2 ht)
  change (α : EReal) * ∫ᵉ y in Set.Icc 0 1, F z y ∂σ +
    (β : EReal) * ∫ᵉ y in Set.Icc 0 1, F z' y ∂σ ≤
    ∫ᵉ y in Set.Icc 0 1, F (α • z + β • z') y ∂σ
  rw [← eintegral_real_const_mul_of_nonneg hα, ← eintegral_real_const_mul_of_nonneg hβ,
    ← eintegral_add ((hm z hz).const_mul _) ((hm z' hz').const_mul _)
      (eintegrable_of_le (hb z' hz' β hβ) (EReal.coe_ne_top _))
      (.inr (eintegral_lt_top_of_le (hb z' hz' β hβ) (EReal.coe_ne_top _)).ne)
      (.inl (eintegral_lt_top_of_le (hb z hz α hα) (EReal.coe_ne_top _)).ne)]
  refine eintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun y hy ↦ ?_)
  obtain ⟨h1, h2, -⟩ := tvDualPolytope_bounds hl hμ1 hz hy
  obtain ⟨h1', h2', -⟩ := tvDualPolytope_bounds hl hμ1 hz' hy
  refine (tvDualIntegrand_mix_le hx hc ENNReal.toReal_nonneg ENNReal.toReal_nonneg hz.2.1 hz.2.2.1
    h1 h2 hz'.2.1 hz'.2.2.1 h1' h2' hα hβ hαβ).trans_eq ?_
  simp only [hF, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  congr 1
  linear_combination (x + c) * hαβ

end Objective

end Incognita.P013
