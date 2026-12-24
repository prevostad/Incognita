/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.TvDualObjective
public import Incognita.P013.TvMultipliers
public import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-! # P013: weak duality for the programme of total variation

[INC-P013, Theorem `thm:tv-dual`(b)]. The compactness of the polytope, the concavity of `G` and its
independence of the dominating measure are in `Incognita/P013/TvDualObjective.lean`; this file
proves that `G` is at most the programme, and prepares the converse.

* **Weak duality** (`tvDualObjective_le_unitProgramme`), as in the paper: `log t ≤ t - 1` bounds
  `Φ_{x,c}` by the Lagrangian of the densities of an alternative pair, with respect to a measure
  that dominates the four laws, so that no Lebesgue decomposition is needed.
* **Pointwise lemmas for the attainment** (`Incognita/P013/TvDualAttained.lean`). As in the
  paper, `(A, v)` is increased by `ζ > 0`; the weights `(x p, c p')` are increased by `ζ` too, so
  that the minimisers `q, q'` of the Lagrangian are bounded below as well as above, as
  `exists_tvDual_multipliers` asks (`clip_first_order`, `lagrangian_le_tvDualIntegrand`). The
  clipped formula for `Φ_{x,c}` is continuous in `ζ` (`continuous_clip`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

/-! ### Weak duality -/

section Pointwise

variable {x c p p' q q' A v η : ℝ}

/-- `a log (r/k)`, `a = k p`, is at most `k p log (p/q) - k p + r q`. -/
lemma mul_log_ofReal_div_le_add {k r : ℝ} (hk : 0 < k) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : 0 < p → 0 < q) : ((k * p : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (r / k)) ≤
      ((k * (p * (Real.log p - Real.log q)) - k * p + r * q : ℝ) : EReal) := by
  rcases hp.eq_or_lt with rfl | hp
  · rw [mul_zero, EReal.coe_zero, zero_mul]
    exact EReal.coe_nonneg.2 (by linarith [mul_nonneg hr hq])
  have hq := h hp
  have hr₀ : 0 < k * p / q := by positivity
  refine (mul_log_le hk (by positivity) hr hr₀.le fun _ h ↦ absurd h hr₀.ne').trans_eq ?_
  rw [mul_log_ofReal_div hk hr₀, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  have h1 : k * p / q / k = p / q := by field_simp
  have h2 : k * p * ((r - k * p / q) / (k * p / q)) = r * q - k * p := by field_simp
  rw [h1, h2, Real.log_div hp.ne' hq.ne']
  ring

/-- [INC-P013, proof of Theorem `thm:tv-dual`, Step 2] `Φ_{x,c}` is at most the Lagrangian of any
densities `q, q'`. -/
lemma tvDualIntegrand_le_lagrangian (hx : 0 < x) (hc : 0 < c) (hp : 0 ≤ p) (hp' : 0 ≤ p')
    (hq : 0 ≤ q) (hq' : 0 ≤ q') (h : 0 < p → 0 < q) (h' : 0 < p' → 0 < q') (hη : 0 ≤ η) :
    tvDualIntegrand x c p p' A v η ≤
      ((x * (p * (Real.log p - Real.log q)) + c * (p' * (Real.log p' - Real.log q')) +
        (A * q + v * q' + η * max (q - q') 0) - (x * p + c * p') : ℝ) : EReal) := by
  refine iSup₂_le fun g hg ↦ (add_le_add (mul_log_ofReal_div_le_add hx hp hq hg.2.1 h)
    (mul_log_ofReal_div_le_add hc hp' hq' hg.2.2 h')).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have h1 : g * (q - q') ≤ max (q - q') 0 := by
    rcases le_total (q - q') 0 with h0 | h0
    · exact (mul_nonpos_of_nonneg_of_nonpos hg.1.1 h0).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left h0 hg.1.2).trans (le_max_left _ _)
  linarith [mul_le_mul_of_nonneg_left h1 hη]

end Pointwise

/-- The integral of `(q - q')_+` is at most the total variation distance of the laws with densities
`q` and `q'`. -/
lemma integral_max_rnDeriv_sub_le {Q Q' : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws)
    (hQ' : Q' ∈ unitIntervalLaws) {σ : Measure ℝ} [IsFiniteMeasure σ] (hQσ : (Q : Measure ℝ) ≪ σ)
    (hQ'σ : (Q' : Measure ℝ) ≪ σ) :
    ∫ y, max (((Q : Measure ℝ).rnDeriv σ y).toReal - ((Q' : Measure ℝ).rnDeriv σ y).toReal) 0 ∂σ ≤
      unitIpm unitTvClass Q Q' := by
  set s : Set ℝ :=
    {y | ((Q' : Measure ℝ).rnDeriv σ y).toReal < ((Q : Measure ℝ).rnDeriv σ y).toReal} with hs
  have hsm : MeasurableSet s := measurableSet_lt (by fun_prop) (by fun_prop)
  have hmax : ∀ y, max (((Q : Measure ℝ).rnDeriv σ y).toReal -
      ((Q' : Measure ℝ).rnDeriv σ y).toReal) 0 = s.indicator (fun y ↦
        ((Q : Measure ℝ).rnDeriv σ y).toReal - ((Q' : Measure ℝ).rnDeriv σ y).toReal) y := by
    intro y
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy, max_eq_left (sub_nonneg.2 (le_of_lt hy))]
    · rw [Set.indicator_of_notMem hy, max_eq_right (sub_nonpos.2 (not_lt.1 hy))]
  have hf : s.indicator (1 : ℝ → ℝ) ∈ unitTvClass :=
    ⟨measurable_one.indicator hsm, fun y _ ↦ by by_cases hy : y ∈ s <;> simp [hy]⟩
  have h := (le_abs_self _).trans (abs_integral_sub_le_unitIpm subset_rfl hQ hQ' hf)
  rw [integral_indicator_one hsm, integral_indicator_one hsm,
    ← Measure.setIntegral_toReal_rnDeriv hQσ, ← Measure.setIntegral_toReal_rnDeriv hQ'σ,
    ← integral_sub Measure.integrable_toReal_rnDeriv.integrableOn
      Measure.integrable_toReal_rnDeriv.integrableOn] at h
  simp only [hmax]
  rwa [integral_indicator hsm]

/-- The integral of an affine function against the density of a law on `[0, 1]`. -/
lemma integral_affine_mul_rnDeriv {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws)
    {σ : Measure ℝ} [SigmaFinite σ] (hQσ : (Q : Measure ℝ) ≪ σ) (u lam μ : ℝ) :
    Integrable (fun y ↦ (u - lam * (y - μ)) * ((Q : Measure ℝ).rnDeriv σ y).toReal) σ ∧
      ∫ y, (u - lam * (y - μ)) * ((Q : Measure ℝ).rnDeriv σ y).toReal ∂σ =
        u - lam * ((Q : Measure ℝ)[id] - μ) := by
  have hid : Integrable (fun y : ℝ ↦ y) (Q : Measure ℝ) :=
    .of_mem_Icc 0 1 measurable_id.aemeasurable (mem_unitIntervalLaws_iff.1 hQ)
  have hd : Integrable (fun y ↦ lam * (y - μ)) (Q : Measure ℝ) :=
    (hid.sub (integrable_const μ)).const_mul lam
  simp only [mul_comm _ ((Q : Measure ℝ).rnDeriv σ _).toReal]
  rw [integrable_toReal_rnDeriv_mul_iff hQσ, integral_toReal_rnDeriv_mul hQσ]
  refine ⟨(integrable_const u).sub hd, ?_⟩
  rw [integral_sub (integrable_const u) hd, integral_const_mul,
    integral_sub hid (integrable_const μ)]
  simp

section Duality

variable {l μ x c : ℝ} {P P' : ProbabilityMeasure ℝ} {z : ℝ × ℝ × ℝ}

/-- [INC-P013, proof of Theorem `thm:tv-dual`, Step 2] **Weak duality**: `G` is at most the
programme on the polytope. -/
lemma tvDualObjective_le_unitProgramme (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    (hμ1 : μ ≤ 1) (hl : 0 ≤ l) (hx : 0 < x) (hc : 0 < c) (hz : z ∈ tvDualPolytope l μ x c) :
    tvDualObjective l μ x c P P' ((P : Measure ℝ) + (P' : Measure ℝ)) z ≤
      ((unitProgramme unitTvClass l P P' μ x c : ℝ≥0∞) : EReal) := by
  refine ((le_max_right _ _).trans_eq EReal.coe_toENNReal_eq_max.symm).trans
    (EReal.coe_ennreal_le_coe_ennreal_iff.2 (le_iInf₂ fun w hw ↦ ?_))
  obtain ⟨Q, Q'⟩ := w
  obtain ⟨hQ, hQ', hm, hd⟩ := hw
  dsimp only at hQ hQ' hm hd ⊢
  by_cases hK : klDiv (P : Measure ℝ) Q = ∞
  · rw [hK, ENNReal.mul_top (ENNReal.ofReal_pos.2 hx).ne', top_add]
    exact le_top
  by_cases hK' : klDiv (P' : Measure ℝ) Q' = ∞
  · rw [hK', ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', add_top]
    exact le_top
  -- a measure that dominates the four laws
  set σ : Measure ℝ := (P : Measure ℝ) + (P' : Measure ℝ) + ((Q : Measure ℝ) + (Q' : Measure ℝ))
    with hσdef
  have hPσ : (P : Measure ℝ) ≪ σ := Measure.absolutelyContinuous_of_le
    (Measure.le_add_right (Measure.le_add_right le_rfl))
  have hP'σ : (P' : Measure ℝ) ≪ σ := Measure.absolutelyContinuous_of_le
    (Measure.le_add_right (Measure.le_add_left le_rfl))
  have hQσ : (Q : Measure ℝ) ≪ σ := Measure.absolutelyContinuous_of_le
    (Measure.le_add_left (Measure.le_add_right le_rfl))
  have hQ'σ : (Q' : Measure ℝ) ≪ σ := Measure.absolutelyContinuous_of_le
    (Measure.le_add_left (Measure.le_add_left le_rfl))
  have hσ : ∀ᵐ y ∂σ, y ∈ Set.Icc (0 : ℝ) 1 := ae_add_measure_iff.2
    ⟨ae_add_measure_iff.2 ⟨mem_unitIntervalLaws_iff.1 hP, mem_unitIntervalLaws_iff.1 hP'⟩,
      ae_add_measure_iff.2 ⟨mem_unitIntervalLaws_iff.1 hQ, mem_unitIntervalLaws_iff.1 hQ'⟩⟩
  have hσfin : IsFiniteMeasure σ := by
    rw [hσdef]
    infer_instance
  clear_value σ
  obtain ⟨hi, he⟩ := integrable_and_integral_mul_log_sub_log hQσ hK
  obtain ⟨hi', he'⟩ := integrable_and_integral_mul_log_sub_log hQ'σ hK'
  have hd1 := (integral_max_rnDeriv_sub_le hQ hQ' hQσ hQ'σ).trans hd
  have hone : ∀ R : ProbabilityMeasure ℝ, (R : Measure ℝ) ≪ σ →
      ∫ y, ((R : Measure ℝ).rnDeriv σ y).toReal ∂σ = 1 := fun R hR ↦ by
    rw [Measure.integral_toReal_rnDeriv hR, probReal_univ]
  have hint : ∀ R : ProbabilityMeasure ℝ,
      Integrable (fun y ↦ ((R : Measure ℝ).rnDeriv σ y).toReal) σ := fun R ↦
    Measure.integrable_toReal_rnDeriv
  -- the moment of `Q`
  set u := x + c - z.2.2 - z.2.1 * l with hu
  obtain ⟨hAi, hAe⟩ := integral_affine_mul_rnDeriv hQ hQσ u z.1 μ
  replace hAe : ∫ y, (u - z.1 * (y - μ)) * ((Q : Measure ℝ).rnDeriv σ y).toReal ∂σ ≤ u := by
    rw [hAe]
    linarith [mul_nonneg hz.1 (sub_nonneg.2 hm)]
  have hmax : Integrable (fun y ↦ max (((Q : Measure ℝ).rnDeriv σ y).toReal -
      ((Q' : Measure ℝ).rnDeriv σ y).toReal) 0) σ := ((hint Q).sub (hint Q')).pos_part
  have hI1 := (hi.const_mul x).add (hi'.const_mul c)
  have hI2 := (hAi.add ((hint Q').const_mul z.2.2)).add (hmax.const_mul z.2.1)
  have hI3 := ((hint P).const_mul x).add ((hint P').const_mul c)
  have hHe := integral_sub (hI1.add hI2) hI3
  rw [integral_add' hI1 hI2, integral_add' (hi.const_mul x) (hi'.const_mul c),
    integral_add' (hAi.add ((hint Q').const_mul z.2.2)) (hmax.const_mul z.2.1),
    integral_add' hAi ((hint Q').const_mul z.2.2),
    integral_add' ((hint P).const_mul x) ((hint P').const_mul c)] at hHe
  simp only [integral_const_mul] at hHe
  rw [he, he', hone P hPσ, hone P' hP'σ, hone Q' hQ'σ] at hHe
  -- the pointwise bound, integrated
  have hle : tvDualObjective l μ x c P P' ((P : Measure ℝ) + (P' : Measure ℝ)) z ≤
      ((x * (klDiv (P : Measure ℝ) Q).toReal + c * (klDiv (P' : Measure ℝ) Q').toReal : ℝ) :
        EReal) := by
    rw [← tvDualObjective_eq_of_ac hx hc hl hμ1 hz hPσ hP'σ, tvDualObjective,
      Measure.restrict_eq_self_of_ae_mem hσ]
    refine (eintegral_mono_ae ?_).trans ((eintegral_eq_integral ((hI1.add hI2).sub hI3)).trans_le
      (EReal.coe_le_coe_iff.2 (hHe.trans_le ?_)))
    · filter_upwards [Measure.ae_toReal_rnDeriv_eq_zero_imp (κ := σ) (klDiv_ne_top_iff.1 hK).1,
        Measure.ae_toReal_rnDeriv_eq_zero_imp (κ := σ) (klDiv_ne_top_iff.1 hK').1] with y h h'
      exact tvDualIntegrand_le_lagrangian hx hc ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        (fun hp ↦ ENNReal.toReal_nonneg.lt_of_ne fun h0 ↦ hp.ne' (h h0.symm))
        (fun hp ↦ ENNReal.toReal_nonneg.lt_of_ne fun h0 ↦ hp.ne' (h' h0.symm)) hz.2.1
    · linarith [mul_le_mul_of_nonneg_left hd1 hz.2.1]
  refine (EReal.toENNReal_le_toENNReal hle).trans_eq ?_
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hx.le,
    ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal hK, ENNReal.ofReal_toReal hK']

end Duality

/-! ### The perturbed problem, pointwise -/

section Perturbed

variable {x c p p' A v η : ℝ}

/-- [INC-P013, proof of Theorem `thm:tv-dual`, Step 4] First-order conditions at the clipped
critical point `r`, `s = A + v - r`, for positive weights `a, b`: `q = a/r` and `q' = b/s` minimise
the Lagrangian. The bounds from below are quantitative. -/
lemma clip_first_order {a b r ζ κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hη : 0 ≤ η) (hζ : 0 < ζ)
    (hζv : ζ ≤ v) (hζη : ζ ≤ A + η) (hζA : ζ ≤ A + v) (hκ : 0 < κ) (hκa : κ * (a + b) ≤ a)
    (hκb : κ * (a + b) ≤ b)
    (hr : r = max (max A 0) (min (min (A + η) (A + v)) (a * (A + v) / (a + b)))) :
    κ * ζ ≤ r ∧ κ * ζ ≤ A + v - r ∧
      A * (a / r) + v * (b / (A + v - r)) + η * max (a / r - b / (A + v - r)) 0 = a + b := by
  have hab : 0 < a + b := add_pos ha hb
  have hAv : 0 < A + v := hζ.trans_le hζA
  have hκ1 : κ ≤ 1 := by
    by_contra! h
    nlinarith
  have hκζ : κ * ζ ≤ ζ := mul_le_of_le_one_left hζ.le hκ1
  have hcr : κ * ζ ≤ a * (A + v) / (a + b) := by
    rw [le_div_iff₀ hab]
    calc κ * ζ * (a + b) = κ * (a + b) * ζ := by ring
      _ ≤ a * (A + v) := mul_le_mul hκa hζA hζ.le ha.le
  have hcr' : a * (A + v) / (a + b) ≤ A + v - κ * ζ := by
    rw [div_le_iff₀ hab]
    have h : κ * (a + b) * ζ ≤ b * (A + v) := mul_le_mul hκb hζA hζ.le hb.le
    linarith
  have h1 : κ * ζ ≤ r := by
    rw [hr]
    exact (le_min (le_min (hκζ.trans hζη) (hκζ.trans hζA)) hcr).trans (le_max_right _ _)
  have h2 : r ≤ A + v - κ * ζ := by
    rw [hr]
    exact max_le (max_le (by linarith) (by linarith)) ((min_le_right _ _).trans hcr')
  have hr0 : 0 < r := (mul_pos hκ hζ).trans_le h1
  have hs0 : 0 < A + v - r := by linarith [mul_pos hκ hζ]
  refine ⟨h1, by linarith, ?_⟩
  have key : ∀ {k : ℝ}, A * (a / r) + v * (b / (A + v - r)) + k = a + b ↔
      k = (r - A) * (a / r - b / (A + v - r)) := by
    intro k
    have h3 : r * (a / r) = a := mul_div_cancel₀ _ hr0.ne'
    have h4 : (A + v - r) * (b / (A + v - r)) = b := mul_div_cancel₀ _ hs0.ne'
    constructor <;> intro h <;> linarith
  rw [key]
  rcases le_or_gt (a * (A + v) / (a + b)) (max A 0) with h3 | h3
  · -- the critical point is below the interval
    have hA : 0 < A := by
      by_contra! h
      rw [max_eq_right h] at h3
      linarith [mul_pos hκ hζ]
    rw [max_eq_left hA.le] at h3
    have hrA : r = A := by
      rw [hr, max_eq_left hA.le, max_eq_left ((min_le_right _ _).trans h3)]
    have hs : A + v - r = v := by linarith
    have h4 : a / r ≤ b / (A + v - r) := by
      rw [hs, hrA, div_le_div_iff₀ hA (hζ.trans_le hζv)]
      rw [div_le_iff₀ hab] at h3
      linarith
    rw [max_eq_right (sub_nonpos.2 h4), hrA]
    ring
  rcases le_or_gt (a * (A + v) / (a + b)) (min (A + η) (A + v)) with h4 | h4
  · -- the critical point is in the interval
    have hrc : r = a * (A + v) / (a + b) := by rw [hr, min_eq_right h4, max_eq_right h3.le]
    have hs : A + v - r = b * (A + v) / (a + b) := by
      rw [hrc]
      field_simp
      ring
    have h5 : a / r - b / (A + v - r) = 0 := by
      rw [hs, hrc]
      field_simp
      ring
    rw [h5]
    simp
  · -- the critical point is above the interval
    have h5 : A + η < a * (A + v) / (a + b) := by
      rcases min_lt_iff.1 h4 with h | h
      · exact h
      · linarith [mul_pos hκ hζ]
    have h6 : A + η ≤ A + v := by linarith [mul_pos hκ hζ]
    have hrA : r = A + η := by
      rw [hr, min_eq_left h4.le, min_eq_left h6,
        max_eq_right (max_le (by linarith) (hζ.le.trans hζη))]
    have h7 : b / (A + v - r) ≤ a / r := by
      rw [div_le_div_iff₀ hs0 hr0, hrA]
      rw [lt_div_iff₀ hab] at h5
      linarith
    rw [max_eq_left (sub_nonneg.2 h7), hrA]
    ring

/-- [INC-P013, proof of Theorem `thm:tv-dual`, Step 4] At the densities `q = a/r`, `q' = b/s` of the
perturbed problem (`a = x p + ζ`, `b = c p' + ζ`), the Lagrangian is at most `Φ_{x,c}` at
`(A + ζ, v + ζ, η)`, up to `2 ζ`. -/
lemma lagrangian_le_tvDualIntegrand (hx : 0 < x) (hc : 0 < c) (hp : 0 ≤ p) (hp' : 0 ≤ p')
    {ζ r s : ℝ} (hζ : 0 < ζ) (hr : 0 < r) (hs : 0 < s) (hA : A + ζ ≤ r) (hAη : r ≤ A + ζ + η)
    (hrs : r + s = A + ζ + (v + ζ))
    (h : (A + ζ) * ((x * p + ζ) / r) + (v + ζ) * ((c * p' + ζ) / s) +
      η * max ((x * p + ζ) / r - (c * p' + ζ) / s) 0 = x * p + ζ + (c * p' + ζ)) :
    ((x * (p * (Real.log p - Real.log ((x * p + ζ) / r))) +
        c * (p' * (Real.log p' - Real.log ((c * p' + ζ) / s))) +
        (A * ((x * p + ζ) / r) + v * ((c * p' + ζ) / s) +
          η * max ((x * p + ζ) / r - (c * p' + ζ) / s) 0) - (x * p + c * p') - 2 * ζ : ℝ) : EReal) ≤
      tvDualIntegrand x c p p' (A + ζ) (v + ζ) η := by
  refine le_trans ?_ (le_tvDualIntegrand hA hAη hr.le hs.le hrs)
  rw [mul_log_ofReal_div hx hr, mul_log_ofReal_div hc hs, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have key : ∀ {k d t : ℝ}, 0 < k → 0 ≤ d → 0 < t →
      k * (d * (Real.log d - Real.log ((k * d + ζ) / t))) ≤ k * d * Real.log (t / k) := by
    intro k d t hk hd ht
    rcases hd.eq_or_lt with rfl | hd
    · simp
    have hkd : 0 < k * d := mul_pos hk hd
    have h1 : Real.log k + Real.log d ≤ Real.log (k * d + ζ) := by
      rw [← Real.log_mul hk.ne' hd.ne']
      exact Real.log_le_log hkd (by linarith)
    rw [Real.log_div (by positivity) ht.ne', Real.log_div ht.ne' hk.ne', ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hkd.le
  have h1 := key hx hp hr
  have h2 := key hc hp' hs
  have h3 : 0 ≤ ζ * ((x * p + ζ) / r) := by positivity
  have h4 : 0 ≤ ζ * ((c * p' + ζ) / s) := by positivity
  linarith

/-- `t ↦ a log (f(t)/k)` is continuous, for `a ≥ 0`, with values different from `∞`. -/
lemma continuous_mul_log_ofReal {a : ℝ} (ha : 0 ≤ a) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun t ↦ (a : EReal) * ENNReal.log (ENNReal.ofReal (f t))) ∧
      ∀ t, (a : EReal) * ENNReal.log (ENNReal.ofReal (f t)) ≠ ⊤ := by
  refine ⟨continuous_iff_continuousAt.2 fun t ↦ EReal.Tendsto.const_mul
    ((ENNReal.continuous_log.comp (ENNReal.continuous_ofReal.comp hf)).tendsto t)
    (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)), fun t ↦ ?_⟩
  rw [ENNReal.log_ofReal]
  split_ifs
  · rcases ha.eq_or_lt with rfl | ha
    · simp
    · simp [EReal.coe_mul_bot_of_pos ha]
  · rw [← EReal.coe_mul]
    exact EReal.coe_ne_top _

/-- The clipped formula for `Φ_{x,c}` at `(A + ζ, v + ζ, η)` is continuous in `ζ`. -/
lemma continuous_clip (hx : 0 < x) (hc : 0 < c) (hp : 0 ≤ p) (hp' : 0 ≤ p') (A v η : ℝ) :
    Continuous fun ζ : ℝ ↦
      ((x * p : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal
          (max (max (A + ζ) 0) (min (min (A + ζ + η) (A + ζ + (v + ζ)))
            (x * p * (A + ζ + (v + ζ)) / (x * p + c * p'))) / x)) +
        ((c * p' : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal
          ((A + ζ + (v + ζ) - max (max (A + ζ) 0) (min (min (A + ζ + η) (A + ζ + (v + ζ)))
            (x * p * (A + ζ + (v + ζ)) / (x * p + c * p')))) / c)) := by
  obtain ⟨h1, h1'⟩ := continuous_mul_log_ofReal (mul_nonneg hx.le hp) (f := fun ζ ↦
    max (max (A + ζ) 0) (min (min (A + ζ + η) (A + ζ + (v + ζ)))
      (x * p * (A + ζ + (v + ζ)) / (x * p + c * p'))) / x) (by fun_prop)
  obtain ⟨h2, h2'⟩ := continuous_mul_log_ofReal (mul_nonneg hc.le hp') (f := fun ζ ↦
    (A + ζ + (v + ζ) - max (max (A + ζ) 0) (min (min (A + ζ + η) (A + ζ + (v + ζ)))
      (x * p * (A + ζ + (v + ζ)) / (x * p + c * p')))) / c) (by fun_prop)
  exact continuous_iff_continuousAt.2 fun ζ ↦ (EReal.continuousAt_add (.inl (h1' ζ))
    (.inr (h2' ζ))).comp₂ h1.continuousAt h2.continuousAt

end Perturbed

end Incognita.P013
