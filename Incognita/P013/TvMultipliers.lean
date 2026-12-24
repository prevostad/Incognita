/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.TvDensities
public import Incognita.TransferBandits.UnitTvDual
public import LMLExplore.Analysis.Convex.LagrangeDuality

/-! # P013: Lagrange multipliers for the programme of total variation

[INC-P013, proof of Theorem `thm:tv-dual`, Steps 3 to 5]. The programme restricted to the pairs of
laws with densities `q, q'` bounded above and below, with respect to a measure `σ` on `[0, 1]` that
dominates `ν_a`, `ν'_a` and charges `1`, is a convex programme with three constraints. Its
multipliers `(λ, η, v)` form a point of `𝒟_{x,c}(μ)` (`exists_tvDual_multipliers`).

The three constraints, `∫ q' ≤ ∫ q`, `∫ (q - q')_+ ≤ l ∫ q` and `∫ (y - μ) q ≥ 0`, are those of
`toReal_unitProgramme_le_of_density`, in which the masses of `q` and `q'` are free: the multipliers
satisfy `u + v + η l = x + c` at once, and Step 5 of the paper (rescaling) disappears. They come
from Slater's condition by the Lagrange duality of LMLExplore for finitely many convex constraints
(`LMLExplore.exists_forall_le_add_sum_mul_of_slater`), instead of a separating hyperplane in `ℝ⁵`.

The case `x = 0`, where the programme is `c Λ_TV`, is included: it gives
Proposition `prop:splitting`(a) without the limit `x ↓ 0` of the dual points.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

variable {σ : Measure ℝ} [IsFiniteMeasure σ] {P P' : ProbabilityMeasure ℝ} {l μ x c : ℝ}

/-- The indicator of the point `1`, and its integrals. -/
lemma integral_mul_indicator_one (k : ℝ → ℝ) :
    Integrable (fun y ↦ k y * ({1} : Set ℝ).indicator 1 y) σ ∧
      ∫ y, k y * ({1} : Set ℝ).indicator 1 y ∂σ = k 1 * σ.real {1} := by
  have h : (fun y ↦ k y * ({1} : Set ℝ).indicator 1 y) = ({1} : Set ℝ).indicator fun _ ↦ k 1 := by
    ext y
    by_cases h : y = 1 <;> simp [h]
  rw [h]
  exact ⟨(integrable_const _).indicator (measurableSet_singleton 1), by
    rw [integral_indicator_const _ (measurableSet_singleton 1), smul_eq_mul, mul_comm]⟩

/-- Convexity of the integrand of the divergence in the second density. -/
lemma mul_log_sub_log_mix_le {t s s' a b : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hs' : 0 < s') (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) : t * (Real.log t - Real.log (a * s + b * s')) ≤
      a * (t * (Real.log t - Real.log s)) + b * (t * (Real.log t - Real.log s')) := by
  have h := mul_le_mul_of_nonneg_left
    (strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hs) (Set.mem_Ioi.2 hs') ha hb hab) ht
  simp only [smul_eq_mul] at h
  have h2 : t * Real.log t = (a + b) * (t * Real.log t) := by rw [hab, one_mul]
  linarith

/-- [INC-P013, proof of Theorem `thm:tv-dual`, Step 3] Nonnegative multipliers `(λ, η, v)` for the
three constraints on the pairs of densities `q, q'` bounded above and below. The programme is
finite. -/
lemma exists_multipliers_density (hσ : ∀ᵐ y ∂σ, y ∈ Set.Icc (0 : ℝ) 1)
    (hPσ : (P : Measure ℝ) ≤ σ) (hP'σ : (P' : Measure ℝ) ≤ σ) (hσ1 : 0 < σ.real {1})
    (hl : l ∈ Set.Ioo (0 : ℝ) 1) (hμ1 : μ < 1) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    unitProgramme unitTvClass l P P' μ x c ≠ ∞ ∧
    ∃ lam η v : ℝ, 0 ≤ lam ∧ 0 ≤ η ∧ 0 ≤ v ∧ ∀ (q q' : ℝ → ℝ) (ε B : ℝ), Measurable q →
      Measurable q' → 0 < ε → (∀ y, q y ∈ Set.Icc ε B) → (∀ y, q' y ∈ Set.Icc ε B) →
      (unitProgramme unitTvClass l P P' μ x c).toReal + (x + c) ≤
        ∫ y, (x * (((P : Measure ℝ).rnDeriv σ y).toReal *
            (Real.log ((P : Measure ℝ).rnDeriv σ y).toReal - Real.log (q y))) +
          c * (((P' : Measure ℝ).rnDeriv σ y).toReal *
            (Real.log ((P' : Measure ℝ).rnDeriv σ y).toReal - Real.log (q' y))) +
          (((x + c - v - η * l) - lam * (y - μ)) * q y + v * q' y +
            η * max (q y - q' y) 0)) ∂σ := by
  set p : ℝ → ℝ := fun y ↦ ((P : Measure ℝ).rnDeriv σ y).toReal with hp
  set p' : ℝ → ℝ := fun y ↦ ((P' : Measure ℝ).rnDeriv σ y).toReal with hp'
  set J := (unitProgramme unitTvClass l P P' μ x c).toReal with hJ
  have hp0 : ∀ y, 0 ≤ p y := fun y ↦ ENNReal.toReal_nonneg
  have hp0' : ∀ y, 0 ≤ p' y := fun y ↦ ENNReal.toReal_nonneg
  -- the convex set of the pairs of densities
  set C : Set ((ℝ → ℝ) × (ℝ → ℝ)) := {w | Measurable w.1 ∧ Measurable w.2 ∧ ∃ ε B, 0 < ε ∧
    ∀ y, w.1 y ∈ Set.Icc ε B ∧ w.2 y ∈ Set.Icc ε B} with hC
  have hCconv : Convex ℝ C := by
    rintro w ⟨hw1, hw2, ε, B, hε, hw⟩ w' ⟨hw1', hw2', ε', B', hε', hw'⟩ a b ha hb hab
    refine ⟨(hw1.const_smul a).add (hw1'.const_smul b), (hw2.const_smul a).add (hw2'.const_smul b),
      min ε ε', max B B', lt_min hε hε', fun y ↦ ⟨convex_Icc _ _ ?_ ?_ ha hb hab,
        convex_Icc _ _ ?_ ?_ ha hb hab⟩⟩
    · exact Set.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) (hw y).1
    · exact Set.Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) (hw' y).1
    · exact Set.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _) (hw y).2
    · exact Set.Icc_subset_Icc (min_le_right _ _) (le_max_right _ _) (hw' y).2
  -- integrability
  have hidσ : Integrable (fun y : ℝ ↦ y - μ) σ :=
    (Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable hσ).sub (integrable_const μ)
  have hq1 : ∀ w ∈ C, Integrable w.1 σ := fun w ⟨h1, _, ε, B, _, h⟩ ↦
    .of_mem_Icc ε B h1.aemeasurable (.of_forall fun y ↦ (h y).1)
  have hq2 : ∀ w ∈ C, Integrable w.2 σ := fun w ⟨_, h2, ε, B, _, h⟩ ↦
    .of_mem_Icc ε B h2.aemeasurable (.of_forall fun y ↦ (h y).2)
  have hL1 : ∀ w ∈ C, Integrable (fun y ↦ p y * (Real.log (p y) - Real.log (w.1 y))) σ :=
    fun w ⟨h1, _, ε, B, hε, h⟩ ↦ integrable_mul_log_sub_log hPσ h1 hε fun y ↦ (h y).1
  have hL2 : ∀ w ∈ C, Integrable (fun y ↦ p' y * (Real.log (p' y) - Real.log (w.2 y))) σ :=
    fun w ⟨_, h2, ε, B, hε, h⟩ ↦ integrable_mul_log_sub_log hP'σ h2 hε fun y ↦ (h y).2
  have hmax : ∀ w ∈ C, Integrable (fun y ↦ max (w.1 y - w.2 y) 0) σ := fun w hw ↦
    ((hq1 w hw).sub (hq2 w hw)).pos_part
  have hmom : ∀ w ∈ C, Integrable (fun y ↦ (y - μ) * w.1 y) σ := fun w ⟨h1, _, ε, B, _, h⟩ ↦
    integrable_mul_of_mem_Icc hidσ h1 fun y ↦ (h y).1
  have hLi : ∀ w ∈ C, Integrable (fun y ↦ x * (p y * (Real.log (p y) - Real.log (w.1 y))) +
      c * (p' y * (Real.log (p' y) - Real.log (w.2 y)))) σ := fun w hw ↦
    ((hL1 w hw).const_mul x).add ((hL2 w hw).const_mul c)
  have hfi : ∀ w ∈ C, Integrable (fun y ↦ x * (p y * (Real.log (p y) - Real.log (w.1 y))) +
      c * (p' y * (Real.log (p' y) - Real.log (w.2 y))) + (x + c) * w.1 y) σ := fun w hw ↦
    (hLi w hw).add ((hq1 w hw).const_mul _)
  have hg1i : ∀ w ∈ C, Integrable (fun y ↦ w.2 y - w.1 y) σ := fun w hw ↦
    (hq2 w hw).sub (hq1 w hw)
  have hg2i : ∀ w ∈ C, Integrable (fun y ↦ max (w.1 y - w.2 y) 0 - l * w.1 y) σ := fun w hw ↦
    (hmax w hw).sub ((hq1 w hw).const_mul l)
  -- the cost and the constraints are convex
  have hf : ConvexOn ℝ C fun w ↦ ∫ y, (x * (p y * (Real.log (p y) - Real.log (w.1 y))) +
      c * (p' y * (Real.log (p' y) - Real.log (w.2 y))) + (x + c) * w.1 y) ∂σ := by
    refine integral_convexOn_of_integrand_ae hCconv (.of_forall fun y ↦ ⟨hCconv, ?_⟩) hfi
    rintro w ⟨-, -, ε, B, hε, hw⟩ w' ⟨-, -, ε', B', hε', hw'⟩ a b ha hb hab
    have h1 := mul_le_mul_of_nonneg_left (mul_log_sub_log_mix_le (hp0 y) (hε.trans_le (hw y).1.1)
      (hε'.trans_le (hw' y).1.1) ha hb hab) hx
    have h2 := mul_le_mul_of_nonneg_left (mul_log_sub_log_mix_le (hp0' y) (hε.trans_le (hw y).2.1)
      (hε'.trans_le (hw' y).2.1) ha hb hab) hc
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith
  have hg1 : ConvexOn ℝ C fun w ↦ ∫ y, (w.2 y - w.1 y) ∂σ := by
    refine integral_convexOn_of_integrand_ae hCconv (.of_forall fun y ↦ ⟨hCconv, ?_⟩) hg1i
    intro w _ w' _ a b _ _ _
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith
  have hg2 : ConvexOn ℝ C fun w ↦ ∫ y, (max (w.1 y - w.2 y) 0 - l * w.1 y) ∂σ := by
    refine integral_convexOn_of_integrand_ae hCconv (.of_forall fun y ↦ ⟨hCconv, ?_⟩) hg2i
    intro w _ w' _ a b ha hb _
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have h : max (a * w.1 y + b * w'.1 y - (a * w.2 y + b * w'.2 y)) 0 ≤
        a * max (w.1 y - w.2 y) 0 + b * max (w'.1 y - w'.2 y) 0 := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (w.1 y - w.2 y) 0) ha
      have h2 := mul_le_mul_of_nonneg_left (le_max_left (w'.1 y - w'.2 y) 0) hb
      refine max_le (by linarith) (add_nonneg (mul_nonneg ha ?_) (mul_nonneg hb ?_)) <;>
        exact le_max_right _ _
    linarith
  have hg3 : ConvexOn ℝ C fun w ↦ ∫ y, -((y - μ) * w.1 y) ∂σ := by
    refine integral_convexOn_of_integrand_ae hCconv (.of_forall fun y ↦ ⟨hCconv, ?_⟩) fun w hw ↦
      (hmom w hw).neg
    intro w _ w' _ a b _ _ _
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  -- under the constraints, the cost bounds the programme
  have hprim : ∀ w ∈ C, ∫ y, (w.2 y - w.1 y) ∂σ ≤ 0 →
      ∫ y, (max (w.1 y - w.2 y) 0 - l * w.1 y) ∂σ ≤ 0 → ∫ y, -((y - μ) * w.1 y) ∂σ ≤ 0 →
      unitProgramme unitTvClass l P P' μ x c ≠ ∞ ∧
      J + (x + c) ≤ ∫ y, (x * (p y * (Real.log (p y) - Real.log (w.1 y))) +
        c * (p' y * (Real.log (p' y) - Real.log (w.2 y))) + (x + c) * w.1 y) ∂σ := by
    intro w hw h1 h2 h3
    obtain ⟨hm1, hm2, ε, B, hε, hb⟩ := id hw
    rw [integral_sub (hq2 w hw) (hq1 w hw), sub_nonpos] at h1
    rw [integral_sub (hmax w hw) ((hq1 w hw).const_mul l), integral_const_mul, sub_nonpos] at h2
    rw [integral_neg, neg_nonpos] at h3
    have h := toReal_unitProgramme_le_of_density hσ hPσ hP'σ hx hc hm1 hm2 hε (fun y ↦ (hb y).1)
      (fun y ↦ (hb y).2) h1 h2 h3
    refine ⟨h.1, ?_⟩
    rw [integral_add (hLi w hw) ((hq1 w hw).const_mul _),
      integral_add ((hL1 w hw).const_mul x) ((hL2 w hw).const_mul c),
      integral_const_mul, integral_const_mul, integral_const_mul]
    linarith [h.2]
  -- Slater's condition: a large mass at `1` is added to the density `1`
  obtain ⟨w₀, hw₀, hs1, hs2, hs3⟩ : ∃ w₀ ∈ C, ∫ y, (w₀.2 y - w₀.1 y) ∂σ < 0 ∧
      ∫ y, (max (w₀.1 y - w₀.2 y) 0 - l * w₀.1 y) ∂σ < 0 ∧
      ∫ y, -((y - μ) * w₀.1 y) ∂σ < 0 := by
    set e : ℝ → ℝ := ({1} : Set ℝ).indicator 1 with he
    have hem : Measurable e := measurable_one.indicator (measurableSet_singleton 1)
    have he01 : ∀ y, e y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
      by_cases h : y = 1 <;> simp [he, h]
    have hd : 0 < (1 - μ) * σ.real {1} := mul_pos (sub_pos.2 hμ1) hσ1
    set T := (|∫ y, (y - μ) ∂σ| + 1) / ((1 - μ) * σ.real {1}) with hT
    have hT0 : 0 ≤ T := by positivity
    have hθ : 0 < 1 - l / 2 := by linarith [hl.1, hl.2]
    have hq1' : ∀ y, 1 ≤ 1 + T * e y := fun y ↦ by linarith [mul_nonneg hT0 (he01 y).1]
    have hqT : ∀ y, 1 + T * e y ≤ 1 + T := fun y ↦ by
      linarith [mul_le_of_le_one_right hT0 (he01 y).2]
    have hw₀ : ((fun y ↦ 1 + T * e y, fun y ↦ (1 - l / 2) * (1 + T * e y)) :
        (ℝ → ℝ) × (ℝ → ℝ)) ∈ C := by
      refine ⟨by fun_prop, by fun_prop, 1 - l / 2, 1 + T, hθ, fun y ↦ ?_⟩
      have h1 := hq1' y
      have h2 := hqT y
      have h3 := hl.1
      constructor <;> constructor <;> dsimp only <;> nlinarith
    have hq0 : 0 < l / 2 * ∫ y, (1 + T * e y) ∂σ := by
      refine mul_pos (half_pos hl.1) (hσ1.trans_le ?_)
      calc σ.real {1} ≤ σ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = ∫ _, (1 : ℝ) ∂σ := by simp
        _ ≤ _ := integral_mono (integrable_const 1) (hq1 _ hw₀) hq1'
    refine ⟨_, hw₀, ?_, ?_, ?_⟩
    · have h : ∀ y, (1 - l / 2) * (1 + T * e y) - (1 + T * e y) = -(l / 2) * (1 + T * e y) :=
        fun y ↦ by ring
      simp only [h]
      rw [integral_const_mul]
      linarith
    · have h : ∀ y, max ((1 + T * e y) - (1 - l / 2) * (1 + T * e y)) 0 - l * (1 + T * e y) =
          -(l / 2) * (1 + T * e y) := fun y ↦ by
        rw [max_eq_left]
        · ring
        · nlinarith [hq1' y, hl.1]
      simp only [h]
      rw [integral_const_mul]
      linarith
    · have h : ∀ y, -((y - μ) * (1 + T * e y)) = -(y - μ) + -(T * (y - μ)) * e y := fun y ↦ by ring
      have h4 := integral_mul_indicator_one (σ := σ) fun y ↦ -(T * (y - μ))
      have h6 : Integrable (fun y ↦ -(y - μ)) σ := hidσ.neg
      simp only [h]
      rw [integral_add h6 h4.1, h4.2, integral_neg]
      have h5 : T * ((1 - μ) * σ.real {1}) = |∫ y, (y - μ) ∂σ| + 1 := div_mul_cancel₀ _ hd.ne'
      linarith [neg_abs_le (∫ y, (y - μ) ∂σ)]
  refine ⟨(hprim w₀ hw₀ hs1.le hs2.le hs3.le).1, ?_⟩
  -- the three multipliers
  obtain ⟨π, hπ⟩ := LMLExplore.exists_forall_le_add_sum_mul_of_slater
    (h := ![fun w : (ℝ → ℝ) × (ℝ → ℝ) ↦ ∫ y, (w.2 y - w.1 y) ∂σ,
      fun w ↦ ∫ y, (max (w.1 y - w.2 y) 0 - l * w.1 y) ∂σ, fun w ↦ ∫ y, -((y - μ) * w.1 y) ∂σ])
    hf (fun i ↦ by fin_cases i; exacts [hg1, hg2, hg3])
    ⟨w₀, hw₀, fun i ↦ by fin_cases i; exacts [hs1, hs2, hs3]⟩
    (fun w hw h ↦ (hprim w hw (h 0) (h 1) (h 2)).2)
  refine ⟨π 2, π 1, π 0, (π 2).property, (π 1).property, (π 0).property,
    fun q q' ε B hq hq' hε hqb hqb' ↦ ?_⟩
  have hw : (q, q') ∈ C := ⟨hq, hq', ε, B, hε, fun y ↦ ⟨hqb y, hqb' y⟩⟩
  have h1 := (hg1i _ hw).const_mul (π 0 : ℝ)
  have h2 := (hg2i _ hw).const_mul (π 1 : ℝ)
  have h3 := (hmom _ hw).neg.const_mul (π 2 : ℝ)
  refine ((hπ _ hw).trans_eq (congrArg _ (Fin.sum_univ_three _))).trans_eq ?_
  simp only [Matrix.cons_val]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
  refine (congrArg _ (integral_add (h1.add h2) h3).symm).trans
    ((integral_add (hfi _ hw) ((h1.add h2).add h3)).symm.trans ?_)
  exact integral_congr_ae (.of_forall fun y ↦ by
    simp only [Pi.add_apply, Pi.neg_apply]
    ring)

/-- [INC-P013, proof of Theorem `thm:tv-dual`, Steps 3 to 5] **Lagrange multipliers.** For `μ < 1`,
some point `z = (λ, η, v)` of `𝒟_{x,c}(μ)` bounds the programme by the Lagrangian of every pair of
densities `q, q'` bounded above and below. Here `σ` is a measure on `[0, 1]` that dominates both
laws and charges `1`, and `x = 0` is allowed. -/
lemma exists_tvDual_multipliers (hσ : ∀ᵐ y ∂σ, y ∈ Set.Icc (0 : ℝ) 1)
    (hPσ : (P : Measure ℝ) ≤ σ) (hP'σ : (P' : Measure ℝ) ≤ σ) (hσ1 : 0 < σ.real {1})
    (hl : l ∈ Set.Ioo (0 : ℝ) 1) (hμ1 : μ < 1) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    unitProgramme unitTvClass l P P' μ x c ≠ ∞ ∧
    ∃ z ∈ tvDualPolytope l μ x c, ∀ (q q' : ℝ → ℝ) (ε B : ℝ), Measurable q → Measurable q' →
      0 < ε → (∀ y, q y ∈ Set.Icc ε B) → (∀ y, q' y ∈ Set.Icc ε B) →
      (unitProgramme unitTvClass l P P' μ x c).toReal + (x + c) ≤
        ∫ y, (x * (((P : Measure ℝ).rnDeriv σ y).toReal *
            (Real.log ((P : Measure ℝ).rnDeriv σ y).toReal - Real.log (q y))) +
          c * (((P' : Measure ℝ).rnDeriv σ y).toReal *
            (Real.log ((P' : Measure ℝ).rnDeriv σ y).toReal - Real.log (q' y))) +
          (((x + c - z.2.2 - z.2.1 * l) - z.1 * (y - μ)) * q y + z.2.2 * q' y +
            z.2.1 * max (q y - q' y) 0)) ∂σ := by
  obtain ⟨hfin, lam, η, v, hlam, hη, hv, h⟩ :=
    exists_multipliers_density (P := P) (P' := P') hσ hPσ hP'σ hσ1 hl hμ1 hx hc
  refine ⟨hfin, (lam, η, v), ?_, h⟩
  -- a mass `T` of `q` and `T'` of `q'` added at `1` to the densities `1`
  set e : ℝ → ℝ := ({1} : Set ℝ).indicator 1 with he
  have hem : Measurable e := measurable_one.indicator (measurableSet_singleton 1)
  have he01 : ∀ y, e y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
    by_cases h : y = 1 <;> simp [he, h]
  have hb1 : ∀ T, 0 ≤ T → ∀ y, 1 ≤ 1 + T * e y := fun T hT y ↦ by
    linarith [mul_nonneg hT (he01 y).1]
  have hidσ : Integrable (fun y : ℝ ↦ y - μ) σ :=
    (Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable hσ).sub (integrable_const μ)
  have hint : ∀ (R : ProbabilityMeasure ℝ), (R : Measure ℝ) ≤ σ → ∀ {q : ℝ → ℝ} {B : ℝ},
      Measurable q → (∀ y, q y ∈ Set.Icc 1 B) → Integrable (fun y ↦
        ((R : Measure ℝ).rnDeriv σ y).toReal *
          (Real.log ((R : Measure ℝ).rnDeriv σ y).toReal - Real.log (q y))) σ :=
    fun R hR _ _ hq hqb ↦ integrable_mul_log_sub_log hR hq one_pos hqb
  obtain ⟨K, hK⟩ : ∃ K, ∀ T T', 0 ≤ T' → T' ≤ T → 0 ≤ K + (((x + c - v - η * l) - lam * (1 - μ)) * T
      + v * T' + η * (T - T')) * σ.real {1} := by
    refine ⟨∫ y, (x * (((P : Measure ℝ).rnDeriv σ y).toReal *
        (Real.log ((P : Measure ℝ).rnDeriv σ y).toReal - Real.log 1)) +
      c * (((P' : Measure ℝ).rnDeriv σ y).toReal *
        (Real.log ((P' : Measure ℝ).rnDeriv σ y).toReal - Real.log 1)) +
      ((x + c - v - η * l) - lam * (y - μ) + v)) ∂σ, fun T T' hT' hTT' ↦ ?_⟩
    have hT := hT'.trans hTT'
    have hbT : ∀ y, 1 + T * e y ∈ Set.Icc 1 (1 + T) := fun y ↦
      ⟨hb1 T hT y, by linarith [mul_le_of_le_one_right hT (he01 y).2]⟩
    have hbT' : ∀ y, 1 + T' * e y ∈ Set.Icc 1 (1 + T) := fun y ↦
      ⟨hb1 T' hT' y, by linarith [mul_le_of_le_one_right hT' (he01 y).2]⟩
    have h1 := h (fun y ↦ 1 + T * e y) (fun y ↦ 1 + T' * e y) 1 (1 + T) (by fun_prop) (by fun_prop)
      one_pos hbT hbT'
    have h2 := integral_mul_indicator_one (σ := σ) fun y ↦
      ((x + c - v - η * l) - lam * (y - μ)) * T + v * T' + η * (T - T')
    have hA : Integrable (fun y ↦ (x + c - v - η * l) - lam * (y - μ)) σ :=
      (integrable_const _).sub (hidσ.const_mul lam)
    have hm1 : ∀ y : ℝ, (1 : ℝ) ∈ Set.Icc 1 1 := fun _ ↦ ⟨le_rfl, le_rfl⟩
    have hbase : Integrable (fun y ↦ x * (((P : Measure ℝ).rnDeriv σ y).toReal *
        (Real.log ((P : Measure ℝ).rnDeriv σ y).toReal - Real.log 1)) +
      c * (((P' : Measure ℝ).rnDeriv σ y).toReal *
        (Real.log ((P' : Measure ℝ).rnDeriv σ y).toReal - Real.log 1)) +
      ((x + c - v - η * l) - lam * (y - μ) + v)) σ :=
      (((hint P hPσ measurable_const hm1).const_mul x).add
        ((hint P' hP'σ measurable_const hm1).const_mul c)).add (hA.add (integrable_const v))
    have hqT : Integrable (fun y ↦ 1 + T * e y) σ :=
      .of_mem_Icc 1 (1 + T) (by fun_prop) (.of_forall hbT)
    have hqT' : Integrable (fun y ↦ 1 + T' * e y) σ :=
      .of_mem_Icc 1 (1 + T) (by fun_prop) (.of_forall hbT')
    rw [← h2.2, ← integral_add hbase h2.1]
    refine (add_nonneg ENNReal.toReal_nonneg (add_nonneg hx hc)).trans (h1.trans
      (integral_mono_ae ((((hint P hPσ (by fun_prop) hbT).const_mul x).add
        ((hint P' hP'σ (by fun_prop) hbT').const_mul c)).add
        (((integrable_mul_of_mem_Icc hA (by fun_prop) hbT).add (hqT'.const_mul v)).add
          ((hqT.sub hqT').pos_part.const_mul η))) (hbase.add h2.1) (.of_forall fun y ↦ ?_)))
    have h3 : ∀ {t s : ℝ}, 0 ≤ t → 1 ≤ s →
        t * (Real.log t - Real.log s) ≤ t * (Real.log t - Real.log 1) := fun ht hs ↦
      mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.log_le_log one_pos hs) _) ht
    have h4 := mul_le_mul_of_nonneg_left
      (h3 (ENNReal.toReal_nonneg (a := (P : Measure ℝ).rnDeriv σ y)) (hb1 T hT y)) hx
    have h5 := mul_le_mul_of_nonneg_left
      (h3 (ENNReal.toReal_nonneg (a := (P' : Measure ℝ).rnDeriv σ y)) (hb1 T' hT' y)) hc
    have h6 : max (1 + T * e y - (1 + T' * e y)) 0 = (T - T') * e y := by
      rw [max_eq_left]
      · ring
      · nlinarith [mul_nonneg (sub_nonneg.2 hTT') (he01 y).1]
    dsimp only
    rw [h6]
    linarith
  have hnonneg : ∀ w : ℝ, (∀ T, 0 ≤ T → 0 ≤ K + w * T * σ.real {1}) → 0 ≤ w := fun w hw ↦ by
    by_contra! h0
    have h1 : 0 < -w * σ.real {1} := mul_pos (by linarith) hσ1
    have h2 := hw ((|K| + 1) / (-w * σ.real {1})) (by positivity)
    have h3 : (|K| + 1) / (-w * σ.real {1}) * (-w * σ.real {1}) = |K| + 1 :=
      div_mul_cancel₀ _ h1.ne'
    linarith [le_abs_self K]
  refine ⟨hlam, hη, hv, hnonneg _ fun T hT ↦ ?_, hnonneg _ fun T hT ↦ ?_⟩
  · refine (hK T 0 le_rfl hT).trans_eq ?_
    ring
  · refine (hK T T hT le_rfl).trans_eq ?_
    ring

end Incognita.P013
