/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.InfinitePi

/-! # Lorden's bound on the first passage of a random walk with positive drift

Let `μ` be a law on `ℝ` with a second moment and a mean `I > 0`, and `S_k = x_0 + ⋯ + x_{k-1}` the
walk of an i.i.d. sequence `x` of law `μ` (the coordinates under `Measure.infinitePi fun _ ↦ μ`).

* `mul_sum_measureReal_walk_le_le` is **Lorden's inequality** [Lor70, Theorem 1] for the first
  passage time `σ(b)` above a level `b ≥ 0`, in the form that Wald's identity gives it:
  `I E[σ(b)] ≤ b + E[(x⁺)²] / I`, where `E[σ(b)] = ∑_k P(S_j ≤ b for all j ≤ k)`; the statement is
  for the partial sums of this series.
* `sum_measureReal_walk_le_le` compares the number of all the visits of `(-∞, b]` with `σ(b)`:
  `∑_{k < n} P(S_k ≤ b) ≤ ∑_{k < n} P(S_j ≤ b for all j ≤ k) + c`, if `c` bounds the partial sums of
  `∑_{k ≥ 1} P(S_k < 0)`.

Neither proof uses stopping times: both are inductions on the number `n` of terms through the
renewal equation given by the first step of the walk (`measureReal_infinitePi_eq_integral`). For
Lorden's inequality the truncated mean `V_n(b) = E[σ(b) ∧ n]` is subadditive in `b`
(`truncated_passage_add_le`), and the overshoot `ρ_n(b) = E[(S_{σ(b) ∧ n} - b)⁺]` satisfies
`I V_n(b) ≤ b + ρ_n(b)` and `∫_0^b ρ_n + ρ_n(b)² / 2 ≤ E[(x⁺)²] V_n(b) / 2`
(`exists_overshoot_bounds`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Incognita

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **The first step of an i.i.d. sequence**: the probability of an event on `x_0` and on the
shifted sequence `(x_{i+1})_i` is the mean over `x_0` of the probabilities of its sections. -/
lemma measureReal_infinitePi_eq_integral {A : Set (ℝ × (ℕ → ℝ))} (hA : MeasurableSet A) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).real {x | (x 0, fun i ↦ x (i + 1)) ∈ A} =
      ∫ y, (Measure.infinitePi fun _ : ℕ ↦ μ).real {x | (y, x) ∈ A} ∂μ := by
  have hind : IndepFun (fun x : ℕ → ℝ ↦ x 0) (fun x i ↦ x (i + 1))
      (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    ((iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id).indepFun_set {0} (Set.Ici 1) (by simp)
        fun i ↦ measurable_pi_apply i).comp
      (φ := fun y : ({0} : Set ℕ) → ℝ ↦ y ⟨0, rfl⟩)
      (ψ := fun (y : Set.Ici 1 → ℝ) (i : ℕ) ↦ y ⟨i + 1, Nat.le_add_left 1 i⟩)
      (by fun_prop) (by fun_prop)
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun x ↦ (x 0, fun i ↦ x (i + 1))) =
      μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ) := by
    rw [hind.map_prod_eq_prod_map_map (Measurable.aemeasurable (by fun_prop))
      (Measurable.aemeasurable (by fun_prop)), Measure.infinitePi_map_eval,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ μ) (add_left_injective 1)]
  have h1 : (Measure.infinitePi fun _ : ℕ ↦ μ) {x | (x 0, fun i ↦ x (i + 1)) ∈ A} =
      (μ.prod (Measure.infinitePi fun _ : ℕ ↦ μ)) A := by
    rw [← hmap, Measure.map_apply (by fun_prop) hA]; rfl
  rw [measureReal_def, h1, Measure.prod_apply hA,
    ← integral_toReal (measurable_measure_prodMk_left hA).aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  rfl

section Growth

variable {f : ℝ → ℝ} {C : ℝ}

/-- `1 + (t - x)² ≤ 2 (1 + t²) (1 + x²)`. -/
private lemma one_add_sub_sq_le (t x : ℝ) :
    1 + (t - x) ^ 2 ≤ 2 * (1 + t ^ 2) * (1 + x ^ 2) := by
  nlinarith [sq_nonneg (t + x), mul_nonneg (sq_nonneg t) (sq_nonneg x)]

private lemma integrable_one_add_sq (h2 : MemLp id 2 μ) : Integrable (fun x ↦ 1 + x ^ 2) μ :=
  (integrable_const _).add h2.integrable_sq

private lemma abs_comp_sub_le (hf : ∀ t, |f t| ≤ C * (1 + t ^ 2)) (t x : ℝ) :
    |f (t - x)| ≤ C * (2 * (1 + t ^ 2)) * (1 + x ^ 2) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (hf 0)
  have := mul_le_mul_of_nonneg_left (one_add_sub_sq_le t x) hC
  linarith [hf (t - x)]

private lemma integrable_comp_sub (h2 : MemLp id 2 μ) (hfm : Measurable f)
    (hf : ∀ t, |f t| ≤ C * (1 + t ^ 2)) (t : ℝ) : Integrable (fun x ↦ f (t - x)) μ :=
  ((integrable_one_add_sq h2).const_mul (C * (2 * (1 + t ^ 2)))).mono'
    (hfm.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x ↦ abs_comp_sub_le hf t x)

/-- The functions of quadratic growth are stable under the convolution with `μ`, modified on the
negative numbers by a function `g` of quadratic growth. -/
private lemma quadratic_growth_ite (h2 : MemLp id 2 μ) (hfm : Measurable f)
    (hf : ∀ t, |f t| ≤ C * (1 + t ^ 2)) {g : ℝ → ℝ} (hgm : Measurable g)
    (hg : ∀ t, |g t| ≤ 1 + t ^ 2) :
    Measurable (fun t ↦ if 0 ≤ t then ∫ x, f (t - x) ∂μ else g t) ∧
      ∃ C', ∀ t, |if 0 ≤ t then ∫ x, f (t - x) ∂μ else g t| ≤ C' * (1 + t ^ 2) := by
  constructor
  · refine Measurable.ite measurableSet_Ici ?_ hgm
    exact (StronglyMeasurable.integral_prod_right' (ν := μ)
      (f := fun p : ℝ × ℝ ↦ f (p.1 - p.2)) (hfm.comp (by fun_prop)).stronglyMeasurable).measurable
  · refine ⟨max 1 (2 * C * ∫ x, (1 + x ^ 2) ∂μ), fun t ↦ ?_⟩
    have ht : 0 ≤ 1 + t ^ 2 := by positivity
    split_ifs with h
    · refine (abs_integral_le_integral_abs).trans ((integral_mono
        (integrable_comp_sub h2 hfm hf t).abs ((integrable_one_add_sq h2).const_mul _)
        fun x ↦ abs_comp_sub_le hf t x).trans ?_)
      rw [integral_const_mul]
      calc _ = (2 * C * ∫ x, (1 + x ^ 2) ∂μ) * (1 + t ^ 2) := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    · exact (hg t).trans (le_mul_of_one_le_left ht (le_max_left _ _))

end Growth

section Passage

variable {V : ℕ → ℝ → ℝ}

/-- **The truncated mean passage time is subadditive in the level.** -/
private lemma truncated_passage_add_le (h2 : MemLp id 2 μ)
    (hV0 : ∀ t, V 0 t = 0) (hV : ∀ n t, V (n + 1) t = if 0 ≤ t then 1 + ∫ x, V n (t - x) ∂μ else 0)
    (hmono : ∀ n, Monotone (V n)) (hnn : ∀ n t, 0 ≤ V n t) (hle : ∀ n t, V n t ≤ n)
    (hsucc : ∀ n t, V n t ≤ V (n + 1) t) (n : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    V n (s + t) ≤ V n s + V n t := by
  induction n generalizing s t with
  | zero => simp [hV0]
  | succ n ih =>
    have hgr : ∀ t, |V n t| ≤ n * (1 + t ^ 2) := fun t ↦ by
      rw [abs_of_nonneg (hnn n t)]
      exact (hle n t).trans (le_mul_of_one_le_right n.cast_nonneg (by nlinarith [sq_nonneg t]))
    have hi := fun t ↦ integrable_comp_sub h2 (hmono n).measurable hgr t
    have h1 : ∫ x, V n (s + t - x) ∂μ ≤ ∫ x, (V n (s - x) + V n t) ∂μ := by
      refine integral_mono (hi _) ((hi s).add (integrable_const _)) fun x ↦ ?_
      rcases le_or_gt x s with hx | hx
      · have := ih (sub_nonneg.2 hx) ht
        rwa [show s - x + t = s + t - x by ring] at this
      · exact (hmono n (by linarith : s + t - x ≤ t)).trans (le_add_of_nonneg_left (hnn n _))
    rw [integral_add (hi s) (integrable_const _)] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    have h3 := hsucc n t
    rw [hV n (s + t), hV n s, ite_eq_left (add_nonneg hs ht), ite_eq_left hs]
    linarith

/-- **The overshoot of the truncated passage**: with `I` the mean of `μ` and `m = E[(x⁺)²]`, there
are functions `ρ` and `Q` (the mean and the second moment of the overshoot above `t` at the time
`σ(t) ∧ n`) with `I V_n(t) ≤ t + ρ(t)`, `ρ² ≤ Q` (written as `2 c ρ - c² ≤ Q` for every `c`) and
`∫_0^t ρ + Q(t) / 2 ≤ m V_n(t) / 2`. For `t < 0` the passage is at the time `0`. -/
private lemma exists_overshoot_bounds (h2 : MemLp id 2 μ)
    (hV0 : ∀ t, V 0 t = 0) (hV : ∀ n t, V (n + 1) t = if 0 ≤ t then 1 + ∫ x, V n (t - x) ∂μ else 0)
    (hmono : ∀ n, Monotone (V n)) (hnn : ∀ n t, 0 ≤ V n t) (hle : ∀ n t, V n t ≤ n) (n : ℕ) :
    ∃ ρ Q : ℝ → ℝ, (Measurable ρ ∧ ∃ C, ∀ t, |ρ t| ≤ C * (1 + t ^ 2)) ∧
      (Measurable Q ∧ ∃ C, ∀ t, |Q t| ≤ C * (1 + t ^ 2)) ∧ (∀ t, 0 ≤ ρ t) ∧
      (∀ t < 0, ρ t = -t) ∧ (∀ c t, 2 * c * ρ t - c ^ 2 ≤ Q t) ∧
      (∀ t, (∫ x, x ∂μ) * V n t ≤ t + ρ t) ∧
      ∀ t, (∫ y in 0..t, ρ y) + Q t / 2 ≤ (∫ x, max x 0 ^ 2 ∂μ) / 2 * V n t := by
  have hneg : ∀ {ρ : ℝ → ℝ}, (∀ t < 0, ρ t = -t) → ∀ t ≤ 0, ∫ y in 0..t, ρ y = -(t ^ 2 / 2) := by
    intro ρ hρ t ht
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_congr_ae (g := fun y ↦ -y)]
    · rw [intervalIntegral.integral_neg, integral_id]; ring
    · have h0 : ∀ᵐ y : ℝ, y ≠ 0 := by simp [ae_iff]
      filter_upwards [h0] with y hy hyt
      rw [Set.uIoc_of_le ht] at hyt
      exact hρ y (lt_of_le_of_ne hyt.2 hy)
  have hg1 : ∀ t : ℝ, |-t| ≤ 1 + t ^ 2 := fun t ↦ by
    rw [abs_neg, ← sq_abs]; nlinarith [sq_nonneg (|t| - 1), abs_nonneg t]
  have hg2 : ∀ t : ℝ, |t ^ 2| ≤ 1 + t ^ 2 := fun t ↦ by rw [abs_of_nonneg (sq_nonneg t)]; linarith
  have hid : Integrable (fun x : ℝ ↦ x) μ := h2.integrable one_le_two
  have hsqi : Integrable (fun x : ℝ ↦ max x 0 ^ 2) μ :=
    h2.integrable_sq.mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rcases le_total x 0 with h | h <;> simp [h, sq_nonneg])
  induction n with
  | zero =>
    refine ⟨fun t ↦ if 0 ≤ t then 0 else -t, fun t ↦ if 0 ≤ t then 0 else t ^ 2,
      ⟨Measurable.ite measurableSet_Ici measurable_const (by fun_prop), 1, fun t ↦ ?_⟩,
      ⟨Measurable.ite measurableSet_Ici measurable_const (by fun_prop), 1, fun t ↦ ?_⟩,
      fun t ↦ ?_, fun t ht ↦ ite_eq_right (not_le.2 ht), fun c t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · beta_reduce
      split_ifs
      · simp only [abs_zero]; positivity
      · rw [one_mul]; exact hg1 t
    · beta_reduce
      split_ifs
      · simp only [abs_zero]; positivity
      · rw [one_mul]; exact hg2 t
    · beta_reduce
      split_ifs with h <;> linarith
    · beta_reduce
      split_ifs with h
      · nlinarith [sq_nonneg c]
      · nlinarith [sq_nonneg (c + t)]
    · beta_reduce
      rw [hV0]
      split_ifs with h <;> linarith
    · beta_reduce
      rw [hV0]
      rcases le_or_gt 0 t with h | h
      · rw [ite_eq_left h, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun y hy ↦ ?_]
        · simp
        · rw [Set.uIcc_of_le h] at hy
          exact ite_eq_left hy.1
      · rw [hneg (fun t ht ↦ ite_eq_right (not_le.2 ht)) t h.le, ite_eq_right (not_le.2 h)]
        linarith
  | succ n ih =>
    obtain ⟨ρ, Q, ⟨hρm, Cρ, hρC⟩, ⟨hQm, CQ, hQC⟩, hρ0, hρn, hρQ, hA, hB⟩ := ih
    have hiρ := integrable_comp_sub h2 hρm hρC
    have hiQ := integrable_comp_sub h2 hQm hQC
    have hiV := integrable_comp_sub (C := n) h2 (hmono n).measurable fun t ↦ by
      rw [abs_of_nonneg (hnn n t)]
      exact (hle n t).trans (le_mul_of_one_le_right n.cast_nonneg (by nlinarith [sq_nonneg t]))
    have hρ'n : ∀ t < 0, (if 0 ≤ t then ∫ x, ρ (t - x) ∂μ else -t) = -t :=
      fun t ht ↦ ite_eq_right (not_le.2 ht)
    refine ⟨fun t ↦ if 0 ≤ t then ∫ x, ρ (t - x) ∂μ else -t,
      fun t ↦ if 0 ≤ t then ∫ x, Q (t - x) ∂μ else t ^ 2,
      quadratic_growth_ite h2 hρm hρC measurable_neg hg1,
      quadratic_growth_ite h2 hQm hQC (by fun_prop) hg2,
      fun t ↦ ?_, hρ'n, fun c t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
    · beta_reduce
      split_ifs with h
      · exact integral_nonneg fun x ↦ hρ0 _
      · linarith
    · beta_reduce
      split_ifs with h
      · have := integral_mono (((hiρ t).const_mul (2 * c)).sub (integrable_const (c ^ 2))) (hiQ t)
          fun x ↦ hρQ c (t - x)
        rw [integral_sub' ((hiρ t).const_mul _) (integrable_const _), integral_const_mul] at this
        simpa using this
      · nlinarith [sq_nonneg (c + t)]
    · beta_reduce
      rw [hV]
      split_ifs with h
      · have := integral_mono ((hiV t).const_mul (∫ x, x ∂μ))
          (((integrable_const t).sub hid).add (hiρ t)) fun x ↦ hA (t - x)
        rw [integral_const_mul, integral_add' ((integrable_const t).sub hid) (hiρ t),
          integral_sub' (integrable_const t) hid] at this
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at this
        linarith
      · linarith
    · beta_reduce
      rw [hV]
      rcases lt_or_ge t 0 with h | h
      · rw [hneg hρ'n t h.le, ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 h)]
        linarith
      rw [ite_eq_left h, ite_eq_left h]
      -- the integral over the level is exchanged with the first step
      have hprod : Integrable (Function.uncurry fun y x ↦ ρ (y - x))
          ((volume.restrict (Set.uIoc 0 t)).prod μ) := by
        have h1 : Integrable (fun y : ℝ ↦ Cρ * (2 * (1 + y ^ 2)))
            (volume.restrict (Set.uIoc 0 t)) :=
          (Continuous.integrableOn_uIoc (by fun_prop))
        exact (h1.mul_prod (integrable_one_add_sq h2)).mono'
          (hρm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ abs_comp_sub_le hρC p.1 p.2)
      have hswap : ∫ y in 0..t, (if 0 ≤ y then ∫ x, ρ (y - x) ∂μ else -y) =
          ∫ x, (∫ y in 0..t, ρ (y - x)) ∂μ := by
        rw [← intervalIntegral_integral_swap hprod]
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le h] at hy
        exact ite_eq_left hy.1
      have hi1 : Integrable (fun x ↦ ∫ y in 0..t, ρ (y - x)) μ := by
        simp only [intervalIntegral.integral_of_le h]
        rw [Set.uIoc_of_le h] at hprod
        exact hprod.integral_prod_right
      have hloc : ∀ a b, IntervalIntegrable ρ volume a b := fun a b ↦ by
        have h1 : IntervalIntegrable (fun y : ℝ ↦ Cρ * (1 + y ^ 2)) volume a b :=
          Continuous.intervalIntegrable (by fun_prop) a b
        exact h1.mono_fun hρm.aestronglyMeasurable
          (ae_of_all _ fun y ↦ (hρC y).trans (le_abs_self _))
      have hpt : ∀ x, (∫ y in 0..t, ρ (y - x)) + Q (t - x) / 2 ≤
          (∫ x, max x 0 ^ 2 ∂μ) / 2 * V n (t - x) + max x 0 ^ 2 / 2 := by
        intro x
        have h1 : ∫ y in 0..t, ρ (y - x) = (∫ y in 0..(t - x), ρ y) - ∫ y in 0..(-x), ρ y := by
          rw [intervalIntegral.integral_comp_sub_right, zero_sub,
            intervalIntegral.integral_interval_sub_left (hloc _ _) (hloc _ _)]
        have h3 : -(∫ y in 0..(-x), ρ y) ≤ max x 0 ^ 2 / 2 := by
          rcases le_total x 0 with hx | hx
          · have := intervalIntegral.integral_nonneg (μ := volume) (neg_nonneg.2 hx)
              fun y _ ↦ hρ0 y
            rw [max_eq_right hx]; linarith
          · rw [hneg hρn _ (neg_nonpos.2 hx), max_eq_left hx]; linarith
        have := hB (t - x)
        rw [h1]; linarith
      have hint := integral_mono (hi1.add ((hiQ t).div_const 2))
        (((hiV t).const_mul ((∫ x, max x 0 ^ 2 ∂μ) / 2)).add (hsqi.div_const 2)) hpt
      rw [integral_add' hi1 ((hiQ t).div_const 2),
        integral_add' ((hiV t).const_mul _) (hsqi.div_const 2), integral_const_mul,
        integral_div, integral_div] at hint
      rw [hswap]
      linarith

/-- Lorden's inequality for the solution of the truncated renewal equation. -/
private lemma mul_truncated_passage_le (h2 : MemLp id 2 μ) (hI : 0 < ∫ x, x ∂μ)
    (hV0 : ∀ t, V 0 t = 0) (hV : ∀ n t, V (n + 1) t = if 0 ≤ t then 1 + ∫ x, V n (t - x) ∂μ else 0)
    (hmono : ∀ n, Monotone (V n)) (hnn : ∀ n t, 0 ≤ V n t) (hle : ∀ n t, V n t ≤ n)
    (hsucc : ∀ n t, V n t ≤ V (n + 1) t) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (∫ x, x ∂μ) * V n b ≤ b + (∫ x, max x 0 ^ 2 ∂μ) / ∫ x, x ∂μ := by
  obtain ⟨ρ, Q, ⟨hρm, C, hC⟩, -, -, -, hρQ, hA, hB⟩ :=
    exists_overshoot_bounds h2 hV0 hV hmono hnn hle n
  set I := ∫ x, x ∂μ
  set m := ∫ x, max x 0 ^ 2 ∂μ
  have hm : 0 ≤ m := integral_nonneg fun x ↦ sq_nonneg _
  by_contra! hu
  set u := I * V n b - b with hu'
  have hu0 : m / I < u := by linarith
  have hu1 : 0 < u := (div_nonneg hm hI.le).trans_lt hu0
  have hVi : ∀ a c, IntervalIntegrable (V n) volume a c := fun a c ↦ (hmono n).intervalIntegrable
  -- `∫_0^b V_n ≥ b V_n(b) / 2` by subadditivity
  have h1 : b * V n b ≤ 2 * ∫ y in 0..b, V n y := by
    have e1 : ∫ y in 0..b, V n (b - y) = ∫ y in 0..b, V n y := by
      rw [intervalIntegral.integral_comp_sub_left]; simp
    have e2 : IntervalIntegrable (fun y ↦ V n (b - y)) volume 0 b := by
      simpa using ((hVi b 0).comp_sub_left b)
    have := intervalIntegral.integral_mono_on hb (intervalIntegrable_const (c := V n b))
      ((hVi 0 b).add e2) fun y hy ↦ by
        have := truncated_passage_add_le h2 hV0 hV hmono hnn hle hsucc n hy.1 (sub_nonneg.2 hy.2)
        rwa [add_sub_cancel] at this
    rw [intervalIntegral.integral_add (hVi 0 b) e2, e1] at this
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    linarith
  have h3 : I * (∫ y in 0..b, V n y) - b ^ 2 / 2 ≤ ∫ y in 0..b, ρ y := by
    have hloc : IntervalIntegrable ρ volume 0 b :=
      (Continuous.intervalIntegrable (u := fun y : ℝ ↦ C * (1 + y ^ 2)) (by fun_prop) 0 b).mono_fun
        hρm.aestronglyMeasurable (ae_of_all _ fun y ↦ (hC y).trans (le_abs_self _))
    have := intervalIntegral.integral_mono_on hb
      (((hVi 0 b).const_mul I).sub (continuous_id.intervalIntegrable 0 b)) hloc
      fun y _ ↦ by have := hA y; simp only [id]; linarith
    rw [intervalIntegral.integral_sub ((hVi 0 b).const_mul I)
      (continuous_id.intervalIntegrable 0 b), intervalIntegral.integral_const_mul] at this
    simp only [id, integral_id] at this
    linarith
  have h4 : u ^ 2 ≤ Q b := by nlinarith [hρQ u b, hA b]
  have h5 : m < u * I := (div_lt_iff₀ hI).1 hu0
  have h6 : 0 < V n b := by
    by_contra! h
    nlinarith
  nlinarith [hB b, mul_le_mul_of_nonneg_left h1 hI.le, mul_lt_mul_of_pos_right h5 h6]

end Passage

section Walk

/-- The renewal equation for the passage: `P(S_j ≤ t for all j ≤ k + 1)` from the first step. -/
private lemma measureReal_forall_le_succ (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).real {x | ∀ j ≤ k + 1, ∑ i ∈ Finset.range j, x i ≤ t} =
      ∫ y, (Measure.infinitePi fun _ : ℕ ↦ μ).real
        {x | ∀ j ≤ k, ∑ i ∈ Finset.range j, x i ≤ t - y} ∂μ := by
  have hA : MeasurableSet {q : ℝ × (ℕ → ℝ) | ∀ j ≤ k, ∑ i ∈ Finset.range j, q.2 i ≤ t - q.1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (by fun_prop) (by fun_prop)
  refine Eq.trans (congrArg _ ?_) (measureReal_infinitePi_eq_integral (μ := μ) hA)
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h j hj
    have := h (j + 1) (by omega)
    rw [Finset.sum_range_succ'] at this
    linarith
  · rintro h (_ | j) hj
    · simpa using ht
    · have := h j (by omega)
      rw [Finset.sum_range_succ']
      linarith

private lemma integrable_measureReal_comp_sub {E : ℝ → Set (ℕ → ℝ)} (hE : Monotone E) (t : ℝ) :
    Integrable (fun y ↦ (Measure.infinitePi fun _ : ℕ ↦ μ).real (E (t - y))) μ :=
  (integrable_const (1 : ℝ)).mono'
    ((Monotone.measurable (f := fun s ↦ (Measure.infinitePi fun _ : ℕ ↦ μ).real (E s))
      fun _ _ h ↦ measureReal_mono (hE h)).comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

private lemma monotone_setOf_forall_le (k : ℕ) :
    Monotone fun t : ℝ ↦ {x : ℕ → ℝ | ∀ j ≤ k, ∑ i ∈ Finset.range j, x i ≤ t} :=
  fun _ _ ht _ hx j hj ↦ (hx j hj).trans ht

/-- **Lorden's inequality** [Lor70, Theorem 1], for the first passage time `σ(b)` of a random walk
with i.i.d. steps of law `μ`, mean `I > 0` and a second moment above a level `b ≥ 0`:
`I E[σ(b) ∧ n] ≤ b + E[(x⁺)²] / I` for every `n`, with
`E[σ(b) ∧ n] = ∑_{k < n} P(S_j ≤ b for all j ≤ k)`. -/
theorem mul_sum_measureReal_walk_le_le (h2 : MemLp id 2 μ) (hI : 0 < ∫ x, x ∂μ) (n : ℕ) {b : ℝ}
    (hb : 0 ≤ b) :
    (∫ x, x ∂μ) * ∑ k ∈ Finset.range n, (Measure.infinitePi fun _ : ℕ ↦ μ).real
        {x | ∀ j ≤ k, ∑ i ∈ Finset.range j, x i ≤ b} ≤
      b + (∫ x, max x 0 ^ 2 ∂μ) / ∫ x, x ∂μ := by
  refine mul_truncated_passage_le (V := fun n t ↦ ∑ k ∈ Finset.range n,
    (Measure.infinitePi fun _ : ℕ ↦ μ).real {x | ∀ j ≤ k, ∑ i ∈ Finset.range j, x i ≤ t})
    h2 hI (by simp) (fun n t ↦ ?_)
    (fun n t t' ht ↦ Finset.sum_le_sum fun k _ ↦ measureReal_mono (monotone_setOf_forall_le k ht))
    (fun n t ↦ Finset.sum_nonneg fun k _ ↦ measureReal_nonneg)
    (fun n t ↦ (Finset.sum_le_sum fun k _ ↦ measureReal_le_one).trans (by simp))
    (fun n t ↦ by rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right measureReal_nonneg) n hb
  split_ifs with ht
  · rw [Finset.sum_range_succ', integral_finsetSum _ fun k _ ↦
        integrable_measureReal_comp_sub (monotone_setOf_forall_le k) t,
      Finset.sum_congr rfl fun k _ ↦ measureReal_forall_le_succ k ht, add_comm]
    simp [ht]
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [show {x : ℕ → ℝ | ∀ j ≤ k, ∑ i ∈ Finset.range j, x i ≤ t} = ∅ from
      Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ht (by simpa using hx 0 (Nat.zero_le _))]
    simp

/-- **The visits of a half-line against the first passage**: for `b ≥ 0` and `c` at least every
partial sum of `∑_{k ≥ 1} P(S_k < 0)`, the walk satisfies
`∑_{k < n} P(S_k ≤ b) ≤ ∑_{k < n} P(S_j ≤ b for all j ≤ k) + c`. -/
lemma sum_measureReal_walk_le_le {c : ℝ}
    (hc : ∀ n, ∑ k ∈ Finset.range n, (Measure.infinitePi fun _ : ℕ ↦ μ).real
      {x | ∑ i ∈ Finset.range (k + 1), x i < 0} ≤ c) (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∑ k ∈ Finset.range n, (Measure.infinitePi fun _ : ℕ ↦ μ).real
        {x | ∑ i ∈ Finset.range k, x i ≤ b} ≤
      ∑ k ∈ Finset.range n, (Measure.infinitePi fun _ : ℕ ↦ μ).real
        {x | ∀ j ≤ k, ∑ i ∈ Finset.range j, x i ≤ b} + c := by
  have hqm : ∀ k, Monotone fun t : ℝ ↦ {x : ℕ → ℝ | ∑ i ∈ Finset.range k, x i ≤ t} :=
    fun k _ _ ht _ hx ↦ le_trans hx ht
  have hqs : ∀ (k : ℕ) (t : ℝ), (Measure.infinitePi fun _ : ℕ ↦ μ).real
      {x | ∑ i ∈ Finset.range (k + 1), x i ≤ t} = ∫ y, (Measure.infinitePi fun _ : ℕ ↦ μ).real
        {x | ∑ i ∈ Finset.range k, x i ≤ t - y} ∂μ := fun k t ↦ by
    have hA : MeasurableSet {q : ℝ × (ℕ → ℝ) | ∑ i ∈ Finset.range k, q.2 i ≤ t - q.1} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    refine Eq.trans (congrArg _ ?_) (measureReal_infinitePi_eq_integral (μ := μ) hA)
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [Finset.sum_range_succ', le_sub_iff_add_le]
  have hc0 : 0 ≤ c := by simpa using hc 0
  induction n generalizing b with
  | zero => simpa using hc0
  | succ n ih =>
    have hi1 := fun k ↦ integrable_measureReal_comp_sub (μ := μ) (hqm k) b
    have hi2 := fun k ↦ integrable_measureReal_comp_sub (μ := μ) (monotone_setOf_forall_le k) b
    rw [Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_congr rfl fun k _ ↦ hqs k b,
      Finset.sum_congr rfl fun k _ ↦ measureReal_forall_le_succ k hb,
      ← integral_finsetSum _ fun k _ ↦ hi1 k, ← integral_finsetSum _ fun k _ ↦ hi2 k]
    have h := integral_mono (integrable_finsetSum (Finset.range n) fun k _ ↦ hi1 k)
      ((integrable_finsetSum (Finset.range n) fun k _ ↦ hi2 k).add (integrable_const c))
      fun y ↦ by
        rcases le_or_gt 0 (b - y) with hy | hy
        · exact ih hy
        · -- below `0`, the walk has to come back below `0`
          refine le_trans ?_ (le_add_of_nonneg_left
            (Finset.sum_nonneg fun k _ ↦ measureReal_nonneg))
          refine le_trans ?_ (hc (n - 1))
          rcases n with _ | n
          · simp
          rw [Finset.sum_range_succ', Nat.add_sub_cancel]
          simp only [Finset.range_zero, Finset.sum_empty, not_le.2 hy, Set.ofPred_false,
            measureReal_empty, add_zero]
          exact Finset.sum_le_sum fun k _ ↦ measureReal_mono fun x hx ↦ lt_of_le_of_lt hx hy
    rw [integral_add' (integrable_finsetSum _ fun k _ ↦ hi2 k) (integrable_const c)] at h
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    have h0 : (Measure.infinitePi fun _ : ℕ ↦ μ).real {x | ∑ i ∈ Finset.range 0, x i ≤ b} =
        (Measure.infinitePi fun _ : ℕ ↦ μ).real
          {x | ∀ j ≤ 0, ∑ i ∈ Finset.range j, x i ≤ b} := by simp
    rw [h0]
    linarith

end Walk

end Incognita
