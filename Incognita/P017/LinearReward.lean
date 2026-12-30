/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.LikelihoodClock
public import Incognita.P017.Pulled
public import LMLExplore.MeasureTheory.Function.ConditionalExpectation.SetIntegral
public import Mathlib.Algebra.Order.Chebyshev
public import TauCeti.MeasureTheory.VectorMeasure.RiemannSums

/-! # Linear combinations of the rewards of a limit policy

For a limit policy with the rewards `χ` and the clocks `ω`, `M = ∑_l c_l χ_l` is a continuous
martingale with the bracket `∑_l c_l² ω_l` (`Incognita.P001.martingale_linear_and_sq_sub`). For a
bounded Lipschitz function `g` and `Φ(x) = ∫_0^x (x - t) g(t) dt`, so that `Φ'' = g`:

* `integral_dynkin`: `E[Φ(M(b) - M(a))] = ½ E[∑_l c_l² ∫_{(a, b]} g(M(s) - M(a)) dω_l(s)]`, by a
  second-order Taylor expansion on a grid, without a stochastic integral;
* `ae_clockMeasure_level_eq_zero`: the clock of an arm with `c_l ≠ 0` does not run at the times at
  which `M` is at a given level, by this formula for tents (there is no local time);
* `ae_eq_zero_of_nonneg`: almost surely, if `M ≥ 0` up to the time `r` then `M(r) = 0`.

These are steps of the proof of [INC-P017, Lemma `lem:spider`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

variable {g : ℝ → ℝ} {K : ℝ}

/-- The Taylor expansion of order two of `Φ_g(x) = ∫_0^x (x - y) g(y) dy`, whose second derivative
is `g`, for a Lipschitz function `g`. -/
lemma abs_taylor_le (hg : ∀ x y, |g x - g y| ≤ K * |x - y|) (x y : ℝ) :
    |(∫ t in (0 : ℝ)..y, (y - t) * g t) - (∫ t in (0 : ℝ)..x, (x - t) * g t) -
      (∫ t in (0 : ℝ)..x, g t) * (y - x) - g x * (y - x) ^ 2 / 2| ≤ K * |y - x| ^ 3 := by
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (hg 1 0)
  have hc : Continuous g := (LipschitzWith.of_dist_le' hg).continuous
  have hi : ∀ (h : ℝ → ℝ) (a b : ℝ), Continuous h → IntervalIntegrable h volume a b :=
    fun h a b hh ↦ hh.intervalIntegrable a b
  have h1 : (∫ t in (0 : ℝ)..y, (y - t) * g t) - (∫ t in (0 : ℝ)..x, (x - t) * g t) -
      (∫ t in (0 : ℝ)..x, g t) * (y - x) = ∫ t in x..y, (y - t) * g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := x) (hi _ _ _ (by fun_prop))
      (hi _ _ _ (by fun_prop)), ← intervalIntegral.integral_mul_const]
    have : ∫ t in (0 : ℝ)..x, (y - t) * g t =
        (∫ t in (0 : ℝ)..x, (x - t) * g t) + ∫ t in (0 : ℝ)..x, g t * (y - x) := by
      rw [← intervalIntegral.integral_add (hi _ _ _ (by fun_prop)) (hi _ _ _ (by fun_prop))]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [this]
    ring
  have h2 : g x * (y - x) ^ 2 / 2 = ∫ t in x..y, (y - t) * g x := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (by simp) (by simp)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  rw [h1, h2, ← intervalIntegral.integral_sub (hi _ _ _ (by fun_prop)) (hi _ _ _ (by fun_prop))]
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
    (f := fun t ↦ (y - t) * g t - (y - t) * g x) (C := |y - x| * (K * |y - x|)) fun t ht ↦ by
      have ht' := Set.uIoc_subset_uIcc ht
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (Set.abs_sub_right_of_mem_uIcc ht')
        ((hg t x).trans (mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc ht') hK))
        (abs_nonneg _) (abs_nonneg _)
  rw [Real.norm_eq_abs] at h3
  exact h3.trans_eq (by ring)

/-- `|Φ_g(x)| ≤ K x²` when `|g| ≤ K`. -/
lemma abs_integral_sub_mul_le (hg : ∀ x, |g x| ≤ K) (x : ℝ) :
    |∫ t in (0 : ℝ)..x, (x - t) * g t| ≤ K * x ^ 2 := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hg 0)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (f := fun t ↦ (x - t) * g t) (C := |x| * K) fun t ht ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul ?_ (hg t) (abs_nonneg _) (abs_nonneg _)
      simpa using Set.abs_sub_right_of_mem_uIcc (Set.uIoc_subset_uIcc ht)
  rw [Real.norm_eq_abs, sub_zero] at h
  exact h.trans_eq (by rw [mul_right_comm, abs_mul_abs_self]; ring)

/-- Riemann sums of a continuous function against a finite measure on `[0, 1]`, at the left ends of
the cells `(t_i, t_{i+1}]` of a grid of `(a, b]`: the case of `[0, 1]` of
`MeasureTheory.VectorMeasure.tendsto_sum_tagged_Ioc`. -/
lemma tendsto_sum_mul_measureReal_Ioc (μ : Measure I) [IsFiniteMeasure μ] {f : I → ℝ}
    (hf : Continuous f) {a b : I} {t : ℕ → ℕ → I} (h0 : ∀ n, t n 0 = a)
    (h1 : ∀ n, t n (n + 1) = b) (hmono : ∀ n, Monotone (t n))
    (hmesh : ∀ n, ∀ i ≤ n, (t n (i + 1) : ℝ) - t n i ≤ 1 / ((n : ℝ) + 1)) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), f (t n i) * μ.real (Set.Ioc (t n i) (t n (i + 1))))
      atTop (𝓝 (∫ s in Set.Ioc a b, f s ∂μ)) := by
  have he : MeasurableEmbedding (Subtype.val : I → ℝ) := .subtypeVal measurableSet_Icc
  have hpre : ∀ u v : I, (Subtype.val : I → ℝ) ⁻¹' Set.Ioc (u : ℝ) v = Set.Ioc u v := fun _ _ ↦ rfl
  have : IsFiniteMeasure (μ.map Subtype.val).toSignedMeasure.variation := by
    rw [Measure.variation_toSignedMeasure]; infer_instance
  have h := VectorMeasure.tendsto_sum_tagged_Ioc (μ := (μ.map Subtype.val).toSignedMeasure)
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip)
    (f := fun x ↦ f (Set.projIcc 0 1 zero_le_one x)) (a := a) (b := b)
    (hf.comp continuous_projIcc).continuousOn (n := fun n ↦ n + 1) (τ := fun n i ↦ (t n i : ℝ))
    (ξ := fun n i ↦ (t n i : ℝ)) (fun n i j hij ↦ hmono n hij) (fun n ↦ by rw [h0])
    (fun n ↦ by rw [h1]) (fun n i _ ↦ ⟨le_rfl, hmono n i.le_succ⟩)
    (fun n i hi ↦ hmesh n i (Nat.lt_succ_iff.1 hi)) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [VectorMeasure.setIntegral_toSignedMeasure measurableSet_Ioc, he.setIntegral_map, hpre] at h
  simpa [Measure.toSignedMeasure_apply_measurable, measureReal_def, he.map_apply, hpre,
    mul_comm] using h

/-- A grid of `[a, b]` with `n + 1` cells of length at most `1 / (n + 1)`. -/
lemma exists_grid {a b : I} (hab : a ≤ b) : ∃ t : ℕ → ℕ → I, (∀ n, t n 0 = a) ∧
    (∀ n, t n (n + 1) = b) ∧ (∀ n, Monotone (t n)) ∧
    ∀ n, ∀ i ≤ n, (t n (i + 1) : ℝ) - t n i ≤ 1 / ((n : ℝ) + 1) := by
  have hab' : (0 : ℝ) ≤ b - a := sub_nonneg.2 hab
  refine ⟨fun n i ↦ Set.projIcc 0 1 zero_le_one ((a : ℝ) + (b - a) * (i / (n + 1))), fun n ↦ ?_,
    fun n ↦ ?_, fun n i j hij ↦ Set.monotone_projIcc _ (by gcongr), fun n i hi ↦ ?_⟩
  · simp
  · simp [div_self (by positivity : (n : ℝ) + 1 ≠ 0)]
  · have h : ∀ j ≤ n + 1, (Set.projIcc (0 : ℝ) 1 zero_le_one ((a : ℝ) + (b - a) * (j / (n + 1))) :
        ℝ) = (a : ℝ) + (b - a) * (j / (n + 1)) := fun j hj ↦ by
      have h1 : (j : ℝ) / (n + 1) ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast hj)
      have h0 : (0 : ℝ) ≤ j / (n + 1) := by positivity
      rw [Set.projIcc_of_mem zero_le_one ⟨by nlinarith [a.property.1], by
        nlinarith [b.property.2]⟩]
    rw [h _ (by omega), h _ (by omega)]
    have : (a : ℝ) + (b - a) * ((i + 1 : ℕ) / (n + 1)) - (a + (b - a) * (i / (n + 1))) =
        (b - a) * (1 / (n + 1)) := by push_cast; ring
    rw [this]
    exact mul_le_of_le_one_left (by positivity) (by linarith [a.property.1, b.property.2])

variable {α : Type*} [Fintype α] [DecidableEq α] {R : Measure (Omega α)} {M B : I → Omega α → ℝ}

/-- A linear combination of the rewards is square integrable. It is a martingale with the bracket
`∑_l c_l² ω_l` by `Incognita.P001.martingale_linear_and_sq_sub`. -/
lemma memLp_linear (hR : IsLimitPolicy α R) (c : α → ℝ) (s : I) :
    MemLp (fun p : Omega α ↦ ∑ l, c l * p.1 s l) 2 R :=
  memLp_finsetSum _ fun l _ ↦ ((memLp_two_iff_integrable_sq (Continuous.measurable
    (by fun_prop)).aestronglyMeasurable).2 (integrable_sq_reward hR l s)).const_mul (c l)

omit [DecidableEq α] in
/-- The increments of a square integrable martingale are uncorrelated with the past. -/
lemma integral_sub_mul_eq_zero_of_memLp [IsProbabilityMeasure R]
    (hM : Martingale M (filtration α) R) (hM2 : ∀ s, MemLp (M s) 2 R) {u v : I} (huv : u ≤ v)
    {Z : Omega α → ℝ} (hZ : StronglyMeasurable[filtration α u] Z) (hZ2 : MemLp Z 2 R) :
    ∫ p, (M v p - M u p) * Z p ∂R = 0 := by
  have h := LMLExplore.integral_mul_eq_zero_of_forall_setIntegral_eq_zero ((filtration α).le u)
    ((hM.integrable v).sub (hM.integrable u)) (fun s hs ↦ by
      simp only [Pi.sub_apply]
      rw [integral_sub (hM.integrable v).integrableOn (hM.integrable u).integrableOn,
        hM.setIntegral_eq huv hs, sub_self]) hZ.aestronglyMeasurable
  simpa [mul_comm] using h (hZ2.integrable_mul ((hM2 v).sub (hM2 u)))

/-- The third moments of the increments of a linear combination of the rewards. -/
lemma exists_integral_abs_linear_pow_le [Nontrivial α] (hR : IsLimitPolicy α R) (c : α → ℝ)
    (hM : ∀ s p, M s p = ∑ l, c l * p.1 s l) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : I, u ≤ v →
      Integrable (fun p : Omega α ↦ |M v p - M u p| ^ 3) R ∧
      ∫ p, |M v p - M u p| ^ 3 ∂R ≤ C * √((v : ℝ) - u) ^ 3 := by
  have := hR.isProbabilityMeasure
  obtain ⟨C₄, hC₄⟩ := Incognita.P001.limitPolicy_fourth_moment
  set N : ℝ := (Fintype.card α : ℝ)
  set C : ℝ := N ^ 3 * ∑ l, c l ^ 4 * |C₄|
  have hC : 0 ≤ C := by positivity
  refine ⟨1 + C, by linarith, fun u v huv ↦ ?_⟩
  have hD : ∀ p, M v p - M u p = ∑ l, c l * (p.1 v l - p.1 u l) := fun p ↦ by
    simp only [hM, mul_sub, Finset.sum_sub_distrib]
  simp only [hD]
  set D : Omega α → ℝ := fun p ↦ ∑ l, c l * (p.1 v l - p.1 u l)
  have hDm : Measurable D := Continuous.measurable (by fun_prop)
  have he : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x ↦ Even.pow_abs (by decide) x
  have hbd : ∀ p, D p ^ 4 ≤ N ^ 3 * ∑ l, c l ^ 4 * (p.1 v l - p.1 u l) ^ 4 := fun p ↦ by
    have h1 := pow_sum_div_card_le_sum_pow (s := Finset.univ)
      (f := fun l ↦ |c l * (p.1 v l - p.1 u l)|) (fun _ _ ↦ abs_nonneg _) 3
    rw [Finset.card_univ, div_le_iff₀' (by positivity)] at h1
    calc D p ^ 4 = |D p| ^ 4 := (he _).symm
      _ ≤ (∑ l, |c l * (p.1 v l - p.1 u l)|) ^ 4 := by gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := h1.trans_eq (by simp only [Nat.reduceAdd, he, mul_pow, N])
  have h4 : ∀ l, Integrable (fun p : Omega α ↦ c l ^ 4 * (p.1 v l - p.1 u l) ^ 4) R := fun l ↦
    (hC₄ α R hR l u v huv).1.const_mul _
  have hsum := (integrable_finsetSum Finset.univ fun l _ ↦ h4 l).const_mul (N ^ 3)
  have hD4 : Integrable (fun p ↦ D p ^ 4) R := hsum.mono' (hDm.pow_const 4).aestronglyMeasurable
    (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hbd p)
  have hD4le : ∫ p, D p ^ 4 ∂R ≤ C * ((v : ℝ) - u) ^ 2 := by
    refine (integral_mono hD4 hsum hbd).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun l _ ↦ h4 l, mul_assoc, Finset.sum_mul]
    gcongr with l
    rw [integral_const_mul, mul_assoc]
    gcongr
    exact (hC₄ α R hR l u v huv).2.trans (by gcongr; exact le_abs_self _)
  rcases huv.eq_or_lt with rfl | hlt
  · simp
  have hh : 0 < (v : ℝ) - u := sub_pos.2 (Subtype.coe_lt_coe.2 hlt)
  set s := √((v : ℝ) - u)
  have hs : 0 < s := Real.sqrt_pos.2 hh
  have hle : ∀ p, |D p| ^ 3 ≤ s ^ 3 + s⁻¹ * D p ^ 4 := fun p ↦ by
    have h0 := abs_nonneg (D p)
    rw [← he]
    rw [inv_mul_eq_div, ← sub_le_iff_le_add', le_div_iff₀ hs]
    nlinarith [mul_nonneg (sq_nonneg (|D p| - s))
      (by positivity : 0 ≤ |D p| ^ 2 + |D p| * s + s ^ 2),
      mul_nonneg h0 (pow_nonneg hs.le 3)]
  have hdom : Integrable (fun p ↦ s ^ 3 + s⁻¹ * D p ^ 4) R :=
    (integrable_const (s ^ 3)).add (hD4.const_mul s⁻¹)
  have h3 : Integrable (fun p ↦ |D p| ^ 3) R := hdom.mono'
    (hDm.abs.pow_const 3).aestronglyMeasurable
    (ae_of_all _ fun p ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hle p)
  refine ⟨h3, (integral_mono h3 hdom hle).trans ?_⟩
  rw [integral_add (integrable_const _) (hD4.const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  rw [← Real.sq_sqrt hh.le] at hD4le
  have h5 : s⁻¹ * ∫ p, D p ^ 4 ∂R ≤ C * s ^ 3 :=
    (mul_le_mul_of_nonneg_left hD4le (inv_nonneg.2 hs.le)).trans_eq (by
      field_simp; exact mul_comm _ _)
  linarith

/-- One step of Dynkin's formula, for `Φ(x) = ∫_0^x (x - t) g(t) dt`. -/
lemma exists_abs_integral_step_le [Nontrivial α] (hR : IsLimitPolicy α R) (c : α → ℝ)
    (hM : ∀ s p, M s p = ∑ l, c l * p.1 s l) (hB : ∀ s p, B s p = ∑ l, c l ^ 2 * p.2 s l)
    {g : ℝ → ℝ} {K : ℝ} (hgK : ∀ x, |g x| ≤ K) (hgL : ∀ x y, |g x - g y| ≤ K * |x - y|)
    {Φ : ℝ → ℝ} (hΦ : ∀ x, Φ x = ∫ t in (0 : ℝ)..x, (x - t) * g t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a u v : I, a ≤ u → u ≤ v →
      Integrable (fun p ↦ Φ (M v p - M a p)) R ∧
      Integrable (fun p ↦ g (M u p - M a p) * (B v p - B u p)) R ∧
      |∫ p, Φ (M v p - M a p) ∂R - ∫ p, Φ (M u p - M a p) ∂R -
          (∫ p, g (M u p - M a p) * (B v p - B u p) ∂R) / 2| ≤ C * √((v : ℝ) - u) ^ 3 := by
  have := hR.isProbabilityMeasure
  have hK : 0 ≤ K := (abs_nonneg _).trans (hgK 0)
  have hgc : Continuous g := (LipschitzWith.of_dist_le' hgL).continuous
  obtain ⟨C, hC, hmom⟩ := exists_integral_abs_linear_pow_le hR c hM
  obtain ⟨m1, m2⟩ : Martingale M (filtration α) R ∧
      Martingale (fun s p ↦ M s p ^ 2 - B s p) (filtration α) R := by
    simpa only [← hM, ← hB] using Incognita.P001.martingale_linear_and_sq_sub hR c
  have hM2 : ∀ s, MemLp (M s) 2 R := fun s ↦ by simpa only [← hM] using memLp_linear hR c s
  have hN2 : ∀ u v, MemLp (fun p ↦ M v p - M u p) 2 R := fun u v ↦ (hM2 v).sub (hM2 u)
  have hNs : ∀ {a u}, a ≤ u → StronglyMeasurable[filtration α u] fun p ↦ M u p - M a p :=
    fun hau ↦ (m1.stronglyMeasurable _).sub
      ((m1.stronglyMeasurable _).mono ((filtration α).mono hau))
  -- `Φ` and its derivative
  set G : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
  have hGc : Continuous G :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hgc.intervalIntegrable _ _) 0
  have hGb : ∀ x, |G x| ≤ K * |x| := fun x ↦ by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (f := g)
      (C := K) fun t _ ↦ hgK t
  have hΦc : Continuous Φ := by
    rw [funext hΦ]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (by fun_prop) continuous_id
  have hΦi : ∀ u v, Integrable (fun p ↦ Φ (M v p - M u p)) R := fun u v ↦
    ((hN2 u v).integrable_sq.const_mul K).mono'
      (hΦc.comp_aestronglyMeasurable (hN2 u v).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by rw [hΦ]; exact abs_integral_sub_mul_le hgK _)
  refine ⟨K * C, by positivity, fun a u v hau huv ↦ ⟨hΦi a v, ?_⟩⟩
  have hBi : ∀ s, Integrable (B s) R := fun s ↦
    ((hM2 s).integrable_sq.sub (m2.integrable s)).congr (ae_of_all _ fun p ↦ by simp)
  have hgs := hgc.comp_stronglyMeasurable (hNs hau)
  have hgm := (hgs.mono ((filtration α).le u)).aestronglyMeasurable (μ := R)
  have hgb : ∀ᵐ p ∂R, ‖g (M u p - M a p)‖ ≤ K := ae_of_all _ fun p ↦ hgK _
  have hG2 : MemLp (fun p ↦ G (M u p - M a p)) 2 R := ((hN2 a u).const_mul K).mono
    (hGc.comp_aestronglyMeasurable (hN2 a u).aestronglyMeasurable) (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, norm_mul, Real.norm_of_nonneg hK]; exact hGb _)
  have hMg : MemLp (fun p ↦ M u p * g (M u p - M a p)) 2 R :=
    ((hM2 u).const_mul K).mono ((hM2 u).aestronglyMeasurable.mul hgm) (ae_of_all _ fun p ↦ by
      rw [norm_mul, norm_mul, mul_comm, Real.norm_of_nonneg hK]
      exact mul_le_mul_of_nonneg_right (hgK _) (norm_nonneg _))
  -- the first-order terms are centred
  have h1 := integral_sub_mul_eq_zero_of_memLp m1 hM2 huv (hGc.comp_stronglyMeasurable (hNs hau))
    hG2
  have h2 : ∫ p, (M v p - M u p) * (M u p * g (M u p - M a p)) ∂R = 0 :=
    integral_sub_mul_eq_zero_of_memLp m1 hM2 huv ((m1.stronglyMeasurable u).mul hgs) hMg
  have h3 := Incognita.Martingale.integral_sub_mul_eq_zero m2 huv hgs fun p ↦ hgK _
  have i0 : Integrable (fun p ↦ g (M u p - M a p) * (B v p - B u p)) R :=
    ((hBi v).sub (hBi u)).bdd_mul hgm hgb
  have i1 : Integrable (fun p ↦ (M v p - M u p) * G (M u p - M a p)) R :=
    (hN2 u v).integrable_mul hG2
  have i2 : Integrable (fun p ↦ (M v p - M u p) * (M u p * g (M u p - M a p))) R :=
    (hN2 u v).integrable_mul hMg
  have i3 : Integrable (fun p ↦ (M v p ^ 2 - B v p - (M u p ^ 2 - B u p)) *
      g (M u p - M a p)) R := ((m2.integrable v).sub (m2.integrable u)).mul_bdd hgm hgb
  have h4 : ∫ p, Φ (M v p - M a p) ∂R - ∫ p, Φ (M u p - M a p) ∂R -
      (∫ p, g (M u p - M a p) * (B v p - B u p) ∂R) / 2 =
      ∫ p, (Φ (M v p - M a p) - Φ (M u p - M a p) -
        G (M u p - M a p) * ((M v p - M a p) - (M u p - M a p)) -
        g (M u p - M a p) * ((M v p - M a p) - (M u p - M a p)) ^ 2 / 2) ∂R := by
    have e : ∫ p, _ ∂R = _ := (integral_sub ((((((hΦi a v).sub (hΦi a u)).sub
      (i0.div_const 2)).sub i1).add i2)) (i3.div_const 2))
    rw [integral_add' ((((hΦi a v).sub (hΦi a u)).sub (i0.div_const 2)).sub i1) i2,
      integral_sub' (((hΦi a v).sub (hΦi a u)).sub (i0.div_const 2)) i1,
      integral_sub' ((hΦi a v).sub (hΦi a u)) (i0.div_const 2),
      integral_sub' (hΦi a v) (hΦi a u), integral_div, integral_div, h1, h2, h3] at e
    simp only [sub_zero, add_zero, zero_div] at e
    rw [← e]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  refine ⟨i0, ?_⟩
  rw [h4, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hmom u v huv).1.const_mul K) (ae_of_all _ fun p ↦ ?_)).trans
    ?_
  · have := abs_taylor_le hgL (M u p - M a p) (M v p - M a p)
    rwa [← hΦ, ← hΦ, show |M v p - M a p - (M u p - M a p)| = |M v p - M u p| by ring_nf] at this
  · rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hmom u v huv).2 hK

/-- **Dynkin's formula** for `M = ∑_l c_l χ_l`, a martingale with the bracket `∑_l c_l² ω_l`:
`E[Φ(M(b) - M(a))] = ½ E[∑_l c_l² ∫_{(a, b]} g(M(s) - M(a)) dω_l(s)]` for a bounded Lipschitz
function `g` and `Φ(x) = ∫_0^x (x - t) g(t) dt`, that is, `Φ'' = g` and `Φ(0) = Φ'(0) = 0`. -/
lemma integral_dynkin [Nontrivial α] (hR : IsLimitPolicy α R) (c : α → ℝ)
    (hM : ∀ s p, M s p = ∑ l, c l * p.1 s l) {g : ℝ → ℝ} {K : ℝ} (hgK : ∀ x, |g x| ≤ K)
    (hgL : ∀ x y, |g x - g y| ≤ K * |x - y|)
    {Φ : ℝ → ℝ} (hΦ : ∀ x, Φ x = ∫ t in (0 : ℝ)..x, (x - t) * g t) {a b : I} (hab : a ≤ b) :
    Integrable (fun p : Omega α ↦
        ∑ l, c l ^ 2 * ∫ s in Set.Ioc a b, g (M s p - M a p) ∂clockMeasure p.2 l) R ∧
      Integrable (fun p ↦ Φ (M b p - M a p)) R ∧ ∫ p, Φ (M b p - M a p) ∂R =
        (∫ p, ∑ l, c l ^ 2 * ∫ s in Set.Ioc a b, g (M s p - M a p) ∂clockMeasure p.2 l ∂R) / 2 := by
  have := hR.isProbabilityMeasure
  have hK : 0 ≤ K := (abs_nonneg _).trans (hgK 0)
  have hgc : Continuous g := (LipschitzWith.of_dist_le' hgL).continuous
  let B : I → Omega α → ℝ := fun s p ↦ ∑ l, c l ^ 2 * p.2 s l
  obtain ⟨C, hC, hstep⟩ := exists_abs_integral_step_le hR c hM (B := B) (fun _ _ ↦ rfl) hgK hgL hΦ
  obtain ⟨t, h0, h1, hmono, hmesh⟩ := exists_grid hab
  have hst := fun n i ↦ hstep a (t n i) (t n (i + 1))
    ((h0 n).symm.le.trans (hmono n (Nat.zero_le i))) (hmono n (Nat.le_succ i))
  set S : ℕ → Omega α → ℝ := fun n p ↦ ∑ i ∈ Finset.range (n + 1),
    g (M (t n i) p - M a p) * (B (t n (i + 1)) p - B (t n i) p)
  have hSi : ∀ n, Integrable (S n) R := fun n ↦ integrable_finsetSum _ fun i _ ↦ (hst n i).2.1
  have hSlim : ∀ᵐ p ∂R, Tendsto (fun n ↦ S n p) atTop
      (𝓝 (∑ l, c l ^ 2 * ∫ s in Set.Ioc a b, g (M s p - M a p) ∂clockMeasure p.2 l)) := by
    filter_upwards [hR.ae_mem] with p hp
    have hpath : Continuous fun s ↦ g (M s p - M a p) := by simp only [hM]; fun_prop
    have hl : ∀ l, Tendsto (fun n ↦ c l ^ 2 * ∑ i ∈ Finset.range (n + 1), g (M (t n i) p - M a p) *
        (clockMeasure p.2 l).real (Set.Ioc (t n i) (t n (i + 1)))) atTop
        (𝓝 (c l ^ 2 * ∫ s in Set.Ioc a b, g (M s p - M a p) ∂clockMeasure p.2 l)) := fun l ↦ by
      have : IsFiniteMeasure (clockMeasure p.2 l) :=
        ⟨by rw [clockMeasure_univ hp.2]; exact ENNReal.ofReal_lt_top⟩
      exact (tendsto_sum_mul_measureReal_Ioc _ hpath h0 h1 hmono hmesh).const_mul _
    refine (tendsto_finsetSum _ fun l _ ↦ hl l).congr fun n ↦ ?_
    simp only [S, B, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [measureReal_def, clockMeasure_Ioc (hp.2.1 l), ENNReal.toReal_ofReal
      (sub_nonneg.2 (hp.2.1 l (hmono n (Nat.le_succ i))))]
    ring
  have hSb : ∀ n, ∀ᵐ p ∂R, ‖S n p‖ ≤ K * ∑ l, c l ^ 2 := fun n ↦ by
    filter_upwards [hR.ae_mem] with p hp
    have hBm : ∀ {u v}, u ≤ v → B u p ≤ B v p := fun huv ↦ by
      simp only [B]; gcongr with l; exact hp.2.1 l huv
    calc ‖S n p‖ ≤ ∑ i ∈ Finset.range (n + 1), K * (B (t n (i + 1)) p - B (t n i) p) := by
          refine norm_sum_le_of_le _ fun i _ ↦ ?_
          have h2 := sub_nonneg.2 (hBm (hmono n (Nat.le_succ i)))
          rw [norm_mul, Real.norm_of_nonneg h2]
          exact mul_le_mul_of_nonneg_right (hgK _) h2
      _ = K * (B b p - B a p) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub fun i ↦ B (t n i) p, h0, h1]
      _ ≤ K * (B 1 p - B 0 p) := by
          gcongr <;> exact hBm (by first | exact unitInterval.le_one' | exact unitInterval.nonneg')
      _ ≤ _ := by
          simp only [B, hp.2.2.1, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
          gcongr with l
          exact mul_le_of_le_one_right (sq_nonneg _) (mem_Icc_of_mem_allocations α hp.2 1 l).2
  have hLi := (integrable_const (μ := R) (K * ∑ l, c l ^ 2)).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hSi n).aestronglyMeasurable) hSlim)
    (by filter_upwards [hSlim, ae_all_iff.2 hSb] with p h1 h2 using le_of_tendsto' h1.norm h2)
  refine ⟨hLi, (hstep a b b hab le_rfl).1, ?_⟩
  have hlim := (tendsto_integral_of_dominated_convergence _ (fun n ↦ (hSi n).aestronglyMeasurable)
    (integrable_const _) hSb hSlim).div_const 2
  -- the telescopic sum
  have herr : ∀ n : ℕ, ‖∫ p, Φ (M b p - M a p) ∂R - (∫ p, S n p ∂R) / 2‖ ≤
      C * √(1 / ((n : ℝ) + 1)) := fun n ↦ by
    have htel : ∫ p, Φ (M b p - M a p) ∂R - (∫ p, S n p ∂R) / 2 = ∑ i ∈ Finset.range (n + 1),
        (∫ p, Φ (M (t n (i + 1)) p - M a p) ∂R - ∫ p, Φ (M (t n i) p - M a p) ∂R -
          (∫ p, g (M (t n i) p - M a p) * (B (t n (i + 1)) p - B (t n i) p) ∂R) / 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub fun i ↦ ∫ p, Φ (M (t n i) p - M a p) ∂R, h0,
        h1, show ∫ p, Φ (M a p - M a p) ∂R = 0 by simp [hΦ], sub_zero, ← Finset.sum_div,
        integral_finsetSum _ fun i _ ↦ (hst n i).2.1]
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [htel]
    calc _ ≤ ∑ i ∈ Finset.range (n + 1), C * √(1 / ((n : ℝ) + 1)) ^ 3 := by
          refine norm_sum_le_of_le _ fun i hi ↦ (hst n i).2.2.trans ?_
          gcongr
          exact hmesh n i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      _ = _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ, Real.sq_sqrt hn.le]
          push_cast
          field_simp
  have h2 := squeeze_zero_norm herr (by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt.const_mul C)
  have h3 := h2.add hlim
  simp only [sub_add_cancel, zero_add] at h3
  exact tendsto_nhds_unique tendsto_const_nhds h3

/-- The clock of an arm `l` with `c_l ≠ 0` does not run at the times `s > a` at which
`∑_k c_k χ_k(s) = ∑_k c_k χ_k(a)`. -/
lemma ae_clockMeasure_level_eq_zero [Nontrivial α] (hR : IsLimitPolicy α R) (c : α → ℝ) (a : I) :
    ∀ᵐ p ∂R, ∀ l, c l ≠ 0 → clockMeasure p.2 l
      (Set.Ioc a 1 ∩ {s | ∑ k, c k * p.1 s k = ∑ k, c k * p.1 a k}) = 0 := by
  have := hR.isProbabilityMeasure
  let M : I → Omega α → ℝ := fun s p ↦ ∑ k, c k * p.1 s k
  -- the tents `g_n`, which decrease to the indicator of `0`
  let g : ℕ → ℝ → ℝ := fun n x ↦ max 0 (1 - n * |x|)
  have hg0 : ∀ n x, 0 ≤ g n x := fun n x ↦ le_max_left _ _
  have hg1 : ∀ n x, |g n x| ≤ 1 := fun n x ↦ by
    rw [abs_of_nonneg (hg0 n x)]
    exact max_le zero_le_one (sub_le_self _ (by positivity))
  have hgL : ∀ n x y, |g n x - g n y| ≤ (1 + n) * |x - y| := fun n x y ↦ by
    simp only [g]
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show 1 - n * |x| - (1 - n * |y|) = n * (|y| - |x|) by ring, abs_mul, Nat.abs_cast,
      abs_sub_comm x]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) (abs_abs_sub_abs_le y x) (abs_nonneg _)
      (by positivity)
  let Φ : ℕ → ℝ → ℝ := fun n x ↦ ∫ t in (0 : ℝ)..x, (x - t) * g n t
  have hD := fun n : ℕ ↦ integral_dynkin hR c (M := M) (fun _ _ ↦ rfl)
    (fun x ↦ (hg1 n x).trans (by simp : (1 : ℝ) ≤ 1 + n)) (hgL n) (Φ := Φ n) (fun _ ↦ rfl)
    (unitInterval.le_one' (t := a))
  set F : ℕ → Omega α → ℝ := fun n p ↦
    ∑ l, c l ^ 2 * ∫ s in Set.Ioc a 1, g n (M s p - M a p) ∂clockMeasure p.2 l
  have hF0 : ∀ n p, 0 ≤ F n p := fun n p ↦ Finset.sum_nonneg fun l _ ↦
    mul_nonneg (sq_nonneg _) (integral_nonneg fun s ↦ hg0 n _)
  have hΦlim : ∀ x, Tendsto (fun n ↦ Φ n x) atTop (𝓝 0) := fun x ↦ by
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (a := 0) (b := x) (F := fun n t ↦ (x - t) * g n t) (f := fun _ ↦ 0) (l := atTop)
      (fun t ↦ |x - t|) (Eventually.of_forall fun n ↦
        (by fun_prop : Continuous fun t ↦ (x - t) * g n t).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun t _ ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hg1 n t))
      ((by fun_prop : Continuous fun t ↦ |x - t|).intervalIntegrable _ _)
      ((Measure.ae_ne volume (0 : ℝ)).mono fun t ht _ ↦ by
        obtain ⟨n₀, hn₀⟩ := exists_nat_ge (1 / |t|)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop n₀] with n hn
        have h1 : 1 ≤ n * |t| := (div_le_iff₀ (abs_pos.2 ht)).1 (hn₀.trans (by exact_mod_cast hn))
        simp [g, max_eq_left (sub_nonpos.2 h1)])
    simpa using h
  have hlim : Tendsto (fun n ↦ ∫ p, F n p ∂R) atTop (𝓝 0) := by
    have hM2 : ∀ s, MemLp (M s) 2 R := memLp_linear hR c
    have h := tendsto_integral_of_dominated_convergence (fun p ↦ 1 * (M 1 p - M a p) ^ 2)
      (fun n ↦ (hD n).2.1.aestronglyMeasurable) (((hM2 1).sub (hM2 a)).integrable_sq.const_mul 1)
      (fun n ↦ ae_of_all _ fun p ↦ abs_integral_sub_mul_le (hg1 n) _)
      (ae_of_all _ fun p ↦ hΦlim (M 1 p - M a p))
    rw [← mul_zero (2 : ℝ), ← integral_zero (Omega α) ℝ (μ := R)]
    exact (h.const_mul 2).congr fun n ↦ by rw [(hD n).2.2]; ring
  have hinf : ∀ᵐ p ∂R, ⨅ n, ENNReal.ofReal (F n p) = 0 := by
    refine (lintegral_eq_zero_iff' (AEMeasurable.iInf fun n ↦
      (hD n).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal)).1 (le_antisymm ?_ zero_le)
    refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal hlim) fun n ↦ ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hD n).1 (ae_of_all _ (hF0 n))]
    exact lintegral_mono fun p ↦ iInf_le _ n
  filter_upwards [hinf, hR.ae_mem] with p hp hp2 l hl
  have : IsFiniteMeasure (clockMeasure p.2 l) :=
    ⟨by rw [clockMeasure_univ hp2.2]; exact ENNReal.ofReal_lt_top⟩
  have hA : MeasurableSet {s | M s p = M a p} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hle : ∀ n, ENNReal.ofReal (c l ^ 2 * (clockMeasure p.2 l).real
      (Set.Ioc a 1 ∩ {s | M s p = M a p})) ≤ ENNReal.ofReal (F n p) := fun n ↦ by
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Finset.single_le_sum (fun l _ ↦ mul_nonneg
      (sq_nonneg (c l)) (integral_nonneg fun s ↦ hg0 n _)) (Finset.mem_univ l)))
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hi : Integrable (fun s ↦ g n (M s p - M a p)) (clockMeasure p.2 l) :=
      (integrable_const 1).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (ae_of_all _ fun s ↦ hg1 n _)
    calc _ = ∫ s in Set.Ioc a 1 ∩ {s | M s p = M a p}, g n (M s p - M a p) ∂clockMeasure p.2 l := by
          rw [setIntegral_congr_fun (g := fun _ ↦ 1) (measurableSet_Ioc.inter hA) fun s hs ↦ by
            simp [g, show M s p = M a p from hs.2]]
          simp
      _ ≤ _ := setIntegral_mono_set hi.integrableOn (ae_of_all _ fun s ↦ hg0 n _)
          (ae_of_all _ fun s hs ↦ hs.1)
  have h := le_antisymm ((le_iInf hle).trans hp.le) zero_le
  rw [ENNReal.ofReal_eq_zero] at h
  have h2 : 0 < c l ^ 2 := by positivity
  exact (measureReal_eq_zero_iff).1
    (le_antisymm (nonpos_of_mul_nonpos_right h h2) measureReal_nonneg)

/-- A linear combination of the rewards that stays nonnegative up to a time `r` is zero at `r`: a
martingale started at `0` leaves `0` with both signs. -/
lemma ae_eq_zero_of_nonneg [Nontrivial α] (hR : IsLimitPolicy α R) (c : α → ℝ) (r : I) :
    ∀ᵐ p ∂R, (∀ s ≤ r, 0 ≤ ∑ l, c l * p.1 s l) → ∑ l, c l * p.1 r l = 0 := by
  have := hR.isProbabilityMeasure
  let X : I → Omega α → ℝ := fun v p ↦ ∑ l, c l * p.1 v l
  obtain ⟨C, hC, hmom⟩ := exists_integral_abs_linear_pow_le hR c (M := X) fun _ _ ↦ rfl
  have hX : Martingale X (filtration α) R :=
    (Incognita.P001.martingale_linear_and_sq_sub hR c).1
  obtain ⟨t, h0, h1, hmono, hmesh⟩ := exists_grid (unitInterval.nonneg' (t := r))
  let D : ℕ → ℕ → Set (Omega α) := fun n i ↦ {p | ∀ m ≤ i, 0 ≤ X (t n m) p}
  have hDm : ∀ n i, MeasurableSet[filtration α (t n i)] (D n i) := fun n i ↦ by
    have : D n i = ⋂ m ∈ Set.Iic i, {p | 0 ≤ X (t n m) p} := by ext; simp [D]
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun m hm ↦
      ((hX.stronglyMeasurable _).mono ((filtration α).mono (hmono n hm))).measurable
        measurableSet_Ici
  have hDm' : ∀ n i, MeasurableSet (D n i) := fun n i ↦ (filtration α).le _ _ (hDm n i)
  have hDi : ∀ n i η, Integrable ((D n i).indicator fun p ↦ X (t n i) p + η) R := fun n i η ↦
    ((hX.integrable _).add (integrable_const η)).indicator (hDm' n i)
  -- the bound of `E[(M(t_i) + η); D_i]`, by induction on the time
  have hall : ∀ n, ∀ η > 0, ∀ i ≤ n + 1, ∫ p, (D n i).indicator (fun p ↦ X (t n i) p + η) p ∂R ≤
      η + i * (C * √(1 / ((n : ℝ) + 1)) ^ 3 / η ^ 2) := fun n η hη i hi ↦ by
    induction i with
    | zero =>
      have : ∫ p, (D n 0).indicator (fun p ↦ X (t n 0) p + η) p ∂R ≤ ∫ _, η ∂R :=
        integral_mono_ae (hDi n 0 η) (integrable_const _) <| hR.ae_mem.mono fun p hp0 ↦ by
          by_cases hp : p ∈ D n 0 <;> simp [hp, h0, X, hp0.1, hη.le]
      simpa using this
    | succ i ih =>
      have hle := hmono n (Nat.le_succ i)
      set d : Omega α → ℝ := fun p ↦ X (t n (i + 1)) p - X (t n i) p
      have hd : ∀ p, X (t n (i + 1)) p = X (t n i) p + d p := fun p ↦ (add_sub_cancel _ _).symm
      obtain ⟨hd3, hd3le⟩ := hmom _ _ hle
      have hcen : ∫ p, d p * (D n i).indicator (fun _ ↦ (1 : ℝ)) p ∂R = 0 :=
        Incognita.Martingale.integral_sub_mul_eq_zero (C := 1) hX hle
          (stronglyMeasurable_const.indicator (hDm n i)) fun p ↦ by
            by_cases hp : p ∈ D n i <;> simp [hp]
      have hdi : Integrable (fun p ↦ d p * (D n i).indicator (fun _ ↦ (1 : ℝ)) p) R := by
        refine (((hX.integrable (t n (i + 1))).sub (hX.integrable (t n i))).indicator
          (hDm' n i)).congr (ae_of_all _ fun p ↦ ?_)
        by_cases hp : p ∈ D n i <;> simp [hp, d]
      have hpt : ∀ p, (D n (i + 1)).indicator (fun p ↦ X (t n (i + 1)) p + η) p ≤
          (D n i).indicator (fun p ↦ X (t n i) p + η) p +
            d p * (D n i).indicator (fun _ ↦ (1 : ℝ)) p + |d p| ^ 3 / η ^ 2 := fun p ↦ by
        have hd0 : 0 ≤ |d p| ^ 3 / η ^ 2 := by positivity
        by_cases hp : p ∈ D n i
        · have hx : 0 ≤ X (t n i) p := hp i le_rfl
          have hcub : |d p| - η ≤ |d p| ^ 3 / η ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith [mul_nonneg (abs_nonneg (d p)) (sq_nonneg (|d p| - η)),
              mul_nonneg hη.le (sq_nonneg (d p)), mul_nonneg hη.le (sq_nonneg (|d p| - η)),
              sq_abs (d p)]
          by_cases hp' : p ∈ D n (i + 1) <;>
            simp only [Set.indicator_of_mem hp, hp', Set.indicator_of_mem, not_false_eq_true,
              Set.indicator_of_notMem, hd, mul_one] <;> linarith [neg_abs_le (d p)]
        · have hp' : p ∉ D n (i + 1) := fun h ↦ hp fun m hm ↦ h m (hm.trans (Nat.le_succ i))
          simpa only [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp', mul_zero, zero_add]
      have h := integral_mono (hDi n (i + 1) η) (((hDi n i η).add hdi).add (hd3.div_const (η ^ 2)))
        hpt
      rw [integral_add' ((hDi n i η).add hdi) (hd3.div_const _), integral_add' (hDi n i η) hdi,
        hcen, add_zero, integral_div] at h
      have h2 : (∫ p, |d p| ^ 3 ∂R) / η ^ 2 ≤ C * √(1 / ((n : ℝ) + 1)) ^ 3 / η ^ 2 := by
        gcongr
        exact hd3le.trans (by gcongr; exact hmesh n i (by omega))
      push_cast
      linarith [ih (by omega)]
  -- the event that all the grids see nonnegative values
  set A : Set (Omega α) := ⋂ n, D n (n + 1)
  have hA : MeasurableSet A := MeasurableSet.iInter fun n ↦ hDm' n _
  have hAn : ∀ p ∈ A, 0 ≤ X r p := fun p hp ↦ h1 0 ▸ Set.mem_iInter.1 hp 0 1 le_rfl
  have hle : ∀ η > 0, ∫ p in A, X r p ∂R ≤ η := fun η hη ↦ by
    have hb : ∀ n : ℕ, ∫ p in A, X r p ∂R ≤ η + C / η ^ 2 * √(1 / ((n : ℝ) + 1)) := fun n ↦ by
      rw [← integral_indicator hA]
      refine (integral_mono ((hX.integrable r).indicator hA) (hDi n (n + 1) η) fun p ↦ ?_).trans
        ((hall n η hη (n + 1) le_rfl).trans_eq ?_)
      · simp only [h1]
        by_cases hp : p ∈ A
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (Set.mem_iInter.1 hp n)]; linarith
        · rw [Set.indicator_of_notMem hp]
          exact Set.indicator_nonneg (fun q hq ↦ add_nonneg (h1 n ▸ hq (n + 1) le_rfl) hη.le) p
      · have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        rw [pow_succ, Real.sq_sqrt hn.le]
        push_cast
        field_simp
    have hlim : Tendsto (fun n : ℕ ↦ η + C / η ^ 2 * √(1 / ((n : ℝ) + 1))) atTop (𝓝 η) := by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt.const_mul
        (C / η ^ 2)).const_add η
    exact ge_of_tendsto' hlim hb
  have hz : ∫ p in A, X r p ∂R = 0 := le_antisymm (le_of_forall_pos_le_add fun η hη ↦ by
    simpa using hle η hη) (setIntegral_nonneg hA hAn)
  rw [setIntegral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' hA).2 (ae_of_all _ hAn))
    (hX.integrable r).integrableOn] at hz
  filter_upwards [(ae_restrict_iff' hA).1 hz] with p hp hnn
  exact hp (Set.mem_iInter.2 fun n m hm ↦ hnn _ ((hmono n hm).trans_eq (h1 n)))

end Incognita.P017
