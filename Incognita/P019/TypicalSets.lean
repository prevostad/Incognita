/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.PairBox
public import Incognita.P016.LearnerRate
public import Incognita.P019.GuardTilt
public import LMLExplore.MeasureTheory.Integral.BoundedMeasurable
public import Mathlib.Data.Finsupp.Encodable
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-! # P019, `cite:Ram26-thm6`: every law has typical sets

For every law `P` on `ℝ` there are sets of samples that `P` charges with probability tending to `1`
and every other law `R` with probability at most `e^{-(KL(P, R) - o(1)) n}`
[INC-P019, Lemma `cite:Ram26-thm6`].

The sets of the paper compare the empirical frequencies of the first sets of a countable algebra
with their probabilities. Here they compare the empirical means of the first functions of a
countable family of bounded functions with their expectations. The family reaches the relative
entropy in the Donsker–Varadhan formula, for all pairs of laws at once
(`exists_family_lt_integral_sub_log`), so Markov's inequality for the exponential of one function of
the family gives the bound (`measureReal_pi_le_exp`).

* `exists_family_lt_integral_sub_log`: the countable family;
* `exists_isTypical`: the typical sets. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter BoundedContinuousFunction
  Incognita.BatchedBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P019

/-- Every bounded continuous function on `ℝ` is the pointwise limit of a uniformly bounded sequence
of the step functions `x ↦ v ⌊(m + 1) x⌋`, for `m : ℕ` and `v : ℤ →₀ ℚ`. -/
lemma exists_tendsto_step (f : ℝ →ᵇ ℝ) : ∃ v : ℕ → ℤ →₀ ℚ,
    (∀ m x, |((v m ⌊((m : ℝ) + 1) * x⌋ : ℚ) : ℝ)| ≤ ‖f‖ + 1) ∧
      ∀ x, Tendsto (fun m : ℕ ↦ ((v m ⌊((m : ℝ) + 1) * x⌋ : ℚ) : ℝ)) atTop (𝓝 (f x)) := by
  have hq (m : ℕ) (k : ℤ) : ∃ q : ℚ, |f (k / ((m : ℝ) + 1)) - q| < 1 / ((m : ℝ) + 1) :=
    exists_rat_near _ (by positivity)
  choose q hq using hq
  let S (m : ℕ) : Finset ℤ := Finset.Icc (-((m + 1) ^ 2 : ℤ)) ((m + 1) ^ 2 : ℤ)
  let v (m : ℕ) : ℤ →₀ ℚ := Finsupp.onFinset (S m) (fun k ↦ if k ∈ S m then q m k else 0)
    fun k hk ↦ by
      by_contra h
      simp [h] at hk
  have hv (m : ℕ) (k : ℤ) : v m k = if k ∈ S m then q m k else 0 := rfl
  refine ⟨v, fun m x ↦ ?_, fun x ↦ ?_⟩
  · rw [hv]
    split_ifs with h
    · have h1 := hq m ⌊((m : ℝ) + 1) * x⌋
      have h2 := abs_le.1 (f.norm_coe_le_norm (⌊((m : ℝ) + 1) * x⌋ / ((m : ℝ) + 1)))
      have h3 : 1 / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
      exact abs_le.2 ⟨by linarith [abs_lt.1 h1], by linarith [abs_lt.1 h1]⟩
    · simpa using by positivity
  · have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    -- the points where `f` is read tend to `x`
    have h1 : Tendsto (fun m : ℕ ↦ (⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 x) := by
      have h (m : ℕ) : (⌊((m : ℝ) + 1) * x⌋ : ℝ) / ((m : ℝ) + 1) =
          x - Int.fract (((m : ℝ) + 1) * x) * (1 / ((m : ℝ) + 1)) := by
        rw [← Int.self_sub_fract]
        field_simp
      simp only [h]
      simpa only [sub_zero] using (squeeze_zero (fun m : ℕ ↦ mul_nonneg (Int.fract_nonneg _)
        (by positivity)) (fun m ↦ mul_le_of_le_one_left (by positivity)
          (Int.fract_lt_one (((m : ℝ) + 1) * x)).le) h0).const_sub x
    have h2 := (f.continuous.tendsto x).comp h1
    have h3 : Tendsto (fun m : ℕ ↦ f (⌊((m : ℝ) + 1) * x⌋ / ((m : ℝ) + 1)) -
        ((v m ⌊((m : ℝ) + 1) * x⌋ : ℚ) : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with m hm
      have hx : |x| ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
      have hmem : ⌊((m : ℝ) + 1) * x⌋ ∈ S m := by
        obtain ⟨hx1, hx2⟩ := abs_le.1 hx
        have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
        refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, ?_⟩
        · push_cast
          nlinarith
        · have h5 : (⌊((m : ℝ) + 1) * x⌋ : ℝ) ≤ ((m : ℝ) + 1) ^ 2 :=
            (Int.floor_le _).trans (by nlinarith)
          exact_mod_cast h5
      rw [hv, ite_eq_left hmem, Real.norm_eq_abs]
      exact (hq m _).le
    simpa using h2.sub h3

/-- **A countable family that reaches the relative entropy.** There are countably many bounded
measurable functions `φ_i` such that, for all laws `P` and `R` on `ℝ` and every `c < KL(P, R)`, some
`i` satisfies `c < ∫ φ_i dP - log ∫ e^{φ_i} dR`. -/
lemma exists_family_lt_integral_sub_log : ∃ φ : ℕ → ℝ → ℝ, (∀ i, Measurable (φ i)) ∧
    (∀ i, ∃ C, ∀ x, |φ i x| ≤ C) ∧ ∀ (P R : Measure ℝ) [IsProbabilityMeasure P]
      [IsProbabilityMeasure R] (c : ℝ≥0), (c : ℝ≥0∞) < klDiv P R →
        ∃ i, (c : ℝ) < ∫ x, φ i x ∂P - Real.log (∫ x, Real.exp (φ i x) ∂R) := by
  let ψ (p : ℕ × (ℤ →₀ ℚ)) (x : ℝ) : ℝ := ((p.2 ⌊((p.1 : ℝ) + 1) * x⌋ : ℚ) : ℝ)
  have hψm (p) : Measurable (ψ p) :=
    (measurable_of_countable fun k : ℤ ↦ ((p.2 k : ℚ) : ℝ)).comp
      (Int.measurable_floor.comp (measurable_id.const_mul _))
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × (ℤ →₀ ℚ))
  refine ⟨fun i ↦ ψ (e i), fun i ↦ hψm _, fun i ↦ ?_, fun P R _ _ c hc ↦ ?_⟩
  · refine ⟨∑ k ∈ (e i).2.support, |(((e i).2 k : ℚ) : ℝ)|, fun x ↦ ?_⟩
    simp only [ψ]
    set k := ⌊(((e i).1 : ℝ) + 1) * x⌋
    by_cases hk : k ∈ (e i).2.support
    · exact Finset.single_le_sum (f := fun k ↦ |(((e i).2 k : ℚ) : ℝ)|)
        (fun _ _ ↦ abs_nonneg _) hk
    · rw [Finsupp.notMem_support_iff.1 hk]
      simpa using Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp,
    lt_iSup_iff] at hc
  obtain ⟨f, hf⟩ := hc
  rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal] at hf
  obtain ⟨v, hv1, hv2⟩ := exists_tendsto_step f
  have h1 : Tendsto (fun m ↦ ∫ x, ψ (m, v m) x ∂P) atTop (𝓝 (∫ x, f x ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖ + 1)
      (fun m ↦ (hψm _).aestronglyMeasurable) (integrable_const _) (fun m ↦ ae_of_all _ (hv1 m))
      (ae_of_all _ hv2)
  have h2 : Tendsto (fun m ↦ ∫ x, Real.exp (ψ (m, v m) x) ∂R) atTop
      (𝓝 (∫ x, Real.exp (f x) ∂R)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (‖f‖ + 1))
      (fun m ↦ (hψm _).exp.aestronglyMeasurable) (integrable_const _)
      (fun m ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Real.abs_exp]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hv1 m x)))
      (ae_of_all _ fun x ↦ (Real.continuous_exp.tendsto _).comp (hv2 x))
  have hpos : 0 < ∫ x, Real.exp (f x) ∂R := integral_exp_pos
    (LMLExplore.integrable_exp_of_abs_le f.continuous.measurable f.norm_coe_le_norm R)
  obtain ⟨m, hm⟩ := ((h1.sub (h2.log hpos.ne')).eventually (eventually_gt_nhds hf)).exists
  obtain ⟨i, hi⟩ := he (m, v m)
  exact ⟨i, by beta_reduce; rw [hi]; exact hm⟩

/-- **Markov's inequality for the exponential of a sum**: for `φ` bounded, the sum of `φ` over `n`
independent variables of law `R` is at least `n a` with probability at most
`e^{-(a - log ∫ e^φ dR) n}`. -/
lemma measureReal_pi_le_exp {R : Measure ℝ} [IsProbabilityMeasure R] {φ : ℝ → ℝ}
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) (n : ℕ) (a : ℝ) :
    (Measure.pi fun _ : Fin n ↦ R).real {y | n * a ≤ ∑ i, φ (y i)} ≤
      Real.exp (-((a - Real.log (∫ x, Real.exp (φ x) ∂R)) * n)) := by
  have hI := LMLExplore.integrable_exp_of_abs_le hφ hC R
  have h := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi fun _ : Fin n ↦ R)
    (f := fun y ↦ ∏ i, Real.exp (φ (y i))) (ae_of_all _ fun y ↦ by positivity)
    (Integrable.fintype_prod fun _ ↦ hI) (Real.exp (n * a))
  rw [integral_fintype_prod_eq_pow (fun x ↦ Real.exp (φ x)), Fintype.card_fin] at h
  simp only [← Real.exp_sum, Real.exp_le_exp] at h
  rw [show -((a - Real.log (∫ x, Real.exp (φ x) ∂R)) * n) =
      n * Real.log (∫ x, Real.exp (φ x) ∂R) - n * a by ring, Real.exp_sub, Real.exp_natCast_mul,
    Real.exp_log (integral_exp_pos hI), le_div_iff₀' (Real.exp_pos _)]
  exact h

/-- **Typical sets** [INC-P019, Lemma `cite:Ram26-thm6`]: for every law `P` on `ℝ`, there are
measurable sets `L n ⊆ ℝⁿ` with `P^{⊗n}(L n) → 1` and, for every law `R` and every `c < KL(P, R)`,
`R^{⊗n}(L n) ≤ e^{-c n}` for `n` large. -/
lemma exists_isTypical (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ L : SampleSets, L.IsTypical P := by
  obtain ⟨φ, hφ, hC, hsep⟩ := exists_family_lt_integral_sub_log
  choose C hC using hC
  -- the empirical means of the first `r + 1` functions are close to their expectations
  let A (r k n : ℕ) : Set (Fin n → ℝ) :=
    {y | 1 / ((r : ℝ) + 1) ≤ |(∑ i, φ k (y i)) / n - ∫ x, φ k x ∂P|}
  let E (r n : ℕ) : Set (Fin n → ℝ) := (⋃ k ∈ Finset.range (r + 1), A r k n)ᶜ
  have hA (r k n : ℕ) : MeasurableSet (A r k n) :=
    measurableSet_le measurable_const (by have := hφ k; fun_prop)
  have hE (r n : ℕ) : MeasurableSet (E r n) :=
    (Finset.measurableSet_biUnion _ fun k _ ↦ hA r k n).compl
  have hbound (r k : ℕ) : ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, 1 ≤ n →
      (Measure.pi fun _ : Fin n ↦ P).real (A r k n) ≤ 2 * Real.exp (-(b * n)) := by
    have := (Measure.isProbabilityMeasure_map_iff (μ := P) (hφ k).aemeasurable).2 inferInstance
    have h0 : 0 ∈ interior (integrableExpSet id (P.map (φ k))) := by
      rw [LMLExplore.interior_integrableExpSet_eq_univ fun t ↦ ?_]
      · exact Set.mem_univ 0
      · rw [integrable_map_measure (by fun_prop) (hφ k).aemeasurable]
        exact LMLExplore.integrable_exp_of_abs_le ((hφ k).const_mul t) (fun x ↦
          (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hC k x) (abs_nonneg t))) P
    obtain ⟨b, hb, h⟩ := exists_measureReal_abs_mean_sub_ge_le h0
      (show (0 : ℝ) < 1 / ((r : ℝ) + 1) by positivity)
    refine ⟨b, hb, fun n hn ↦ (h n hn).trans' (le_of_eq ?_)⟩
    rw [← Measure.pi_map_pi (μ := fun _ : Fin n ↦ P) fun _ ↦ (hφ k).aemeasurable,
      map_measureReal_apply (by have := hφ k; fun_prop)
        (measurableSet_le measurable_const (by fun_prop)),
      integral_map (hφ k).aemeasurable (by fun_prop)]
    rfl
  -- for a fixed `r`, this has probability tending to `1`
  have hev (r : ℕ) : ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n ↦ P).real (E r n)ᶜ ≤ 1 / ((r : ℝ) + 1) := by
    choose b hb h using hbound r
    have hlim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (r + 1), 2 * Real.exp (-(b k * n))) atTop
        (𝓝 0) := by
      have hk (k : ℕ) : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(b k * n))) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop (hb k))).const_mul 2
      simpa using tendsto_finsetSum (Finset.range (r + 1)) fun k _ ↦ hk k
    filter_upwards [hlim.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / ((r : ℝ) + 1) by
      positivity)), eventually_ge_atTop 1] with n hn hn1
    rw [compl_compl]
    exact (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ h k n hn1).trans hn)
  obtain ⟨r, -, hr, hrE⟩ := P016.exists_monotone_tendsto_eventually hev
  refine ⟨⟨fun n ↦ E (r n) n, fun n ↦ hE _ _⟩, ?_, fun R _ c hc ↦ ?_⟩
  · have h1 : Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P).real (E (r n) n)) atTop (𝓝 1) := by
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n ↦ 1 - 1 / ((r n : ℝ) + 1))
        (by simpa using h0.const_sub 1) tendsto_const_nhds ?_
          (.of_forall fun n ↦ measureReal_le_one)
      filter_upwards [hrE] with n hn
      rw [probReal_compl_eq_one_sub (hE _ _)] at hn
      linarith
    exact (ENNReal.ofReal_one ▸ ENNReal.tendsto_ofReal h1).congr fun n ↦ ofReal_measureReal
  · obtain ⟨k, hk⟩ := hsep P R c hc
    set m := ∫ x, φ k x ∂P
    set ℓ := Real.log (∫ x, Real.exp (φ k x) ∂R)
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hr
    filter_upwards [h0.eventually (eventually_le_nhds (show 0 < m - ℓ - c by linarith)),
      hr.eventually_ge_atTop k, eventually_ge_atTop 1] with n hn hkn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hsub : E (r n) n ⊆ {y | n * (ℓ + c) ≤ ∑ i, φ k (y i)} := by
      intro y hy
      simp only [E, Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hy
      have h1 : |(∑ i, φ k (y i)) / n - m| < 1 / ((r n : ℝ) + 1) :=
        not_le.1 (hy k (Finset.mem_range.2 (by omega)))
      simp only [Function.comp_apply] at hn
      exact (le_div_iff₀' hn0).1 (by linarith [(abs_lt.1 h1).1])
    have h4 := (measureReal_mono hsub).trans
      (measureReal_pi_le_exp (R := R) (hφ k) (hC k) n (ℓ + c))
    rw [add_sub_cancel_left] at h4
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h4

end Incognita.P019
