/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureNhds
public import Incognita.ForMathlib.Probability.Moments.Hoeffding
public import Incognita.P000.Deviations
public import Incognita.P005.FiniteSupport
public import Incognita.P005.Regularity
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # P005, `thm:deviation`(ii): lower deviation of the empirical `𝒦`

Proof of the frozen statement `Incognita.Statements.P005.kinf_lower_deviation` ([INC-P005,
Theorem `thm:deviation`(ii)]), following Steps 3 and 4 of the paper's proof:

* if `𝒦(P, μ) < ε` the event is empty;
* otherwise `𝒦` is lower semicontinuous at `(P, μ)` (`prop:regularity`(i),
  `kinf_lowerSemicontinuous`), and `ProbabilityMeasure ℝ × ℝ` is first countable, so the set where
  `𝒦 > 𝒦(P, μ) - ε` is a neighbourhood of `(P, μ)` (`kinf_gt_mem_nhds`); it contains
  `U × [μ - δ, μ + δ]` for a basic weak neighbourhood `U` of `P` given by finitely many test
  functions with values in `[0, 1]` (`Incognita.ProbabilityMeasure.exists_finset_of_mem_nhds`);
* Hoeffding's inequality for each test function and a union bound.

The events need not be measurable: the measure of a set is its outer measure.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

open scoped ENNReal NNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- [INC-P005, proof of Theorem `thm:deviation`(ii), Step 3] For `P ∈ 𝓗_κ` and `b < 𝒦(P, μ)`,
the set of `(Q, μ')` with `b < 𝒦(Q, μ')` is a neighbourhood of `(P, μ)` for the weak topology:
`prop:regularity`(i) along sequences, in a first-countable space. -/
lemma kinf_gt_mem_nhds {κ : ℝ} (hκ : 1 < κ) {P : ProbabilityMeasure ℝ}
    (hP : (P : Measure ℝ) ∈ kurtosisLaws κ) (μ : ℝ) {b : ℝ≥0∞}
    (hb : b < LMLExplore.Bandits.dInf (kurtosisLaws κ) (P : Measure ℝ) μ) :
    {x : ProbabilityMeasure ℝ × ℝ |
      b < LMLExplore.Bandits.dInf (kurtosisLaws κ) (x.1 : Measure ℝ) x.2} ∈ 𝓝 (P, μ) := by
  refine Filter.eventually_iff_seq_eventually.2 fun x hx ↦ ?_
  have h := kinf_lowerSemicontinuous hκ hP.2.1
    (fun y hy ↦ dirac_not_mem_kurtosisLaws κ y (hy ▸ hP)) μ
    ((continuous_fst.tendsto _).comp hx) ((continuous_snd.tendsto _).comp hx)
  exact Filter.eventually_lt_of_lt_liminf (hb.trans_le h)

/-- [INC-P005, Theorem `thm:deviation`(ii)] Let `κ > 1` and `P ∈ 𝓗_κ`. For every `μ ∈ ℝ` and every
`ε > 0` there are `δ > 0`, `J ∈ ℕ` and `η > 0`, depending only on `P`, `μ`, `ε` and `κ`, such
that, for `X_1, X_2, …` independent with law `P` and `P̂_n = (1/n) ∑_{i ≤ n} δ_{X_i}`, for every
`n ≥ 1`, `ℙ(𝒦(P̂_n, μ - δ) ≤ 𝒦(P, μ) - ε) ≤ 2 J e^{-2 n η²}`. The proof follows the paper
(Steps 3 and 4): lower semicontinuity, a basic weak neighbourhood, Hoeffding's inequality. -/
theorem kinf_lower_deviation.{u} {κ : ℝ} (hκ : 1 < κ)
    {P : MeasureTheory.Measure ℝ} (hP : P ∈ Incognita.StochasticBandits.kurtosisLaws κ)
    (μ ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, ∃ η : ℝ, 0 < η ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure ℙ] (X : ℕ → Ω → ℝ),
        (∀ n, ProbabilityTheory.HasLaw (X n) P ℙ) → ProbabilityTheory.iIndepFun X ℙ →
        ∀ n : ℕ, 1 ≤ n →
          ℙ {ω | LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
              ((n : ENNReal)⁻¹ • ∑ l ∈ Finset.range n, MeasureTheory.Measure.dirac (X l ω))
              (μ - δ) + ENNReal.ofReal ε ≤
            LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ) P μ} ≤
          ENNReal.ofReal (2 * J * Real.exp (-(2 * n * η ^ 2))) := by
  classical
  have : IsProbabilityMeasure P := hP.1
  set K := LMLExplore.Bandits.dInf (kurtosisLaws κ) P μ with hK
  have hεpos : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  -- Step 3, the trivial case: `𝒦(P, μ) < ε`, the event is empty.
  by_cases hKε : K < ENNReal.ofReal ε
  · refine ⟨1, one_pos, 0, 1, one_pos, fun Ω _ ℙ _ X _ _ n _ ↦ ?_⟩
    have hempty : {ω | LMLExplore.Bandits.dInf (kurtosisLaws κ)
        ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (X l ω)) (μ - 1) + ENNReal.ofReal ε ≤ K} =
        ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦ (le_add_self.trans hω).not_gt hKε
    simp [hempty]
  rw [not_lt] at hKε
  have hKtop : K ≠ ⊤ :=
    ((kinf_le_kinfInfty hκ P hP.2.1 μ).trans_lt ENNReal.ofReal_lt_top).ne
  have hbK : K - ENNReal.ofReal ε < K :=
    ENNReal.sub_lt_self hKtop (hεpos.trans_le hKε).ne' hεpos.ne'
  -- Step 3: a neighbourhood `U × (μ - δ', μ + δ')` on which `𝒦 > 𝒦(P, μ) - ε`.
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1
    (kinf_gt_mem_nhds hκ (P := ⟨P, inferInstance⟩) hP μ hbK)
  obtain ⟨δ', hδ', hδV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨s, hs1, η, hη, hsU⟩ := Incognita.ProbabilityMeasure.exists_finset_of_mem_nhds hU
  refine ⟨δ' / 2, half_pos hδ', s.card, η, hη, fun Ω _ ℙ _ X hX hind n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- Step 4: outside the deviations of the `J` empirical means, `P̂_n ∈ U`.
  have hsub : {ω | LMLExplore.Bandits.dInf (kurtosisLaws κ)
      ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (X l ω)) (μ - δ' / 2) +
        ENNReal.ofReal ε ≤ K} ⊆
      ⋃ f ∈ s, {ω | n * η ≤ |∑ i ∈ range n, ((f (X i ω) : ℝ) - ∫ x, (f x : ℝ) ∂P)|} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    have := isProbabilityMeasure_empirical hn fun i : Fin n ↦ X i ω
    rw [Fin.sum_univ_eq_sum_range (fun l ↦ Measure.dirac (X l ω)) n] at this
    have hQ := hsU ⟨(n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (X l ω), inferInstance⟩
      fun f hf ↦ by
        have h := hcon f hf
        rw [ProbabilityMeasure.coe_mk, Incognita.P000.integral_empirical,
          ProbabilityMeasure.coe_mk]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
        calc |(n : ℝ)⁻¹ * ∑ i ∈ range n, (f (X i ω) : ℝ) - ∫ x, (f x : ℝ) ∂P|
            = (n : ℝ)⁻¹ * |∑ i ∈ range n, (f (X i ω) : ℝ) - n * ∫ x, (f x : ℝ) ∂P| := by
              rw [← abs_of_pos (inv_pos.2 hn0), ← abs_mul, abs_of_pos (inv_pos.2 hn0), mul_sub,
                ← mul_assoc, inv_mul_cancel₀ hn0.ne', one_mul]
          _ < (n : ℝ)⁻¹ * (n * η) := mul_lt_mul_of_pos_left h (inv_pos.2 hn0)
          _ = η := by field_simp
    have hmem : μ - δ' / 2 ∈ V := hδV (by
      rw [Metric.mem_ball, Real.dist_eq, show μ - δ' / 2 - μ = -(δ' / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ')]
      exact half_lt_self hδ')
    have hlt := hUV (Set.mk_mem_prod hQ hmem)
    have hKlt : K < LMLExplore.Bandits.dInf (kurtosisLaws κ)
        ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (X l ω)) (μ - δ' / 2) +
          ENNReal.ofReal ε := by
      calc K = K - ENNReal.ofReal ε + ENNReal.ofReal ε := (tsub_add_cancel_of_le hKε).symm
        _ < _ := ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hlt
    exact hKlt.not_ge hω
  -- Hoeffding's inequality for each test function, and the union bound.
  have hhoeff : ∀ f ∈ s, ℙ {ω | n * η ≤ |∑ i ∈ range n, ((f (X i ω) : ℝ) - ∫ x, (f x : ℝ) ∂P)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(2 * η ^ 2)) ^ n) := by
    intro f hf
    have hfm : Measurable fun x ↦ (f x : ℝ) := f.continuous.measurable.coe_nnreal_real
    exact Incognita.measure_mul_le_abs_sum_range_sub_le (Z := fun i ω ↦ (f (X i ω) : ℝ))
      (hind.comp (fun _ x ↦ (f x : ℝ)) fun _ ↦ hfm)
      (fun i ↦ hfm.comp_aemeasurable (hX i).aemeasurable)
      (fun i ↦ ae_of_all _ fun ω ↦ ⟨NNReal.coe_nonneg _, by exact_mod_cast hs1 f hf _⟩)
      (fun i ↦ (hX i).integral_comp hfm.aestronglyMeasurable) hn hη.le
  calc _ ≤ ℙ (⋃ f ∈ s,
        {ω | n * η ≤ |∑ i ∈ range n, ((f (X i ω) : ℝ) - ∫ x, (f x : ℝ) ∂P)|}) := measure_mono hsub
    _ ≤ ∑ f ∈ s, ℙ {ω | n * η ≤ |∑ i ∈ range n, ((f (X i ω) : ℝ) - ∫ x, (f x : ℝ) ∂P)|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _f ∈ s, ENNReal.ofReal (2 * Real.exp (-(2 * η ^ 2)) ^ n) := Finset.sum_le_sum hhoeff
    _ = ENNReal.ofReal (2 * s.card * Real.exp (-(2 * n * η ^ 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← Real.exp_natCast_mul]
        congr 1
        ring_nf

end Incognita.P005
