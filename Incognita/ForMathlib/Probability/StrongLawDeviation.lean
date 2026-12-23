/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw

/-! # Partial sums above a line, from the strong law of large numbers

For i.i.d. integrable real variables of mean `m` and `ε > 0`, the probability that some partial sum
`S_n` exceeds `n (m + ε) + β` tends to `0` as `β → ∞`. No rate is given: with bounded variables,
`Incognita.measure_exists_mul_add_lt_sum_range_le` (Hoeffding) gives an exponential one.

## Main statements

* `Incognita.tendsto_measure_exists_mul_add_lt_sum_range`: the statement above.
* `Incognita.tendsto_infinitePi_exists_lt_sum_llr`: the case of the log-likelihood ratios
  `llr μ ν (y_k)` of an i.i.d. sequence of law `μ`, when `KL(μ, ν) < ∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Finset

open scoped Topology ENNReal

namespace Incognita

/-- **Partial sums above a line.** If `X_0, X_1, …` are pairwise independent, identically
distributed and integrable, then for `ε > 0` the probability that
`∑_{i < n} X_i > n (E[X_0] + ε) + β` for some `n` tends to `0` as `β → ∞`. By the strong law, almost
surely `∑_{i < n} X_i - n (E[X_0] + ε)` is negative for `n` large, so it is bounded above in `n`. -/
lemma tendsto_measure_exists_mul_add_lt_sum_range {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} (hint : Integrable (X 0) P)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun β : ℝ ↦ P {ω | ∃ n : ℕ, n * (P[X 0] + ε) + β < ∑ i ∈ range n, X i ω})
      atTop (𝓝 0) := by
  set S : ℝ → Set Ω := fun β ↦ {ω | ∃ n : ℕ, n * (P[X 0] + ε) + β < ∑ i ∈ range n, X i ω}
  have hS : ∀ β, NullMeasurableSet (S β) P := fun β ↦ by
    have : S β = ⋃ n : ℕ, {ω | n * (P[X 0] + ε) + β < ∑ i ∈ range n, X i ω} := by
      ext ω
      simp [S]
    rw [this]
    exact .iUnion fun n ↦ nullMeasurableSet_lt aemeasurable_const
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hident i).aemeasurable_fst)
  have hanti : Antitone S := fun β β' h ω ⟨n, hn⟩ ↦ ⟨n, by linarith⟩
  have h0 : P (⋂ β, S β) = 0 := by
    have hae : ∀ᵐ ω ∂P, ω ∉ ⋂ β, S β := by
      filter_upwards [strong_law_ae_real X hint hindep hident] with ω hlim hω
      obtain ⟨N, hN⟩ := eventually_atTop.1
        (hlim.eventually_lt_const (show P[X 0] < P[X 0] + ε by linarith))
      let d : ℕ → ℝ := fun n ↦ ∑ i ∈ range n, X i ω - n * (P[X 0] + ε)
      have hd : ∀ n, d n ≤ ∑ j ∈ range (N + 1), |d j| := fun n ↦ by
        by_cases hn : n ≤ N
        · exact (le_abs_self _).trans (single_le_sum (f := fun j ↦ |d j|) (fun _ _ ↦ abs_nonneg _)
            (mem_range.2 (by omega)))
        · have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have h := (div_lt_iff₀ hn0).1 (hN n (by omega))
          have : 0 ≤ ∑ j ∈ range (N + 1), |d j| := sum_nonneg fun _ _ ↦ abs_nonneg _
          simp only [d]
          linarith
      obtain ⟨n, hn⟩ := Set.mem_iInter.1 hω (∑ j ∈ range (N + 1), |d j|)
      have := hd n
      simp only [d] at this hn
      linarith
    exact measure_eq_zero_iff_ae_notMem.2 hae
  rw [← h0]
  exact tendsto_measure_iInter_atTop hS hanti ⟨0, measure_ne_top _ _⟩

/-- **Log-likelihood ratios above a line.** For probability measures with `KL(μ, ν) < ∞` and
`ε > 0`, the probability under an i.i.d. sequence `y` of law `μ` that
`∑_{k < n} llr μ ν (y_k) > n (KL(μ, ν) + ε) + β` for some `n` tends to `0` as `β → ∞`. -/
lemma tendsto_infinitePi_exists_lt_sum_llr {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}
    (μ ν : Measure 𝓧) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : klDiv μ ν ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun β : ℝ ↦ Measure.infinitePi (fun _ : ℕ ↦ μ)
      {y | ∃ n : ℕ, n * ((klDiv μ ν).toReal + ε) + β < ∑ k ∈ range n, llr μ ν (y k)})
      atTop (𝓝 0) := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 h
  have hev (k : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k
  have hmean : ∫ y : ℕ → 𝓧, llr μ ν (y 0) ∂(Measure.infinitePi fun _ ↦ μ) =
      (klDiv μ ν).toReal := by
    rw [toReal_klDiv_of_measure_eq hac (by simp), ← (hev 0).map_eq,
      integral_map (measurable_pi_apply 0).aemeasurable
        (stronglyMeasurable_llr _ _).aestronglyMeasurable]
    simp only [(hev 0).map_eq]
  have hid (i : ℕ) : IdentDistrib (fun y : ℕ → 𝓧 ↦ y i) (fun y ↦ y 0)
      (Measure.infinitePi fun _ ↦ μ) (Measure.infinitePi fun _ ↦ μ) :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hev i).map_eq.trans (hev 0).map_eq.symm⟩
  have hind : iIndepFun (fun (k : ℕ) (y : ℕ → 𝓧) ↦ llr μ ν (y k)) (Measure.infinitePi fun _ ↦ μ) :=
    iIndepFun_infinitePi fun _ ↦ measurable_llr μ ν
  have key := tendsto_measure_exists_mul_add_lt_sum_range
    (P := Measure.infinitePi fun _ : ℕ ↦ μ) (X := fun k y ↦ llr μ ν (y k))
    ((hev 0).integrable_comp_of_integrable hint) (fun i j hij ↦ hind.indepFun hij)
    (fun i ↦ (hid i).comp (measurable_llr μ ν)) hε
  simpa only [hmean] using key

end Incognita
