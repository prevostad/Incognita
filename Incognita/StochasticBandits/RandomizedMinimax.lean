/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForLML.SequentialLearning.AlgorithmMixture
public import Incognita.StochasticBandits.ScreenCorePolicy

/-! # A learner with an external randomization is a learner

The minimax regret `minimaxRegret` is an infimum over LML's learners, whose actions are drawn from
kernels of the history. A learner with an external randomization (`randomizedRegret`) has the
regret of one of them, at every horizon and on every instance, by Kuhn's theorem
(`exists_algorithm_regret_eq_randomizedRegret`), so the minimax regret is at most its worst regret
(`minimaxRegret_le_iSup_randomizedRegret`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits

open scoped ENNReal

namespace Incognita.StochasticBandits

variable {α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The regret `R_T = 𝔼[∑_{s < T} Δ_{A_s}]` is the integral of a nonnegative function of the
history of the first `T` rounds. -/
lemma ofReal_integral_regret_eq_lintegral (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (alg : Algorithm Unit α ℝ) (T : ℕ) :
    ENNReal.ofReal (∫ ω, regret ν IT.action T ω ∂(trajMeasure alg (Environment.bandit ν))) =
      ∫⁻ ω, ENNReal.ofReal (∑ i, gap ν (IT.hist T ω i).action)
        ∂(trajMeasure alg (Environment.bandit ν)) := by
  have hreg : ∀ ω : ℕ → Round Unit α ℝ,
      regret ν IT.action T ω = ∑ i, gap ν (IT.hist T ω i).action := fun ω ↦ by
    rw [regret_eq_sum_gap]
    exact (Fin.sum_univ_eq_sum_range (fun s ↦ gap ν (IT.action s ω)) T).symm
  have hm : Measurable fun ω : ℕ → Round Unit α ℝ ↦ ∑ i, gap ν (IT.hist T ω i).action :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_of_finite (gap ν)).comp
      (IT.measurable_action i)
  obtain ⟨C, hC⟩ := (Set.finite_range (gap ν)).bddAbove
  simp_rw [hreg]
  refine ofReal_integral_eq_lintegral_ofReal
    (Integrable.of_bound hm.aestronglyMeasurable (∑ _i : Fin T, C) (ae_of_all _ fun ω ↦ ?_))
    (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun i _ ↦ gap_nonneg)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ gap_nonneg)]
  exact Finset.sum_le_sum fun i _ ↦ hC ⟨_, rfl⟩

/-- **An external randomization is not needed** (Kuhn's theorem): for a jointly measurable family
`alg r` of learners and a law `P` of the randomization `r`, there is one learner whose regret is the
regret of the randomized learner, at every horizon and on every instance. The regrets of the
learners `alg r` are measurable in `r`. -/
lemma exists_algorithm_regret_eq_randomizedRegret [Nonempty α] {R : Type*} [MeasurableSpace R]
    (P : Measure R) [IsProbabilityMeasure P] (alg : R → Algorithm Unit α ℝ)
    (hm : ∀ n a, Measurable fun x : R × (Hist Unit α ℝ n × Unit) ↦ (alg x.1).policy n x.2 {a}) :
    ∃ alg' : Algorithm Unit α ℝ, ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ),
      (Measurable fun r ↦ ENNReal.ofReal
        (∫ ω, regret ν IT.action T ω ∂(trajMeasure (alg r) (Environment.bandit ν)))) ∧
      ENNReal.ofReal (∫ ω, regret ν IT.action T ω ∂(trajMeasure alg' (Environment.bandit ν))) =
        randomizedRegret P alg ν T := by
  obtain ⟨alg', h⟩ := exists_algorithm_lintegral_hist_eq P alg hm
  refine ⟨alg', fun ν _ T ↦ ?_⟩
  simp only [randomizedRegret, ofReal_integral_regret_eq_lintegral]
  exact h (Environment.bandit ν) T (fun h ↦ ENNReal.ofReal (∑ i, gap ν (h i).action))
    (ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ ↦ (measurable_of_finite
      (gap ν)).comp (Round.measurable_action.comp (measurable_pi_apply i))))

/-- The minimax regret over `E` is at most the worst regret over `E` of a learner with an external
randomization. -/
lemma minimaxRegret_le_iSup_randomizedRegret [Nonempty α] {R : Type*} [MeasurableSpace R]
    (P : Measure R) [IsProbabilityMeasure P] (alg : R → Algorithm Unit α ℝ)
    (hm : ∀ n a, Measurable fun x : R × (Hist Unit α ℝ n × Unit) ↦ (alg x.1).policy n x.2 {a})
    (E : Set (Kernel α ℝ)) (T : ℕ) :
    minimaxRegret E T ≤ ⨆ ν ∈ E, ⨆ _ : IsMarkovKernel ν, randomizedRegret P alg ν T := by
  obtain ⟨alg', h⟩ := exists_algorithm_regret_eq_randomizedRegret P alg hm
  exact (iInf_le _ alg').trans (iSup₂_mono fun ν _ ↦ iSup_mono fun _ ↦ (h ν T).2.le)

end Incognita.StochasticBandits
