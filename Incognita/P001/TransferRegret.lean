/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.SourceLaw
public import LMLExplore.Bandits.ArrayModel.AlgEnvSeq

/-! # P001, `thm:lowEF`, Step 3: the regret as an expectation under the reference instance

Step 3 of the proof of the frozen statement `Incognita.Statements.P001.transfer_expFamily`
[INC-P001, Theorem `thm:lowEF`], in LML's array model (`Bandits.ArrayModel`): the expected regret
of a learner on an instance `ν'` is `∑_k Δ_k E_ν[L N_k(T)]`, where the expectation is under the
array model of a reference instance `ν` with `ν'_k ≪ ν_k`, `Δ_k` are the gaps of `ν'` and
`L = ∏_k ∏_{j < T} (dν'_k/dν_k)(Z_{j,k})` is the likelihood ratio of the first `T` rows of the
array (the paper's `(eq:low-regret)`, with `L = L_h` and `ν = (ν_{θ₀}, …, ν_{θ₀})`).

* `map_rows_arrayMeasure`: the seeds and the first `T` rows of the array have law
  `volume^{⊗ℕ} ⊗ ⊗_k ν_k^{⊗T}` (from `TransferBandits.map_boxRestrict_sourceMeasure`).
* `lintegral_rows_arrayMeasure_eq`: the change of measure for a function of the seeds and of the
  first `T` rows (from `TransferBandits.pi_pi_eq_withDensity`).
* `pullCount_eq_extendRows`: the pull counts before round `T` read only the seeds and the
  first `T` rows (LML's `ArrayModel.hist_congr`).
* `integral_regret_eq_sum_gap_mul_lintegral`: the regret formula.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits.ArrayModel

open scoped ENNReal unitInterval

namespace Incognita.P001

variable {α : Type*} [MeasurableSpace α]

/-- The seeds and the first `T` rows of the array, arm by arm, have law
`volume^{⊗ℕ} ⊗ ⊗_k ν_k^{⊗T}` under the array model of `ν`. -/
lemma map_rows_arrayMeasure [Fintype α] (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ) :
    (arrayMeasure ν).map (fun ω : ProbSpace α ℝ ↦ (ω.1, fun a (j : Fin T) ↦ ω.2 j a)) =
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
        (Measure.pi fun a ↦ Measure.pi fun _ : Fin T ↦ ν a) := by
  have h : (fun ω : ProbSpace α ℝ ↦ (ω.1, fun a (j : Fin T) ↦ ω.2 j a)) =
      TransferBandits.boxRestrict (fun _ ↦ T) ∘
        (Prod.map id fun (z : ℕ → α → ℝ) (a : α) (j : ℕ) ↦ z j a) := rfl
  rw [h, ← Measure.map_map (TransferBandits.measurable_boxRestrict _) (by fun_prop),
    ← TransferBandits.sourceMeasure_eq_map_arrayMeasure,
    TransferBandits.map_boxRestrict_sourceMeasure]

/-- **Change of measure on the first `T` rows** of the array: for a measurable `G` of the seeds
and of the first `T` rows, `E_{ν'}[G] = E_ν[L G]` with
`L = ∏_k ∏_{j < T} (dν'_k/dν_k)(Z_{j,k})`, as soon as `ν'_k ≪ ν_k` for every arm. -/
lemma lintegral_rows_arrayMeasure_eq [Fintype α] (ν' ν : Kernel α ℝ) [IsMarkovKernel ν']
    [IsMarkovKernel ν] (hac : ∀ a, ν' a ≪ ν a) (T : ℕ)
    {G : (ℕ → I) × (α → Fin T → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (ω.1, fun a j ↦ ω.2 j a) ∂(arrayMeasure ν') =
      ∫⁻ ω, (∏ a, ∏ j : Fin T, (ν' a).rnDeriv (ν a) (ω.2 j a)) *
        G (ω.1, fun a j ↦ ω.2 j a) ∂(arrayMeasure ν) := by
  have hR : Measurable (fun ω : ProbSpace α ℝ ↦ (ω.1, fun a (j : Fin T) ↦ ω.2 j a)) := by
    fun_prop
  have hD : Measurable fun y : α → Fin T → ℝ ↦ ∏ a, ∏ j, (ν' a).rnDeriv (ν a) (y a j) :=
    Finset.measurable_prod _ fun a _ ↦ Finset.measurable_prod _ fun j _ ↦
      (Measure.measurable_rnDeriv _ _).comp ((measurable_pi_apply j).comp (measurable_pi_apply a))
  rw [← lintegral_map hG hR, map_rows_arrayMeasure,
    TransferBandits.pi_pi_eq_withDensity ν' ν (fun _ ↦ T) (fun a _ ↦ hac a),
    prod_withDensity_right hD,
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun z : (ℕ → I) × (α → Fin T → ℝ) ↦ ∏ a, ∏ j, (ν' a).rnDeriv (ν a) (z.2 a j))
      (hD.comp measurable_snd) hG,
    ← map_rows_arrayMeasure ν T, lintegral_map (by exact (hD.comp measurable_snd).mul hG) hR]
  rfl

omit [MeasurableSpace α] in
/-- The array with the seeds `s`, the rows `y` before `T` (arm by arm) and `0` after is a
measurable function of `(s, y)`. -/
lemma measurable_extendRows (T : ℕ) :
    Measurable fun x : (ℕ → I) × (α → Fin T → ℝ) ↦
      ((x.1, fun j a ↦ if h : j < T then x.2 a ⟨j, h⟩ else 0) : ProbSpace α ℝ) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun a ↦ ?_)
  by_cases h : j < T
  · simp only [h, dite_true]
    fun_prop
  · simp only [h, dite_false]
    exact measurable_const

/-- The pull counts before round `T` read only the seeds and the first `T` rows of the array: they
do not change when the rows from `T` on are replaced by `0`. -/
lemma pullCount_eq_extendRows [DecidableEq α] [Nonempty α] [StandardBorelSpace α]
    (alg : Algorithm Unit α ℝ) (k : α) (T : ℕ) (ω : ProbSpace α ℝ) :
    pullCount (action alg) k T ω =
      pullCount (action alg) k T (ω.1, fun j a ↦ if j < T then ω.2 j a else 0) := by
  have hh : hist alg ω T = hist alg (ω.1, fun j a ↦ if j < T then ω.2 j a else 0) T :=
    hist_congr alg T (fun _ _ ↦ rfl) fun i a hi ↦ by
      have hi : i < T := hi.trans_le (pullCount_le _ _ _)
      simp [hi]
  rw [pullCount_action_eq, pullCount_action_eq, hh]

/-- **The regret formula** `(eq:low-regret)` (Step 3 of the proof of [INC-P001, Theorem
`thm:lowEF`]): the expected regret of a learner on `ν'` over `T` rounds is
`∑_k Δ_k E_ν[L N_k(T)]`, with `Δ_k` the gaps of `ν'`, `N_k(T)` the pull counts of the array model
and `L = ∏_k ∏_{j < T} (dν'_k/dν_k)(Z_{j,k})`, as soon as `ν'_k ≪ ν_k` for every arm. -/
lemma integral_regret_eq_sum_gap_mul_lintegral [Fintype α] [DecidableEq α] [Nonempty α]
    [StandardBorelSpace α] [MeasurableSingletonClass α] (alg : Algorithm Unit α ℝ)
    (ν' ν : Kernel α ℝ) [IsMarkovKernel ν'] [IsMarkovKernel ν] (hac : ∀ a, ν' a ≪ ν a) (T : ℕ) :
    ∫ ω, Bandits.regret ν' IT.action T ω ∂(trajMeasure alg (Environment.bandit ν')) =
      ∑ k, Bandits.gap ν' k * (∫⁻ ω, (∏ a, ∏ j : Fin T, (ν' a).rnDeriv (ν a) (ω.2 j a)) *
        (pullCount (action alg) k T ω : ℝ≥0∞) ∂(arrayMeasure ν)).toReal := by
  have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν')
  rw [Bandits.integral_regret_eq_sum_gap_mul_integral_pullCount hseq.measurable_action]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hG : Measurable fun x : (ℕ → I) × (α → Fin T → ℝ) ↦ (pullCount (action alg) k T
      (x.1, fun j a ↦ if h : j < T then x.2 a ⟨j, h⟩ else 0) : ℝ≥0∞) :=
    measurable_from_top.comp
      ((measurable_pullCount (measurable_action alg) k T).comp (measurable_extendRows T))
  have h := lintegral_rows_arrayMeasure_eq ν' ν hac T hG
  have hGR : ∀ ω : ProbSpace α ℝ, (pullCount (action alg) k T
      (ω.1, fun j a ↦ if j < T then ω.2 j a else 0) : ℝ≥0∞) =
      (pullCount (action alg) k T ω : ℝ≥0∞) := fun ω ↦
    congrArg (fun n : ℕ ↦ (n : ℝ≥0∞)) (pullCount_eq_extendRows alg k T ω).symm
  simp only [dite_eq_ite, hGR] at h
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Nat.cast_nonneg _)
      (measurable_from_top.comp
        (measurable_pullCount hseq.measurable_action k T)).aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast]
  rw [hseq.lintegral_pullCount_eq_arrayMeasure alg ν' k T, h]

end Incognita.P001
