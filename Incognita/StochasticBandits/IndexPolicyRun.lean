/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices

/-! # Runs of an index policy

Along a run of an index policy `alg` of index `I` (`IsIndexPolicy alg I`), the arm pulled at every
round has the largest index: `ae_index_le_action_of_isIndexPolicy`, for every index measurable in
the history (`measurable_gaussianIndex`, `measurable_klIndex`) and every environment. It is
`Incognita.P007.ae_hoeffdingIndex_le_action` for an arbitrary index.

`gaussianIndex_history_of_ne_zero` and `gaussianIndex_history_of_eq_zero` read the Gaussian index
along a run, with LML's `pullCount` and `empMean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits

namespace Incognita.StochasticBandits

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- Along almost every run of an index policy with a measurable index `I`, the arm pulled at every
round has maximal index [INC-P009, Section 3]. -/
lemma ae_index_le_action_of_isIndexPolicy [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {alg : Algorithm Unit α ℝ}
    {I : (n : ℕ) → Hist Unit α ℝ n → α → EReal} (halg : IsIndexPolicy alg I)
    (hI : ∀ n, Measurable (I n)) (env : Environment Unit α ℝ) :
    ∀ᵐ ω ∂(trajMeasure alg env), ∀ n b,
      I n (history IT.obs IT.action IT.feedback n ω) b ≤
        I n (history IT.obs IT.action IT.feedback n ω) (IT.action n ω) := by
  rw [ae_all_iff]
  intro n
  have h := (IT.isAlgEnvSeq_trajMeasure alg env).hasCondDistrib_action n
  set S : Hist Unit α ℝ n × Unit → Set α := fun x ↦ {a | ∀ b, I n x.1 b ≤ I n x.1 a} with hS
  have hG : MeasurableSet {q : (Hist Unit α ℝ n × Unit) × α | q.2 ∈ S q.1} := by
    have : {q : (Hist Unit α ℝ n × Unit) × α | q.2 ∈ S q.1} =
        ⋃ a, {x | a ∈ S x} ×ˢ {a} := by
      ext ⟨x, a⟩
      simp
    rw [this]
    refine MeasurableSet.iUnion fun a ↦ MeasurableSet.prod ?_ (measurableSet_singleton a)
    have : {x | a ∈ S x} = ⋂ b, {x : Hist Unit α ℝ n × Unit | I n x.1 b ≤ I n x.1 a} := by
      ext x; simp [S]
    rw [this]
    exact MeasurableSet.iInter fun b ↦ measurableSet_le
      (((measurable_pi_apply b).comp (hI n)).comp measurable_fst)
      (((measurable_pi_apply a).comp (hI n)).comp measurable_fst)
  have h_ae : ∀ᵐ q ∂((trajMeasure alg env).map
      (fun ω ↦ (history IT.obs IT.action IT.feedback n ω, IT.obs n ω)) ⊗ₘ alg.policy n),
      q.2 ∈ S q.1 := by
    refine Measure.ae_compProd_of_ae_ae hG (.of_forall fun x ↦ ?_)
    rw [ae_iff_measure_eq (MeasurableSet.of_discrete).nullMeasurableSet, measure_univ]
    exact halg n x
  rw [← h.map_eq] at h_ae
  exact ae_of_ae_map h.aemeasurable h_ae

section Run

variable {Ω : Type*} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ} {ℓ : ℕ → ℕ → ℝ} {n : ℕ}
  {ω : Ω} {b : α}

/-- Along a run, the Gaussian index of an arm already pulled is its empirical mean plus
`√(2 ℓ(n, N_b(n)) / N_b(n))`. -/
lemma gaussianIndex_history_of_ne_zero (hb : pullCount A b n ω ≠ 0) :
    gaussianIndex ℓ n (history O A R n ω) b =
      ((empMean A R b n ω + √(2 * ℓ n (pullCount A b n ω) / pullCount A b n ω) : ℝ) : EReal) := by
  rw [pullCount_eq_pullCount' (O := O) (R' := R)] at hb
  simp only [gaussianIndex, hb, ↓reduceIte, empMean_eq_empMean' (O := O),
    pullCount_eq_pullCount' (O := O) (R' := R)]

/-- Along a run, an arm never pulled has the Gaussian index `⊤`. -/
lemma gaussianIndex_history_of_eq_zero (hb : pullCount A b n ω = 0) :
    gaussianIndex ℓ n (history O A R n ω) b = ⊤ := by
  rw [pullCount_eq_pullCount' (O := O) (R' := R)] at hb
  exact gaussianIndex_eq_top_iff.mpr hb

end Run

end Incognita.StochasticBandits
