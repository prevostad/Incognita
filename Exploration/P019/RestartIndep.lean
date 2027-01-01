/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.Probability.ProductMeasure.Table
public import LeanMachineLearning.ForMathlib.Probability.Independence.Basic

/-! # The rounds restarted on unread entries are independent

LMLExplore's `ProbabilityTheory.restartPoint σ j` is the point at which the `j`-th round starts,
when a round that reads the entries below `σ` is restarted on the seeds and on the observations not
yet read. Each of these points has the law `arrayLaw ρ ν` (`map_restartPoint`). Here: functions of
the entries read by each round are independent.

Draft (not reviewed, namespace `Incognita.Exploration.P019`), without `sorry`: no frozen
statement uses it yet. With the proof that uses it, it moves to
`Incognita/ForLML/Probability/RestartIndep.lean`, namespace `ProbabilityTheory`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Incognita.Exploration.P019

variable {𝓤 𝓧 α β : Type*} [MeasurableSpace 𝓤] [MeasurableSpace 𝓧] [MeasurableSpace β] [Finite α]
  {σ : (ℕ → 𝓤) × (ℕ → α → 𝓧) → ℕ × (α → ℕ)} {f : (ℕ → 𝓤) × (ℕ → α → 𝓧) → β}

/-- **The restarted rounds are independent**: if the shape `σ` of a round and the function `f` are
determined by the entries below `σ`, the values of `f` on the successive rounds are independent. -/
lemma iIndepFun_comp_restartPoint (ρ : Measure 𝓤) [IsProbabilityMeasure ρ] (ν : α → Measure 𝓧)
    [∀ a, IsProbabilityMeasure (ν a)] (hσm : Measurable σ) (hσ : DependsOnBelow σ σ)
    (hf : Measurable f) (hfσ : DependsOnBelow σ f) :
    iIndepFun (fun j ω ↦ f (restartPoint σ j ω)) (arrayLaw ρ ν) := by
  refine (iIndepFun_nat_iff_forall_indepFun fun n ↦
    (hf.comp (measurable_restartPoint hσm n)).aemeasurable).2 fun n ↦ ?_
  have hind := indepFun_comp_shiftArray_of_dependsOnBelow ρ ν (measurable_restartShape hσm (n + 1))
    (dependsOnBelow_restartShape hσ (n + 1)) (f := fun ω (i : Iic n) ↦ f (restartPoint σ i ω))
    (Measurable.of_eval fun i ↦ hf.comp (measurable_restartPoint hσm i))
    (dependsOnBelow_iff.2 fun ω ω' h ↦ funext fun i : Iic n ↦
      (dependsOnBelow_restartShape_comp_restartPoint hσ hfσ
        (Nat.lt_succ_of_le (mem_Iic.1 i.property))).eq_of_agreeBelow h) hf
  simp only [← restartPoint_def] at hind
  exact hind.symm

end Incognita.Exploration.P019
