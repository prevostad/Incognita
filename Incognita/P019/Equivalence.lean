/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P019.OptimalBox

/-! # P019, `cor:equiv`: logarithmic regret survives batches

`exists_box_iff`: the frozen statement of [INC-P019, Corollary `cor:equiv`]. A logarithmic box gives
the learners `Lift_0^1` (`main_no_end` with `ε = 1`), for which `C_a < ∞`. Conversely, a learner
with logarithmic counts on the sequential grid, whose limit is `1`, is a logarithmic box. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped ENNReal Topology

namespace Incognita.P019

/-- [INC-P019, proof of Corollary `cor:equiv`, (a) ⇒ (b)] The learners `Lift_0^1` of a logarithmic
box, for the arms `α`. -/
lemma exists_learner_of_box {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] {K : ℕ}
    (hα : Fintype.card α = K) (hK : 2 ≤ K) :
    ∃ π : Grid K → Algorithm Unit α ℝ, InfoModel (0 : ℕ∞) π ∧
      ∀ (g : Grid K) (x : ℝ), 1 ≤ x → Tendsto g.ratio atTop (nhds x) →
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) →
          ∀ a : α, 0 < gap ν a →
            (fun t : ℕ ↦ ∫ ω, (pullCount IT.action a t ω : ℝ)
              ∂(trajMeasure (π g) (Environment.bandit ν))) =O[atTop] fun t : ℕ ↦ Real.log t := by
  subst hα
  obtain ⟨hinfo, hup⟩ := main_no_end hF hK (Fintype.equivFin α).symm hbox le_rfl one_pos
  exact ⟨_, hinfo, fun g x hx hg ν _ hν a ha ↦ isBigO_of_limsup_ofReal_div_lt_top
    (.of_forall fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    ((eventually_ge_atTop 2).mono fun t ht ↦ Real.log_pos (by exact_mod_cast ht))
    ((hup x hx g hg ν hν a ha).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (boxConstant_lt_top hbox hν ha)))⟩

/-- A learner for two arms whose counts of the sub-optimal arms are `O(log t)` is a logarithmic
box. -/
lemma isLogarithmicBox_of_isBigO {F : Set (Measure ℝ)} {π : Algorithm Unit (Fin 2) ℝ}
    (h : ∀ (ν : Kernel (Fin 2) ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) →
      ∀ a : Fin 2, 0 < gap ν a → (fun t : ℕ ↦ ∫ ω, (pullCount IT.action a t ω : ℝ)
        ∂(trajMeasure π (Environment.bandit ν))) =O[atTop] fun t : ℕ ↦ Real.log t) :
    IsLogarithmicBox F π := by
  have key (ν : Kernel (Fin 2) ℝ) [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F))
      (a : Fin 2) (ha : 0 < gap ν a) : ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T →
        ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure π (Environment.bandit ν)) ≤
          C * Real.log T := by
    obtain ⟨C, -, hC⟩ := Asymptotics.bound_of_isBigO_nat_atTop (h ν hν a ha)
    refine ⟨C, fun T hT ↦ ?_⟩
    have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
    simpa only [Real.norm_of_nonneg hL.le] using (le_abs_self _).trans (hC hL.ne')
  intro P hP Q hQ _ _ hPQ
  exact ⟨key _ (pairBandit_mem_productClass.2 ⟨hP, hQ⟩) 0
      ((sub_pos.2 hPQ).trans_le (LMLExplore.Bandits.sub_le_gap (pairBandit P Q) 0 1)),
    key _ (pairBandit_mem_productClass.2 ⟨hQ, hP⟩) 1
      ((sub_pos.2 hPQ).trans_le (LMLExplore.Bandits.sub_le_gap (pairBandit Q P) 1 0))⟩

/-- [INC-P019, Corollary `cor:equiv`] For every class `F`, the following are equivalent:
(a) there is a logarithmic box on `F`;
(b) for every `K ≥ 2`, there is a learner in `𝓜_0` with `E_ν[N_a(t)] = O(log t)` as `t → ∞`, for
every grid with a limit `x ∈ [1, ∞)`, every instance `ν` of elements of `F` and every sub-optimal
arm `a`. -/
theorem exists_box_iff {F : Set (Measure ℝ)} (hF : IsLawClass F) :
    (∃ box : Algorithm Unit (Fin 2) ℝ, IsLogarithmicBox F box) ↔
      ∀ K : ℕ, 2 ≤ K → ∃ π : Grid K → Algorithm Unit (Fin K) ℝ, InfoModel (0 : ℕ∞) π ∧
        ∀ (g : Grid K) (x : ℝ), 1 ≤ x → Tendsto g.ratio atTop (nhds x) →
          ∀ (ν : Kernel (Fin K) ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) →
            ∀ a : Fin K, 0 < gap ν a →
              (fun t : ℕ ↦ ∫ ω, (pullCount IT.action a t ω : ℝ)
                ∂(trajMeasure (π g) (Environment.bandit ν))) =O[atTop]
                  fun t : ℕ ↦ Real.log t := by
  refine ⟨fun ⟨box, hbox⟩ K hK ↦ ?_, fun h ↦ ?_⟩
  · have : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    exact exists_learner_of_box hF hbox (Fintype.card_fin K) hK
  · obtain ⟨π, -, hπ⟩ := h 2 le_rfl
    exact ⟨π (Grid.sequential 2 (by simp)), isLogarithmicBox_of_isBigO
      (hπ _ 1 le_rfl (Grid.tendsto_ratio_sequential _))⟩

end Incognita.P019
