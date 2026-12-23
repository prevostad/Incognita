/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP
public import Incognita.BatchedBandits.HY.InfoModel

/-! # P012, `thm:struct-upper`: `BSP(ε)` is a deterministic learner of `𝓜_0`

`bsp_infoModel_zero`: the family `g ↦ BSP(ε)` on `g` is in the doubly anytime model `𝓜_0`
[INC-P012, Theorem `thm:struct-upper`, first claim]. During batch `ℓ + 1`, the rule reads the
rewards of the rounds `< t_ℓ` only (`BSP.next_congr`), and the grid through `t_1, …, t_ℓ` only
(`BSP.next_eq_of_t_eq`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Incognita.BatchedBandits

namespace Incognita.P012

/-- [INC-P012, proof of Theorem `thm:struct-upper`, Step 1] **BSP does not know the grid ahead**: at
a round `n` of batch `ℓ + 1` of two grids with the same ends `t 0, …, t ℓ`, BSP takes the same
action. -/
lemma BSP.next_eq_of_t_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    {K : ℕ} (Θ : Set (Kernel α ℝ)) (e : Fin K ≃ α) (ε : ℝ) {g g' : Grid K} {ℓ n : ℕ}
    (hb : g.batchOf n = ℓ + 1) (hb' : g'.batchOf n = ℓ + 1) (ht : ∀ j ≤ ℓ, g.t j = g'.t j) :
    BSP.next Θ e ε g n = BSP.next Θ e ε g' n := by
  classical
  funext h
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [BSP.next_of_lt Θ e ε g (g.batchOf_eq_iff.1 hb).2,
      BSP.next_of_lt Θ e ε g' (g'.batchOf_eq_iff.1 hb').2]
  have e1 : g.t ℓ = g'.t ℓ := ht ℓ le_rfl
  have e2 : g.t 1 = g'.t 1 := ht 1 hℓ
  have e3 : g.ratio ℓ = g'.ratio ℓ := Grid.ratio_eq_of_t_eq ht le_rfl
  have e4 : g.ratio (ℓ - 1) = g'.ratio (ℓ - 1) := Grid.ratio_eq_of_t_eq ht (Nat.sub_le ℓ 1)
  have e5 : g.netSize 2 ℓ = g'.netSize 2 ℓ := Grid.netSize_eq_of_t_eq ht 2 (by omega)
  have e6 : g.netSize 2 (ℓ + 1) = g'.netSize 2 (ℓ + 1) := Grid.netSize_eq_of_t_eq ht 2 le_rfl
  have h1 : BSP.leader e g ℓ h = BSP.leader e g' ℓ h := by
    simp only [BSP.leader, e1, e5]
  have h2 : BSP.radius g ℓ = BSP.radius g' ℓ := by simp only [BSP.radius, e1]
  have h3 : BSP.IsCertified Θ e ε g ℓ h ↔ BSP.IsCertified Θ e ε g' ℓ h := by
    simp only [BSP.isCertified_iff, BSP.testStat, BSP.threshold, h1, h2, e1, e4]
  have h4 (b : α) : BSP.IsBelowTarget Θ e ε g ℓ h b ↔ BSP.IsBelowTarget Θ e ε g' ℓ h b := by
    simp only [BSP.IsBelowTarget, BSP.target, BSP.batchAllocation, h1, h2, h3, e1, e3, e6]
  simp only [BSP.next, hb, hb', Nat.add_sub_cancel, e2, h1, h4]

/-- [INC-P012, Theorem `thm:struct-upper`, first claim] For `Θ ⊆ Θ_B` and `ε ∈ (0, 1)`, `BSP(ε)` is
a deterministic learner of the doubly anytime model `𝓜_0`; it has no parameter `x`. The hypotheses
on `Θ` and `ε` are not used. -/
theorem bsp_infoModel_zero {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (_hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    (e : Fin (Fintype.card α) ≃ α) {ε : ℝ} (_hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ g : Incognita.BatchedBandits.Grid (Fintype.card α),
        (Incognita.BatchedBandits.bsp Θ e ε g).IsDeterministic) ∧
      Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card α) ↦
          Incognita.BatchedBandits.bsp Θ e ε g) := by
  refine ⟨fun g ↦ ⟨fun n ↦ ⟨_, (BSP.measurable_next Θ e ε g n).comp measurable_fst, rfl⟩⟩,
    fun g n h h' ha hy ↦ ?_, fun g g' ℓ n hb hb' ht ↦ ?_⟩
  · simp only [bsp, Algorithm.deterministic_policy, Kernel.deterministic_apply,
      BSP.next_congr Θ e ε g ha hy]
  · have hnext := BSP.next_eq_of_t_eq Θ e ε hb hb' fun j hj ↦ by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp
      · exact ht j hj0 (by simpa using hj)
    ext x : 1
    simp only [bsp, Algorithm.deterministic_policy, Kernel.deterministic_apply, hnext]

end Incognita.P012
