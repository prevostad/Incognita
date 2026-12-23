/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP
public import Incognita.P012.WitnessesTilt

/-! # P012: joint satisfiability of the statements on the learner BSP

As in `Incognita/P012/Witnesses.lean`, the lemma `<name>_satisfiable` gives an explicit instance
satisfying all the hypotheses of `Incognita.Statements.P012.<name>` at once (AGENTS.md §6.4), for
the lemmas `lem:bsp-alloc`, `lem:bsp-continuity`, `lem:hoeffding-stack`, `lem:multi-kl`,
`lem:bsp-service`, `lem:bsp-grid`, `lem:bsp-leader`, `lem:bsp-good` and `lem:bsp-decomp`. The class
is `Θ_{1/4,3/4} = {(Ber(1/2), Ber(1/4)), (Ber(1/2), Ber(3/4))}`, included in the Bernoulli class
`Θ_B` on two arms; its instance `θ = (Ber(1/2), Ber(1/4))` is regular and has a confusing instance.
The margin is `ε = 1/2` and the grid is `𝖣_2` (ratio limit `x = 2`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits
open Incognita.BatchedBandits Incognita.P000

open scoped ENNReal unitInterval

namespace Incognita.P012

/-- The class `Θ_{1/4,3/4}` of [INC-P012, Definition `def:qr`]. -/
noncomputable abbrev classQuarters : Set (Kernel Bool ℝ) :=
  {twoArmInstance oneQuarter, twoArmInstance threeQuarters}

lemma classQuarters_subset : classQuarters ⊆ bernoulliClass Bool := by
  rintro θ (rfl | rfl)
  · exact twoArmInstance_oneQuarter_mem
  · exact twoArmInstance_mem_bernoulliClass_of_half_lt half_lt_threeQuarters threeQuarters_lt_one

lemma confusing_classQuarters_nonempty :
    (confusing classQuarters (twoArmInstance oneQuarter)).Nonempty :=
  ⟨_, twoArmInstance_mem_confusing_of_mem oneQuarter_lt_half half_lt_threeQuarters (Or.inr rfl)⟩

/-- **Witness** for `IsRegularIn` with a confusing instance: `(Ber(1/2), Ber(1/4))` is regular in
`Θ_{1/4,3/4}`, whose only instance with another optimal arm is confusing. -/
lemma isRegularIn_classQuarters : IsRegularIn classQuarters (twoArmInstance oneQuarter) := by
  refine Set.inter_subset_left.trans (closure_mono (Set.image_mono ?_))
  rintro l ⟨rfl | rfl, hl⟩
  · exact absurd rfl hl
  · exact twoArmInstance_mem_confusing_of_mem oneQuarter_lt_half half_lt_threeQuarters (Or.inr rfl)

/-- The numbers `δ₁` of Lemma `lem:bsp-good` exist, whatever the allocation `η`. -/
lemma exists_margin (η : Bool → ℝ) :
    ∃ δ₁ : ℝ, ((confusing classQuarters (twoArmInstance oneQuarter)).Nonempty → 0 < δ₁ ∧
        ∀ b, b ≠ bestArm (twoArmInstance oneQuarter) → 0 < η b → δ₁ ≤ 1 / 2 / 20 * η b) ∧
      (confusing classQuarters (twoArmInstance oneQuarter) = ∅ → δ₁ = 0) := by
  have hne (h : confusing classQuarters (twoArmInstance oneQuarter) = ∅) : False :=
    confusing_classQuarters_nonempty.ne_empty h
  rw [bestArm_of_lt_half oneQuarter_lt_half]
  by_cases h : 0 < η false
  · refine ⟨1 / 2 / 20 * η false, fun _ ↦ ⟨by positivity, fun b hb _ ↦ ?_⟩, fun h ↦ (hne h).elim⟩
    obtain rfl : b = false := by simpa using hb
    exact le_rfl
  · refine ⟨1, fun _ ↦ ⟨one_pos, fun b hb hb' ↦ ?_⟩, fun h ↦ (hne h).elim⟩
    obtain rfl : b = false := by simpa using hb
    exact absurd hb' h

/-- BSP has a run on every grid: almost every trajectory on `(Ber(1/2), Ber(1/4))` is one. -/
lemma exists_bsp_run (g : Grid (Fintype.card Bool)) :
    ∃ ω : ℕ → Unit × Bool × ℝ, ∀ n, IT.action n ω =
      BSP.next classQuarters orderBool (1 / 2) g n
        (history IT.obs IT.action IT.feedback n ω) :=
  (IT.isAlgEnvSeq_trajMeasure (bsp classQuarters orderBool (1 / 2) g)
    (Environment.bandit (twoArmInstance oneQuarter))).action_ae_all_eq_deterministic.exists

/-- `lem:bsp-alloc`(i), (ii): `Θ_{1/4,3/4}`, `ε = 1/2`, the arm `a = true`, `ϑ = (1/2, 1/4)` with
`Δ_ϑ = 1/4`, and `ρ = 1/16`; `σ` is given by its defining equation. -/
lemma bsp_allocation_unique_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (ε : ℝ) (a : Bool) (v : Bool → ℝ) (Δ ρ : ℝ),
      Θ ⊆ bernoulliClass Bool ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ (∀ b, v b ∈ Set.Ioo (0 : ℝ) 1) ∧
      Δ = ⨅ b : {b // b ≠ a}, (v a - v b) ∧ 0 < Δ ∧ ρ ∈ Set.Ico (0 : ℝ) (Δ / 2) := by
  have : Nonempty {b // b ≠ true} := ⟨⟨false, by decide⟩⟩
  refine ⟨classQuarters, 1 / 2, true, fun b ↦ if b then 1 / 2 else 1 / 4, 1 / 4, 1 / 16,
    classQuarters_subset, by norm_num, fun b ↦ by cases b <;> norm_num, ?_, by norm_num,
    by norm_num⟩
  refine (ciInf_const (ι := {b // b ≠ true})).symm.trans (iInf_congr fun ⟨b, hb⟩ ↦ ?_)
  obtain rfl : b = false := by simpa using hb
  norm_num

/-- `lem:bsp-alloc`(iii): `Θ_{1/4,3/4}`, `ε = 1/2` and `θ = (Ber(1/2), Ber(1/4))`, which has a
confusing instance; `σ` and `η⋆` are given by their defining equations. -/
lemma bsp_allocation_cost_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (ε : ℝ) (θ : Kernel Bool ℝ), Θ ⊆ bernoulliClass Bool ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧ θ ∈ Θ ∧ (confusing Θ θ).Nonempty :=
  ⟨classQuarters, 1 / 2, _, classQuarters_subset, by norm_num, Or.inl rfl,
    confusing_classQuarters_nonempty⟩

/-- `lem:bsp-continuity`: the setting of `bsp_allocation_cost_satisfiable`, whose instance is
regular; `σ`, `a`, `m`, `Δ`, `η⋆` and `d_0` are given by their defining equations. -/
lemma bsp_allocation_continuity_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (ε : ℝ) (θ : Kernel Bool ℝ), Θ ⊆ bernoulliClass Bool ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧ θ ∈ Θ ∧ IsRegularIn Θ θ ∧ (confusing Θ θ).Nonempty :=
  ⟨classQuarters, 1 / 2, _, classQuarters_subset, by norm_num, Or.inl rfl,
    isRegularIn_classQuarters, confusing_classQuarters_nonempty⟩

/-- `lem:hoeffding-stack`: HY on `𝖣_2`, `θ = (Ber(1/2), Ber(1/4))`, `b = false`, `t = 1`,
`n_0 = w = 1`. -/
lemma empMean_deviation_satisfiable :
    ∃ (_ : Algorithm Unit Bool ℝ) (θ : Kernel Bool ℝ) (_ : IsMarkovKernel θ) (_ : Bool) (t : ℕ)
      (n₀ w : ℝ), θ ∈ bernoulliClass Bool ∧ 1 ≤ t ∧ 0 < n₀ ∧ 0 < w :=
  ⟨hyDExpTwo, _, inferInstance, false, 1, 1, 1, twoArmInstance_oneQuarter_mem, le_rfl, one_pos,
    one_pos⟩

/-- `lem:multi-kl`: HY on `𝖣_2`, `θ = (Ber(1/2), Ber(1/4))`, `t = 2`, `δ = 1` and `c = 1/2`. -/
lemma multi_arm_klBer_tail_satisfiable :
    ∃ (_ : Algorithm Unit Bool ℝ) (θ : Kernel Bool ℝ) (_ : IsMarkovKernel θ) (t : ℕ) (δ c : ℝ),
      θ ∈ bernoulliClass Bool ∧ 2 ≤ t ∧ 0 < δ ∧ c ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨hyDExpTwo, _, inferInstance, 2, 1, 1 / 2, twoArmInstance_oneQuarter_mem, le_rfl, one_pos,
    by norm_num⟩

/-- On `𝖣_2`, `B_5 ≥ 2K(K + U_5)`: `t_4 = 2^8`, `t_5 = 2^16` and `U_5 = ⌈(log 2^8)²⌉ ≤ 64`. -/
lemma dExpTwo_batch_five :
    2 * Fintype.card Bool * (Fintype.card Bool + dExpTwo.netSize 2 (4 + 1)) ≤
      (dExpTwo.t (4 + 1) : ℝ) - dExpTwo.t 4 := by
  have h4 : dExpTwo.t 4 = 2 ^ 8 := Grid.doublyExp_t (by norm_num)
  have h5 : dExpTwo.t (4 + 1) = 2 ^ 16 := Grid.doublyExp_t (by norm_num)
  have hU : dExpTwo.netSize 2 (4 + 1) ≤ 64 := by
    have hlog : dExpTwo.logEnd 4 = 8 * Real.log 2 := by
      rw [Grid.logEnd, h4, Nat.cast_pow, Real.log_pow]
      norm_num
    have h0 := Real.log_nonneg (x := 2) (by norm_num)
    have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    simp only [Grid.netSize, show ¬ 4 + 1 ≤ 1 by norm_num, ite_false, Nat.add_sub_cancel, hlog]
    refine Nat.ceil_le.2 ?_
    rw [Real.rpow_two]
    push_cast
    nlinarith
  have hU' : (dExpTwo.netSize 2 (4 + 1) : ℝ) ≤ 64 := by exact_mod_cast hU
  have hK : (Fintype.card Bool : ℝ) = 2 := by norm_num
  rw [h4, h5, hK]
  push_cast
  linarith

/-- `lem:bsp-service`: `Θ_{1/4,3/4}`, the order `orderBool` of the arms, `ε = 1/2`, a run of BSP on
the grid `𝖣_2` and `ℓ = 4`, where the hypothesis `B_{ℓ+1} ≥ 2K(K + U_{ℓ+1})` of (ii)–(iv) holds; the
leader is given by its defining equation. -/
lemma bsp_batch_bounds_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (e : Fin (Fintype.card Bool) ≃ Bool) (ε : ℝ)
      (g : Grid (Fintype.card Bool)) (ω : ℕ → Unit × Bool × ℝ) (ℓ : ℕ), Θ ⊆ bernoulliClass Bool ∧
      ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ n, IT.action n ω = BSP.next Θ e ε g n (history IT.obs IT.action IT.feedback n ω)) ∧
      1 ≤ ℓ ∧ 2 * Fintype.card Bool * (Fintype.card Bool + g.netSize 2 (ℓ + 1)) ≤
        (g.t (ℓ + 1) : ℝ) - g.t ℓ := by
  obtain ⟨ω, hω⟩ := exists_bsp_run dExpTwo
  exact ⟨_, _, _, _, ω, 4, classQuarters_subset, by norm_num, hω, by norm_num, dExpTwo_batch_five⟩

/-- `lem:bsp-grid`: `ε = 1/2` and the grid `𝖣_2` with `x = 2`; `r` is given by its defining
equation. -/
lemma bsp_grid_ranks_satisfiable :
    ∃ (K : ℕ) (ε : ℝ) (g : Grid K) (x : ℝ), ε ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 < x ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) :=
  ⟨_, 1 / 2, dExpTwo, 2, by norm_num, by norm_num, tendsto_ratio_dExpTwo⟩

/-- `lem:bsp-leader`: `Θ_{1/4,3/4}`, the order `orderBool`, `ε = 1/2`, the grid `𝖣_2` with `x = 2`
and `θ = (Ber(1/2), Ber(1/4))`. -/
lemma bsp_wrong_leader_summable_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (_ : Fin (Fintype.card Bool) ≃ Bool) (ε : ℝ)
      (g : Grid (Fintype.card Bool)) (x : ℝ) (θ : Kernel Bool ℝ) (_ : IsMarkovKernel θ),
      Θ ⊆ bernoulliClass Bool ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 < x ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ θ ∈ Θ :=
  ⟨classQuarters, orderBool, 1 / 2, dExpTwo, 2, twoArmInstance oneQuarter, inferInstance,
    classQuarters_subset, by norm_num, by norm_num, tendsto_ratio_dExpTwo, Or.inl rfl⟩

/-- `lem:bsp-good`: the setting of `bsp_wrong_leader_summable_satisfiable`, whose instance is
regular with a confusing instance, `η⋆` and a number `δ₁` given by `exists_margin`. -/
lemma bsp_good_batches_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (_ : Fin (Fintype.card Bool) ≃ Bool) (ε : ℝ)
      (g : Grid (Fintype.card Bool)) (x : ℝ) (θ : Kernel Bool ℝ) (_ : IsMarkovKernel θ)
      (η : Bool → ℝ) (δ₁ : ℝ), Θ ⊆ bernoulliClass Bool ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 < x ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ θ ∈ Θ ∧ IsRegularIn Θ θ ∧
      η = BSP.allocation Θ (BSP.exponent (Fintype.card Bool) ε) (meanVec θ) (bestArm θ) 0 ∧
      ((confusing Θ θ).Nonempty →
        0 < δ₁ ∧ ∀ b, b ≠ bestArm θ → 0 < η b → δ₁ ≤ ε / 20 * η b) ∧
      (confusing Θ θ = ∅ → δ₁ = 0) := by
  obtain ⟨δ₁, h1, h2⟩ := exists_margin (BSP.allocation classQuarters
    (BSP.exponent (Fintype.card Bool) (1 / 2)) (meanVec (twoArmInstance oneQuarter))
    (bestArm (twoArmInstance oneQuarter)) 0)
  exact ⟨classQuarters, orderBool, 1 / 2, dExpTwo, 2, twoArmInstance oneQuarter, inferInstance, _,
    δ₁, classQuarters_subset, by norm_num, by norm_num, tendsto_ratio_dExpTwo, Or.inl rfl,
    isRegularIn_classQuarters, rfl, h1, h2⟩

/-- `lem:bsp-decomp`: the setting of `bsp_good_batches_satisfiable`, a run of BSP on the grid
`𝖣_2`, `ℓ_3 = L = 3`, `X = 2` and the sub-optimal arm `b = false`. -/
lemma bsp_count_decomposition_satisfiable :
    ∃ (Θ : Set (Kernel Bool ℝ)) (e : Fin (Fintype.card Bool) ≃ Bool) (ε : ℝ)
      (g : Grid (Fintype.card Bool)) (x : ℝ) (θ : Kernel Bool ℝ) (η : Bool → ℝ) (δ₁ : ℝ)
      (ω : ℕ → Unit × Bool × ℝ) (ℓ₃ : ℕ) (X : ℝ) (L : ℕ) (b : Bool),
      Θ ⊆ bernoulliClass Bool ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 < x ∧
      Filter.Tendsto g.ratio Filter.atTop (nhds x) ∧ θ ∈ Θ ∧ IsRegularIn Θ θ ∧
      η = BSP.allocation Θ (BSP.exponent (Fintype.card Bool) ε) (meanVec θ) (bestArm θ) 0 ∧
      ((confusing Θ θ).Nonempty →
        0 < δ₁ ∧ ∀ b, b ≠ bestArm θ → 0 < η b → δ₁ ≤ ε / 20 * η b) ∧
      (confusing Θ θ = ∅ → δ₁ = 0) ∧
      (∀ n, IT.action n ω = BSP.next Θ e ε g n (history IT.obs IT.action IT.feedback n ω)) ∧
      3 ≤ ℓ₃ ∧ 1 ≤ X ∧ (∀ j, ℓ₃ ≤ j → g.ratio j ≤ X) ∧ ℓ₃ ≤ L ∧ b ≠ bestArm θ := by
  obtain ⟨δ₁, h1, h2⟩ := exists_margin (BSP.allocation classQuarters
    (BSP.exponent (Fintype.card Bool) (1 / 2)) (meanVec (twoArmInstance oneQuarter))
    (bestArm (twoArmInstance oneQuarter)) 0)
  obtain ⟨ω, hω⟩ := exists_bsp_run dExpTwo
  refine ⟨classQuarters, orderBool, 1 / 2, dExpTwo, 2, twoArmInstance oneQuarter, _, δ₁, ω, 3, 2,
    3, false, classQuarters_subset, by norm_num, by norm_num, tendsto_ratio_dExpTwo, Or.inl rfl,
    isRegularIn_classQuarters, rfl, h1, h2, hω, le_rfl, by norm_num,
    fun j hj ↦ (Grid.ratio_doublyExp (by omega)).le, le_rfl, ?_⟩
  rw [bestArm_of_lt_half oneQuarter_lt_half]
  decide

end Incognita.P012
