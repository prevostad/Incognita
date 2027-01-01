/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P019.Witnesses
public import Incognita.StochasticBandits.FirstOrderIndices
public import Incognita.StochasticBandits.IMED

/-! # Joint satisfiability of the hypotheses of `cor:families` of P019

The witnesses of the frozen statements `Incognita.Statements.P019.families_bounded` to
`families_transfer` (continuation of `Incognita.P019.Witnesses`).

* `families_bounded_satisfiable`, `families_gaussian_satisfiable`: the class has two laws with
  different means, and a box follows the policy of the statement, which is a part of its conclusion.
* `families_exp_family_satisfiable`: the hypotheses hold for `ρ = 𝒩(0, 1)`, and for every `ρ` a box
  follows the policy of the statement.
* `families_heavy_tails_satisfiable`: `γ = D = 1`, and the class has two laws with different means.
  That a learner follows `kinfIndex` (the index is measurable) is a part of the conclusion, left to
  the proof of the statement.
* `families_transfer_satisfiable`: the class of the laws `𝒩(μ, 1)`, which is the exponential family
  of `𝒩(0, 1)`, LMLExplore's asymptotically optimal UCB, which is an optimal box on it
  (`isOptimalBox_ucbF`), and the instance `(𝒩(0, 1), 𝒩(1, 1))`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter LMLExplore.Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P019

/-- `Incognita.Statements.P019.families_bounded` has no hypothesis. Its class contains `Ber(0)` and
`Ber(1/2)`, and IMED with LML's tie rule is a box. -/
lemma families_bounded_satisfiable :
    (∃ P ∈ {P ∈ unitLaws | P[id] < 1}, ∃ Q ∈ {P ∈ unitLaws | P[id] < 1}, P[id] < Q[id]) ∧
      ∃ box : Algorithm Unit (Fin 2) ℝ, IsIMED box := by
  let q : I := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨⟨Ber((1 : ℝ), 0, 0), ⟨bernoulliMeasure_mem_unitLaws 0, ?_⟩, Ber((1 : ℝ), 0, q),
    ⟨bernoulliMeasure_mem_unitLaws q, ?_⟩, ?_⟩, imed, isIMED_imed⟩
  all_goals simp only [integral_bernoulli, Set.Icc.coe_zero, q]; norm_num

/-- `Incognita.Statements.P019.families_gaussian` has no hypothesis. Its class contains `𝒩(0, 1)`
and `𝒩(1, 1)`, and the policy of [CHK18] with LML's tie rule is a box. -/
lemma families_gaussian_satisfiable :
    (∃ P ∈ gaussianLaws, ∃ Q ∈ gaussianLaws, P[id] < Q[id]) ∧
      ∃ box : Algorithm Unit (Fin 2) ℝ, IsIndexPolicy box chkIndex :=
  ⟨⟨_, gaussianReal_mem_gaussianLaws 0 one_pos, _, gaussianReal_mem_gaussianLaws 1 one_pos,
    by simp⟩, _, isIndexPolicy_indexAlgorithm _ measurable_chkIndex⟩

/-- `Incognita.Statements.P019.families_exp_family`: the family of `ρ = 𝒩(0, 1)`. Every family has a
box that follows the index of KL-UCB, the one with LML's tie rule. -/
lemma families_exp_family_satisfiable :
    (∃ ρ : Measure ℝ, NeZero ρ ∧ IsOpen (integrableExpSet id ρ) ∧
      (integrableExpSet id ρ).Nonempty) ∧
      ∀ ρ : Measure ℝ, ∃ box : Algorithm Unit (Fin 2) ℝ,
        IsIndexPolicy box (expFamilyIndex ρ (anytimeLevel (-3) 0 0)) := by
  have hu : integrableExpSet id (gaussianReal 0 1) = Set.univ := integrableExpSet_id_gaussianReal
  exact ⟨⟨gaussianReal 0 1, inferInstance, hu ▸ isOpen_univ, hu ▸ Set.univ_nonempty⟩,
    fun ρ ↦ ⟨_, isIndexPolicy_indexAlgorithm _ fun n ↦ measurable_expFamilyIndex ρ _ n⟩⟩

/-- `Incognita.Statements.P019.families_heavy_tails`: `γ = D = 1`. The class contains `δ_0` and
`δ_{1/2}`. -/
lemma families_heavy_tails_satisfiable :
    ∃ γ D : ℝ, 0 < γ ∧ 0 < D ∧ ∃ P ∈ {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))},
      ∃ Q ∈ {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))}, P[id] < Q[id] := by
  refine ⟨1, 1, one_pos, one_pos, Measure.dirac 0, ⟨dirac_zero_mem_momentLaws one_pos, by simp⟩,
    Measure.dirac (1 / 2), ⟨⟨inferInstance, ?_⟩, ?_⟩, ?_⟩
  · rw [lintegral_dirac]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  · rw [integral_dirac, Real.one_rpow]
    norm_num
  · simp

/-! ### An optimal box on the Gaussian laws of variance `1` -/

section Ucb

variable {α : Type*} [DecidableEq α] [MeasurableSpace α]

/-- An expected number of pulls that is eventually at most `c log T` is at most `C log T` for all
`T ≥ 2`, for some `C`. -/
lemma exists_le_log_of_eventually_le (alg : Algorithm Unit α ℝ) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    {a : α} {c : ℝ} (h : ∀ᶠ T : ℕ in atTop, ∫ ω, (pullCount IT.action a T ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ c * Real.log T) :
    ∃ C : ℝ, ∀ T : ℕ, 2 ≤ T → ∫ ω, (pullCount IT.action a T ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log T := by
  have hO : (fun T : ℕ ↦ ∫ ω, (pullCount IT.action a T ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν))) =O[atTop] fun T : ℕ ↦ Real.log T := by
    refine .of_bound |c| ?_
    filter_upwards [h] with T hT
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _), Real.norm_eq_abs,
      ← abs_mul]
    exact hT.trans (le_abs_self _)
  obtain ⟨C, -, hC⟩ := Asymptotics.bound_of_isBigO_nat_atTop hO
  refine ⟨C, fun T hT ↦ ?_⟩
  have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  simpa only [Real.norm_of_nonneg hlog.le] using (le_abs_self _).trans (hC hlog.ne')

/-- The asymptotic bound of LMLExplore's `ucbF 1` for rewards `𝒩(μ_a, 1)`. -/
lemma ucbF_eventually_le [Fintype α] [Nonempty α] [MeasurableSingletonClass α]
    (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (hν : ∀ a, ν a ∈ Set.range fun μ ↦ gaussianReal μ 1) {a : α} (ha : 0 < gap ν a) {c : ℝ}
    (hc : 2 / gap ν a ^ 2 < c) :
    ∀ᶠ T : ℕ in atTop, ∫ ω, (pullCount IT.action a T ω : ℝ)
      ∂(trajMeasure (ucbF 1) (Environment.bandit ν)) ≤ c * Real.log T := by
  refine UCBF.integral_pullCount_eventually_le
    (IT.isAlgEnvSeq_trajMeasure (ucbF 1) (Environment.bandit ν)) (fun b ↦ ?_) one_ne_zero a ha
    (by simpa using hc)
  obtain ⟨μ, hμ⟩ := hν b
  rw [← hμ]
  simpa using LMLExplore.hasSubgaussianMGF_sub_of_hasLaw_gaussianReal
    (HasLaw.id (μ := gaussianReal μ 1))

end Ucb

/-- **Witness** of `IsOptimalBox`: LMLExplore's asymptotically optimal UCB for two arms is an
optimal box on the Gaussian laws of variance `1`. -/
lemma isOptimalBox_ucbF :
    IsOptimalBox (Set.range fun μ ↦ gaussianReal μ 1) (ucbF 1 : Algorithm Unit (Fin 2) ℝ) where
  isLogarithmicBox P hP Q hQ _ _ hPQ := by
    refine ⟨exists_le_log_of_eventually_le _ _ (ucbF_eventually_le _
      (Fin.forall_fin_two.2 ⟨hP, hQ⟩) ?_ (lt_add_one _)),
      exists_le_log_of_eventually_le _ _ (ucbF_eventually_le _
        (Fin.forall_fin_two.2 ⟨hQ, hP⟩) ?_ (lt_add_one _))⟩
    · rw [gap, iSup_pairBandit, max_eq_right hPQ.le]
      exact sub_pos.2 hPQ
    · rw [gap, iSup_pairBandit, max_eq_left hPQ.le]
      exact sub_pos.2 hPQ
  boxRate_le P hP Q hQ _ _ hPQ := by
    have hgap : gap (pairBandit P Q) 0 = Q[id] - P[id] := by
      rw [gap, iSup_pairBandit, max_eq_right hPQ.le, pairBandit_zero]
    have hd : 0 < (Q[id] - P[id]) ^ 2 / 2 := by have := sub_pos.2 hPQ; positivity
    have hK : dInf (Set.range fun μ ↦ gaussianReal μ 1) P Q[id] =
        ENNReal.ofReal ((Q[id] - P[id]) ^ 2 / 2) := by
      obtain ⟨p, rfl⟩ := hP
      have hp : (gaussianReal p 1)[id] = p := integral_id_gaussianReal
      simp only [hp] at hPQ ⊢
      simpa using dInf_range_gaussianReal one_ne_zero hPQ.le
    rw [hK, ← ENNReal.ofReal_inv_of_pos hd]
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (inv_nonneg.2 hd.le) (NNReal.coe_nonneg δ)]
    have h := ucbF_eventually_le (pairBandit P Q) (Fin.forall_fin_two.2 ⟨hP, hQ⟩)
      (a := 0) (hgap ▸ sub_pos.2 hPQ) (c := ((Q[id] - P[id]) ^ 2 / 2)⁻¹ + δ)
      (by rw [hgap, inv_div]; exact lt_add_of_pos_right _ hδ)
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [h, eventually_ge_atTop 2] with n hn hn2
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (Real.log_pos ?_)).2 hn)
    exact_mod_cast hn2

/-- `Incognita.Statements.P019.families_transfer`: the exponential family of `𝒩(0, 1)`, that is the
laws `𝒩(μ, 1)`, with the box of `isOptimalBox_ucbF`, `β₀ = 1` and the instance
`(𝒩(0, 1), 𝒩(1, 1))`, whose first arm is sub-optimal. The grid `dexpTwo` of
`main_optimal_box_satisfiable` satisfies the conditions of the claims on the grid. -/
lemma families_transfer_satisfiable :
    ∃ (F : Set (Measure ℝ)) (_ : Fin (Fintype.card (Fin 2)) ≃ Fin 2)
      (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ) (ν : Kernel (Fin 2) ℝ) (_ : IsMarkovKernel ν)
      (a : Fin 2),
      (F = {P ∈ unitLaws | P[id] < 1} ∨
        (∃ ρ : Measure ℝ, NeZero ρ ∧ IsOpen (integrableExpSet id ρ) ∧
          (integrableExpSet id ρ).Nonempty ∧ F = ρ.expFamily id '' integrableExpSet id ρ) ∨
        F = gaussianLaws ∨
        ∃ γ D : ℝ, 0 < γ ∧ 0 < D ∧ F = {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))}) ∧
      2 ≤ Fintype.card (Fin 2) ∧ IsOptimalBox F box ∧ 1 ≤ β₀ ∧
      ν ∈ productClass (fun _ ↦ F) ∧ 0 < gap ν a := by
  have hu : integrableExpSet id (gaussianReal 0 1) = Set.univ := integrableExpSet_id_gaussianReal
  have hF := LMLExplore.image_expFamily_gaussianReal 0 (one_ne_zero (α := ℝ≥0))
  rw [hu, interior_univ] at hF
  refine ⟨_, (Fintype.equivFin (Fin 2)).symm, ucbF 1, 1,
    pairBandit (gaussianReal 0 1) (gaussianReal 1 1), inferInstance, 0,
    .inr (.inl ⟨gaussianReal 0 1, inferInstance, hu ▸ isOpen_univ, hu ▸ Set.univ_nonempty, ?_⟩),
    by simp, isOptimalBox_ucbF, le_rfl, pairBandit_mem_productClass.2 ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, ?_⟩
  · rw [hu, hF]
  · rw [gap, iSup_pairBandit, pairBandit_zero]
    simp

end Incognita.P019
