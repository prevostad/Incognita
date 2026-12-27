/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.ValuesAttained
public import Incognita.StochasticBandits.AnytimeGameChecks
public import Incognita.StochasticBandits.PosteriorStatesChecks
public import Incognita.StochasticBandits.WorstCaseRegret

/-! # Joint satisfiability of the hypotheses of the frozen statements of P017

For each frozen statement `Incognita.Statements.P017.<name>`, the lemma
`Incognita.P017.<name>_satisfiable` exhibits an explicit instance that satisfies all its hypotheses
at once. The arms are `Bool` (`K = 2`), the class is the set of the laws on `[0, 1]`, which is
regular with `σ̄ = 1/2` (`isRegular_unitLaws`), and the policies of the limit games are those that
always pull one arm (`exists_isHalfLinePolicy`, `exists_isLimitPolicy`). The statements about the
values of the games have no hypothesis but `K ≥ 2`: their witness is `K = 2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

open scoped NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

/-- Two arms: `Bool` is nontrivial and has `K = 2`. -/
lemma two_arms : Nontrivial Bool ∧ Fintype.card Bool = 2 := ⟨inferInstance, rfl⟩

/-! ### Theorems `thm:main`, `thm:lower`, `thm:attain` and `thm:strict` -/

/-- `main_lower`: two arms, the laws on `[0, 1]`, which are rich with `σ̄ = 1/2 > 0`, and the policy
that always pulls the arm `true`. -/
lemma main_lower_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar : ℝ), 0 < σbar ∧ RegularR2 C σbar ∧
      Nonempty (Algorithm Unit Bool ℝ) :=
  ⟨inferInstance, _, _, by norm_num, isRegular_unitLaws.2,
    ⟨Algorithm.const (Measure.dirac true)⟩⟩

/-- `main_upper`: two arms, the laws on `[0, 1]`, which are regular with `σ̄ = 1/2`, and `ε = 1`. -/
lemma main_upper_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar ε : ℝ), IsRegular C σbar ∧ 0 < ε :=
  ⟨inferInstance, _, _, 1, isRegular_unitLaws, one_pos⟩

/-- `main_price`: two arms, the laws on `[0, 1]`, which are regular with `σ̄ = 1/2`, and the policy
that always pulls the arm `true`. -/
lemma main_price_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar : ℝ), IsRegular C σbar ∧
      Nonempty (Algorithm Unit Bool ℝ) :=
  ⟨inferInstance, _, _, isRegular_unitLaws, ⟨Algorithm.const (Measure.dirac true)⟩⟩

/-- `strict`: two arms. -/
lemma strict_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `lower_window`: two arms, the laws on `[0, 1]`, which are rich with `σ̄ = 1/2 > 0`, and
`ε = 1`. -/
lemma lower_window_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar ε : ℝ), 0 < σbar ∧ RegularR2 C σbar ∧ 0 < ε :=
  ⟨inferInstance, _, _, 1, by norm_num, isRegular_unitLaws.2, one_pos⟩

/-- `attain_upper`: two arms, the laws on `[0, 1]`, `[a, b] = [0, 1]`, `σ̄ = σ_p = 1/2` and
`ε = 1`. -/
lemma attain_upper_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (a b σbar σp ε : ℝ), C.Nonempty ∧ 0 < σbar ∧
      C ⊆ subGaussClass a b σbar σp ∧ 0 < ε :=
  ⟨inferInstance, _, 0, 1, 1 / 2, 1 / 2, 1, ⟨_, BatchedBandits.bernoulliMeasure_mem_unitLaws 0⟩,
    by norm_num, unitLaws_subset_subGaussClass, one_pos⟩

/-- `attain_exact`: two arms and the laws on `[0, 1]`, which are regular with `σ̄ = 1/2`. -/
lemma attain_exact_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar : ℝ), IsRegular C σbar :=
  ⟨inferInstance, _, _, isRegular_unitLaws⟩

/-! ### Propositions `prop:value`, `prop:selfsimilar` and `prop:known-average` -/

/-- `value_attained`: two arms. -/
lemma value_attained_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `value_window`: two arms. -/
lemma value_window_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `value_bounds`: two arms. -/
lemma value_bounds_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `value_mono`: two arms, and three arms on the right-hand side. -/
lemma value_mono_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `selfsimilar_policy`: two arms. -/
lemma selfsimilar_policy_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `selfsimilar_value`: two arms. -/
lemma selfsimilar_value_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `known_average`: the statement has no hypothesis; the policies `Q` of its inequality exist. -/
lemma known_average_satisfiable :
    ∃ Q : Measure (OmegaHalfLine (Fin 2)), IsHalfLinePolicy (Fin 2) Q :=
  exists_isHalfLinePolicy

/-! ### Lemma `lem:scaling` -/

/-- `scaling_rescale`: two arms, a policy on `[0, ∞)` and a policy on `[0, 1]`, at `t = 1`. -/
lemma scaling_rescale_satisfiable :
    Nontrivial Bool ∧
      (∃ (Q : Measure (OmegaHalfLine Bool)) (t : ℝ≥0), IsHalfLinePolicy Bool Q ∧ 0 < t) ∧
      ∃ (Q : Measure (Omega Bool)) (t : I), IsLimitPolicy Bool Q ∧ 0 < t :=
  ⟨inferInstance, exists_isHalfLinePolicy.imp fun _ hQ ↦ ⟨1, hQ, one_pos⟩,
    Incognita.P001.exists_isLimitPolicy.imp fun _ hQ ↦ ⟨1, hQ, one_pos⟩⟩

/-- `scaling_extend`: two arms, a policy on `[0, 1]` and `L = 1`. -/
lemma scaling_extend_satisfiable :
    Nontrivial Bool ∧ ∃ (Q : Measure (Omega Bool)) (L : ℝ≥0), IsLimitPolicy Bool Q ∧ 0 < L :=
  ⟨inferInstance, Incognita.P001.exists_isLimitPolicy.imp fun _ hQ ↦ ⟨1, hQ, one_pos⟩⟩

/-- `scaling_translate`: two arms, `t = 1`, a limit policy that is invariant by every translation
(P001's `prop:four`(c)), so by that of `c = 1`, and the function `ψ = 1`. -/
lemma scaling_translate_satisfiable :
    Nontrivial Bool ∧ ∃ (t : I) (Q : Measure (Omega Bool)) (c : ℝ) (ψ : Omega Bool → ENNReal),
      0 < t ∧ IsLimitPolicy Bool Q ∧ c ≠ 0 ∧ translate Bool c Q = Q ∧
        Measurable[filtration Bool t] ψ := by
  obtain ⟨Q, hQ⟩ := exists_isInvariantPolicy (α := Bool)
  exact ⟨inferInstance, 1, Q, 1, fun _ ↦ 1, one_pos, hQ.isLimitPolicy, one_ne_zero,
    hQ.translate_eq 1, measurable_const⟩

/-- `scaling_compact`: two arms and a constant sequence of policies on `[0, ∞)`. -/
lemma scaling_compact_satisfiable :
    Nontrivial Bool ∧ ∃ Qs : ℕ → Measure (OmegaHalfLine Bool), ∀ n, IsHalfLinePolicy Bool (Qs n) :=
  ⟨inferInstance, exists_isHalfLinePolicy.elim fun Q hQ ↦ ⟨fun _ ↦ Q, fun _ ↦ hQ⟩⟩

end Incognita.P017
