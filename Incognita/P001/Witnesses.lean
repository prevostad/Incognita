/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.MinimaxConstants

/-! # Joint satisfiability of the hypotheses of the frozen statements of P001

For each frozen statement `Incognita.Statements.P001.<name>`, the lemma
`Incognita.P001.<name>_satisfiable` exhibits an explicit instance that satisfies all its
hypotheses at once. The arms are `Bool` (two arms, `K = 2`), which has every instance the
statements ask for (`Fintype`, `Nontrivial`, `DecidableEq`, `MeasurableSingletonClass`). The
statements about the value of the limit game have no other hypothesis: their witness is `K = 2`.
The regular class is the set of the laws on `[0, 1]`, with variance `1/2`
(`isRegular_unitLaws`).
-/

@[expose] public section

open MeasureTheory

namespace Incognita.P001

open Incognita.StochasticBandits

/-- Two arms: `Bool` is nontrivial and has `K = 2`. -/
lemma two_arms : Nontrivial Bool ∧ Fintype.card Bool = 2 := ⟨inferInstance, rfl⟩

/-- `tendsto_minimaxRegret`: the laws on `[0, 1]` form a regular class with variance `1/2`. -/
lemma tendsto_minimaxRegret_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar : ℝ), 0 < σbar ∧ IsRegular C σbar :=
  ⟨inferInstance, _, _, by norm_num, isRegular_unitLaws⟩

/-- `lower_bound`: the laws on `[0, 1]` satisfy (R2) with `σ̄ = 1/2 > 0`. -/
lemma lower_bound_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar : ℝ), 0 < σbar ∧ RegularR2 C σbar :=
  ⟨inferInstance, _, _, by norm_num, isRegular_unitLaws.2⟩

/-- `upper_bound`: the laws on `[0, 1]` satisfy (R1) with `σ̄ = 1/2`. -/
lemma upper_bound_satisfiable :
    Nontrivial Bool ∧ ∃ (C : Set (Measure ℝ)) (σbar : ℝ), RegularR1 C σbar :=
  ⟨inferInstance, _, _, isRegular_unitLaws.1⟩

/-- `four_minimax`: two arms. -/
lemma four_minimax_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `four_local`: two arms. -/
lemma four_local_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `four_translate`: two arms and the compact box `H = [-1, 1]²`, which is nonempty. -/
lemma four_translate_satisfiable :
    Nontrivial Bool ∧ ∃ H : Set (Bool → ℝ), IsCompact H ∧ H.Nonempty :=
  ⟨inferInstance, Set.univ.pi fun _ ↦ Set.Icc (-1) 1, isCompact_univ_pi fun _ ↦ isCompact_Icc,
    ⟨0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩⟩

/-- `four_invariant`: two arms. -/
lemma four_invariant_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `four_mono`: two arms. -/
lemma four_mono_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `bounds`: two arms. -/
lemma bounds_satisfiable : Nontrivial Bool ∧ Fintype.card Bool = 2 := two_arms

/-- `bounds_gaussian`: two arms and `T = 4 ≥ 2u⋆(K - 1) = 2u⋆` (`u⋆ < 2`). -/
lemma bounds_gaussian_satisfiable :
    Nontrivial Bool ∧ ∃ T : ℕ, 2 * uStar * ((Fintype.card Bool : ℝ) - 1) ≤ T :=
  ⟨inferInstance, 4, by
    have := uStar_lt_two
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    linarith⟩

end Incognita.P001
