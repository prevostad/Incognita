/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-! # The local game after a tie, and the spiders

The objects of [INC-P017, Definitions `def:local` and `def:spider`]: the game that remains on a
short window after a tie of the leaders of a policy, which has no prior, and the policies that
follow the leader in this game.

The arms of the paper's set `J` are a finite type `α`, the vectors `(v_j)_{j ∈ J}` are a family
`v : α → E` in a real inner product space, and the paper's `𝒲_J` is `IsLimitPolicy α` (the limit
policies on `[0, 1]` for the arms `α`), whose rewards and clocks `(χ, ω)` are the two components of
a point of `Omega α`.

## Main definitions

* `clockMeasure τ j`: the measure `dτ_j` on `[0, 1]` of the clock of the arm `j`.
* `localPayoff v r R`: the payoff `Γ_r(R) = E_R[∑_j ∫_0^r ⟨Y(s), v_j⟩ dω_j(s)]`, `Y = ∑_j χ_j v_j`.
* `IsLocalWeights v w`: `w` is the vector of the weights of the game.
* `spiderLeg v w j`, `IsSpider v w R`: the leg of the arm `j`, and the spiders.

The checks of AGENTS.md §6.4 are in `Incognita.StochasticBandits.LocalGameChecks`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal unitInterval RealInnerProductSpace

namespace Incognita.StochasticBandits.LimitGame

variable {α : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Classical in
/-- The **measure of a clock**, `dτ_j` on `[0, 1]`: the Stieltjes measure of `t ↦ τ_j(t)`, which
gives the mass `τ_j(b) - τ_j(a)` to `(a, b]` (`clockMeasure_Ioc`). It is used for the clocks
`τ ∈ allocations α`, which are nondecreasing; by convention it is `0` when `t ↦ τ_j(t)` is not
nondecreasing. -/
noncomputable def clockMeasure (τ : C(I, α → ℝ)) (j : α) : Measure I :=
  if h : Monotone fun t ↦ τ t j then h.stieltjesFunction.measure else 0

variable [Fintype α]

/-- The **payoff of the local game** at the horizon `r` [INC-P017, Definition `def:local`]:
`Γ_r(R) = E_R[∑_j ∫_0^r ⟨Y(s), v_j⟩ dω_j(s)]` with `Y = ∑_l χ_l v_l`, for a limit policy `R` whose
rewards and clocks are written `(χ, ω)`. The inner integrals are Stieltjes integrals against the
clocks. -/
noncomputable def localPayoff (v : α → E) (r : I) (R : Measure (Omega α)) : ℝ :=
  ∫ p, ∑ j, ∫ s in Set.Ioc 0 r, ⟪∑ l, p.1 s l • v l, v j⟫ ∂clockMeasure p.2 j ∂R

/-- The **weights of the local game** [INC-P017, Definition `def:local`]: `w` has `∑_j w_j = 1`, and
`v̂ = ∑_j w_j v_j` is the point of the affine hull of the `v_j` that is closest to `0`. The points
of the affine hull are the `∑_j w'_j v_j` with `∑_j w'_j = 1`. The weights exist
(`exists_isLocalWeights`), and they are unique when the `v_j` are affinely independent
(`IsLocalWeights.unique`). -/
structure IsLocalWeights (v : α → E) (w : α → ℝ) : Prop where
  sum_eq_one : ∑ j, w j = 1
  norm_le : ∀ w' : α → ℝ, ∑ j, w' j = 1 → ‖∑ j, w j • v j‖ ≤ ‖∑ j, w' j • v j‖

omit [Fintype α] in
/-- The **leg of the arm `j`** [INC-P017, Definition `def:spider`, (S1)]: the rewards
`x = -L w + p e_j`, `L, p ∈ ℝ`, with `p ⟨v_j - v_k, v_j⟩ ≥ 0` for every arm `k`. -/
def spiderLeg [DecidableEq α] (v : α → E) (w : α → ℝ) (j : α) : Set (α → ℝ) :=
  {x | ∃ L p : ℝ, x = -L • w + p • Pi.single j 1 ∧ ∀ k, 0 ≤ p * ⟪v j - v k, v j⟫}

/-- A **spider** of the local game of the vectors `v` with the weights `w` [INC-P017, Definition
`def:spider`]: a limit policy `R` such that, almost surely, (S1) at every time the rewards are on
the leg of some arm, and (S2) on every interval `A` of times at which the rewards are not in `ℝ w`,
this arm `j` can be chosen constant and the rewards of the other arms are constant. An interval of
`[0, 1]` is a set `A` with `A.OrdConnected`. -/
structure IsSpider [DecidableEq α] (v : α → E) (w : α → ℝ) (R : Measure (Omega α)) : Prop where
  isLimitPolicy : IsLimitPolicy α R
  mem_leg : ∀ᵐ p ∂R, ∀ s : I, ∃ j, p.1 s ∈ spiderLeg v w j
  leg_const : ∀ᵐ p ∂R, ∀ A : Set I, A.OrdConnected →
    (∀ s ∈ A, p.1 s ∉ Submodule.span ℝ {w}) →
      ∃ j, (∀ s ∈ A, p.1 s ∈ spiderLeg v w j) ∧
        ∀ k ≠ j, ∀ s ∈ A, ∀ t ∈ A, p.1 s k = p.1 t k

end Incognita.StochasticBandits.LimitGame
