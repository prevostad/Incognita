/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box
public import Incognita.StochasticBandits.FirstOrderIndices

/-! # P019, `cor:families`(b): KL-UCB is an optimal box for an exponential family

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Learning Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

/-- [INC-P019, Corollary `cor:families`(b), with its sentence "In each case"] Let `F` be a canonical
regular one-parameter exponential family.
1. For all `P, Q ∈ F` with `m(P) < m(Q)`, the pair `(P, m(Q))` is regular in `F`.
2. For every instance `ν` of elements of `F` and every sub-optimal arm `a`,
   `𝒦_a = KL(ν_a, ν_o)` for every optimal arm `o`.
3. KL-UCB is an optimal box on `F`. In particular there is an optimal box.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* As in `Incognita.Statements.P019.ends_exp_family`, the family has the densities `e^{θ y - b(θ)}`
  with respect to a fixed measure `ρ ≠ 0`, for all `θ` in the natural parameter set
  `integrableExpSet id ρ`, which is a non-empty open interval: it is always an interval, so `hreg`
  says that it is open. Its laws are LMLExplore's `ρ.expFamily id θ`.
* KL-UCB [CGMMS13, Algorithm 2] is the index policy for `expFamilyIndex`, with the divergence of the
  family and the level `f(t) = log t + 3 log log t` for `t ≥ 3`, `f(t) = f(3)` for `t < 3`, where
  `t` is the number of rounds played. This level is P009's `anytimeLevel (-3) 0 0`
  (`anytimeLevel_neg_three`). An arm not pulled yet has the index `∞`, so that each arm is pulled
  once first. Ties are arbitrary: the claim is for every learner that follows the index, and it says
  that there is one.
* In 2, "optimal" is `gap ν o = 0`, and the arms are any finite type: `K ≥ 2` follows from the
  existence of a sub-optimal arm.
* The paper does not say that `ρ` is not a point mass. If it is one, `F` has one law, and the
  claims hold because no law of `F` has a smaller mean than another one. -/
theorem Incognita.Statements.P019.families_exp_family {ρ : Measure ℝ} [NeZero ρ]
    (hreg : IsOpen (integrableExpSet id ρ)) (hne : (integrableExpSet id ρ).Nonempty) :
    (∀ P ∈ ρ.expFamily id '' integrableExpSet id ρ, ∀ Q ∈ ρ.expFamily id '' integrableExpSet id ρ,
      P[id] < Q[id] → IsRegularPair (ρ.expFamily id '' integrableExpSet id ρ) P Q[id]) ∧
    (∀ {α : Type*} [Fintype α] [MeasurableSpace α] (ν : Kernel α ℝ),
      ν ∈ productClass (fun _ ↦ ρ.expFamily id '' integrableExpSet id ρ) →
        ∀ a o : α, 0 < gap ν a → gap ν o = 0 →
          LMLExplore.Bandits.dInf (ρ.expFamily id '' integrableExpSet id ρ) (ν a)
            (⨆ b, (ν b)[id]) = klDiv (ν a) (ν o)) ∧
    (∃ box : Algorithm Unit (Fin 2) ℝ,
      IsIndexPolicy box (expFamilyIndex ρ (anytimeLevel (-3) 0 0))) ∧
    ∀ box : Algorithm Unit (Fin 2) ℝ,
      IsIndexPolicy box (expFamilyIndex ρ (anytimeLevel (-3) 0 0)) →
        IsOptimalBox (ρ.expFamily id '' integrableExpSet id ρ) box := by
  sorry
