/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.RobustProfile

/-! # P021, lem:constant (a): the constant is bounded, monotone and Lipschitz

[INC-P021, Lemma (lem:constant), item (a)]. Let `(ν, ν') ∈ Θ`, `a` a suboptimal arm and `β` a
profile. Then `0 ≤ 𝒦_a D_a ≤ 1`; `D_a` is nonincreasing in each coordinate; and, for all
`c, c' ∈ [0, ∞)^M`, `𝒦_a |D_a(c) - D_a(c')| ≤ log(1/(1 - μ⋆)) ∑_i |c_i - c'_i|`.

Form. `c` ranges over the real vectors with `0 ≤ c`. "Nonincreasing in each coordinate" is
`AntitoneOn` on `[0, ∞)^M` for the order of the product, which is the same. `𝒦_a` is finite and
positive, and enters through `toReal` (`Incognita.TransferBandits.toReal_dInf_bestMean_pos`).
-/

@[expose] public section

open ProbabilityTheory LMLExplore.Bandits Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

namespace Incognita.Statements.P021

/-- [INC-P021, Lemma `lem:constant`(a)] `𝒦_a D_a` has values in `[0, 1]`, is nonincreasing in each
coordinate, and is Lipschitz with the constant `log(1/(1 - μ⋆))` for the `ℓ¹` distance. -/
theorem constant_lipschitz {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {a : α} (ha : (ν a)[id] < bestMean ν) :
    (∀ c, 0 ≤ c → (dInf unitLaws (ν a) (bestMean ν)).toReal * robustConstant β ν ν' a c ∈
      Set.Icc (0 : ℝ) 1) ∧
    AntitoneOn (robustConstant β ν ν' a) (Set.Ici 0) ∧
    ∀ c c', 0 ≤ c → 0 ≤ c' → (dInf unitLaws (ν a) (bestMean ν)).toReal *
      |robustConstant β ν ν' a c - robustConstant β ν ν' a c'| ≤
        Real.log (1 / (1 - bestMean ν)) * ∑ i, |c i - c' i| := by
  sorry

end Incognita.Statements.P021
