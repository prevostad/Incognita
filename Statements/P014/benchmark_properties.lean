/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Benchmark
public import Incognita.BatchedBandits.Instances

/-! # P014, `lem:bench`: properties of the benchmark

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Lemma `lem:bench`] Let `g` be a grid with `limsup_ℓ x_ℓ < ∞`, `ν ∈ 𝒫` with a
sub-optimal arm and `ϑ` a window. There is `C` with `β_j(ϑ) ≤ C log t_j` for every `j ≥ 1`. For
every `ℓ ≥ 1` the minimum in `Γ_ℓ(ϑ)` is attained, and `S(ν) log t_ℓ ≤ Γ_ℓ(ϑ)`; moreover
`Γ_ℓ(ϑ) = O(log t_ℓ)`. For `ℓ` large, the constraints with `t_j ≥ 2 t_ℓ` hold for every `κ`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`.
* `limsup x_ℓ < ∞` is `∃ X, ∀ᶠ ℓ in atTop, x_ℓ ≤ X`, as in `Incognita.Statements.P014.main_lower`.
* `β_ℓ(ϑ)` is `g.windowLevel ϑ ℓ` and `Γ_ℓ(ϑ)` is `benchmark g ν ϑ ℓ`, defined as an infimum. "The
  minimum is attained" is `IsLeast`: `Γ_ℓ(ϑ)` is the value of the objective at an admissible `κ`,
  and it is at most its value at every admissible `κ`. The admissible set is `sharingSet` with the
  data of the definition of `benchmark`.
* In the last claim `κ` ranges over the vectors with `κ_a ≥ 0` for the sub-optimal arms, the first
  constraint of Definition `def:bench`. The rank `j` is at least `ℓ`, as there. -/
theorem Incognita.Statements.P014.benchmark_properties {α : Type*}
    [Fintype α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α) (hsub : ∃ a : α, 0 < gap ν a)
    {ϑ : ℕ → ℝ} (hϑ : g.IsWindow ϑ) :
    (∃ C : ℝ, ∀ j, 1 ≤ j → g.windowLevel ϑ j ≤ C * Real.log (g.t j)) ∧
    (∀ ℓ, 1 ≤ ℓ →
      IsLeast ((fun κ : α → ℝ ↦ ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a), gap ν a * κ a) ''
        sharingSet (Finset.univ.filter fun a ↦ 0 < gap ν a) 0
          (fun (j : Set.Ici ℓ) a ↦ g.windowLevel ϑ j /
            (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal)
          fun j ↦ (g.t j : ℝ) - g.t ℓ) (benchmark g ν ϑ ℓ) ∧
      (∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a),
        gap ν a / (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal) *
          Real.log (g.t ℓ) ≤ benchmark g ν ϑ ℓ) ∧
    (∃ C : ℝ, ∀ᶠ ℓ in atTop, benchmark g ν ϑ ℓ ≤ C * Real.log (g.t ℓ)) ∧
    ∀ᶠ ℓ in atTop, ∀ κ : α → ℝ, (∀ a, 0 < gap ν a → 0 ≤ κ a) → ∀ j, ℓ ≤ j → 2 * g.t ℓ ≤ g.t j →
      ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a), max (g.windowLevel ϑ j /
        (LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ y, id y ∂(ν b))).toReal - κ a) 0 ≤
          (g.t j : ℝ) - g.t ℓ := by
  sorry
