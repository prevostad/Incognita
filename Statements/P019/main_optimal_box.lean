/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftLevels

/-! # P019, `thm:main`(iii): the constants for an optimal box

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Theorem `thm:main`(iii)] Let `F` be a class, `K ≥ 2` and `box` an optimal box on
`F`. Let `ν` be an instance of elements of `F` and `a` a sub-optimal arm such that `(ν_a, m⋆)` is
regular in `F`.
1. On every grid with bounded ratios and long batches, `E_ν[N_a(t_ℓ)] / log t_{ℓ+2} → 1 / 𝒦_a`
   for `Lift_3`: the limit in (i) exists and equals `1 / 𝒦_a`.
2. For every `ε > 0`, every `x ∈ [1, ∞)` and every grid with limit `x`, for `Lift_0^ε`,
   `x² / 𝒦_a ≤ liminf_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ` and
   `limsup_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ ≤ (1 + ε) x² / 𝒦_a`.
3. On these grids, no learner batched on `g` and consistent at the batch ends of `g` on `F` has
   `limsup_ℓ E_ν[N_a(t_ℓ)] / log t_{ℓ+2} < 1 / 𝒦_a`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* The box is logarithmic by the definition of an optimal box.
* The middle inequality `liminf ≤ limsup` of the display holds for every sequence: it is left out.
* In 3, "these grids" are those of 1 and those of 2, hence the disjunction; "no learner has
  `limsup < 1 / 𝒦_a`" is `1 / 𝒦_a ≤ limsup` for every learner.
* `β₀ ≥ 1` is the parameter of Definition `def:params`. -/
theorem Incognita.Statements.P019.main_optimal_box {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsOptimalBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) {a : α}
    (ha : 0 < gap ν a) (hreg : IsRegularPair F (ν a) (⨆ b, (ν b)[id])) :
    (∀ g : Grid (Fintype.card α), (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) → g.HasLongBatches →
      Tendsto (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure (liftThree e box β₀ g) (Environment.bandit ν))) / Real.log (g.t (ℓ + 2))))
          atTop (nhds (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ x : ℝ, 1 ≤ x → ∀ g : Grid (Fintype.card α),
      Tendsto g.ratio atTop (nhds x) →
        ENNReal.ofReal (x ^ 2) * (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹ ≤
          liminf (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (liftZero e box β₀ ε g) (Environment.bandit ν))) /
              Real.log (g.t ℓ))) atTop ∧
        limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure (liftZero e box β₀ ε g) (Environment.bandit ν))) /
            Real.log (g.t ℓ))) atTop ≤ ENNReal.ofReal ((1 + ε) * x ^ 2) *
              (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹) ∧
    (∀ g : Grid (Fintype.card α),
      ((∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) ∧ g.HasLongBatches ∨
        ∃ x : ℝ, 1 ≤ x ∧ Tendsto g.ratio atTop (nhds x)) →
      ∀ π : Algorithm Unit α ℝ, IsBatched π g →
        IsConsistentAtBatchEnds π g (productClass (fun _ ↦ F)) →
          (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹ ≤
            limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
              ∂(trajMeasure π (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)))) atTop) := by
  sorry
