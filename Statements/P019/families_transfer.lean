/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftLevels

/-! # P019, `cor:families`: the optimal constants in the four models

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Corollary `cor:families`, its sentence "So … holds for every instance and every
sub-optimal arm"] The sentence says that the part (iii) of Theorem `thm:main` holds without its
hypothesis of regularity. Let `F` be one of the four classes of the corollary: the laws on `[0, 1]`
with mean smaller than `1`; a canonical regular one-parameter exponential family; the Gaussian laws
of positive variance; for some `γ, D > 0`, the laws with `∫ |y|^{1+γ} P(dy) ≤ D` and mean smaller
than `D^{1/(1+γ)}`. Let `K ≥ 2`, `box` an optimal box on `F`, `ν` an instance of elements of `F` and
`a` a sub-optimal arm. Then:
1. On every grid with bounded ratios and long batches, `E_ν[N_a(t_ℓ)] / log t_{ℓ+2} → 1 / 𝒦_a`
   for `Lift_3`.
2. For every `ε > 0`, every `x ∈ [1, ∞)` and every grid with limit `x`, for `Lift_0^ε`,
   `x² / 𝒦_a ≤ liminf_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ` and
   `limsup_ℓ E_ν[N_a(t_ℓ)] / log t_ℓ ≤ (1 + ε) x² / 𝒦_a`.
3. On these grids, no learner batched on `g` and consistent at the batch ends of `g` on `F` has
   `limsup_ℓ E_ν[N_a(t_ℓ)] / log t_{ℓ+2} < 1 / 𝒦_a`.

The conventions common to the frozen statements of P019 are in the docstring of
`Incognita.Statements.P019.main_three_ends`.
* The conclusion is that of `Incognita.Statements.P019.main_optimal_box`, whose docstring gives its
  form. There is no hypothesis that `(ν_a, m⋆)` is regular: in these classes it always is.
* The box is any optimal box. The statements `families_bounded`, `families_exp_family`,
  `families_gaussian` and `families_heavy_tails` say that IMED, KL-UCB and the policies of [CHK18]
  and [AJK21] are optimal boxes on these classes, which are written as there. -/
theorem Incognita.Statements.P019.families_transfer {F : Set (Measure ℝ)}
    (hF : F = {P ∈ unitLaws | P[id] < 1} ∨
      (∃ ρ : Measure ℝ, NeZero ρ ∧ IsOpen (integrableExpSet id ρ) ∧
        (integrableExpSet id ρ).Nonempty ∧ F = ρ.expFamily id '' integrableExpSet id ρ) ∨
      F = gaussianLaws ∨
      ∃ γ D : ℝ, 0 < γ ∧ 0 < D ∧ F = {P ∈ momentLaws γ D | P[id] < D ^ (1 / (1 + γ))})
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsOptimalBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ productClass (fun _ ↦ F)) {a : α}
    (ha : 0 < gap ν a) :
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
