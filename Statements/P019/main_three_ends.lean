/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LiftLevels

/-! # P019, `thm:main`(i): `Lift_3` transfers the constant of the box

One frozen statement of the paper P019 (`papers/P019-sequential-to-batched`); its docstring gives
the statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

/-- [INC-P019, Theorem `thm:main`(i)] Let `F` be a class, `K ≥ 2` and `box` a logarithmic box on
`F`. The learner `Lift_3` belongs to `𝓜_3`. For every grid with bounded ratios and long batches,
every instance `ν` of elements of `F` and every sub-optimal arm `a`,
`limsup_ℓ E_ν[N_a(t_ℓ)] / log t_{ℓ+2} ≤ C_a`.

Conventions common to the frozen statements of P019:
* A class is a set `F` with `IsLawClass F`; an instance of elements of `F` is a kernel `ν` in
  `productClass fun _ ↦ F`. `[IsMarkovKernel ν]`, and `[IsProbabilityMeasure P]` for `P ∈ F`, are
  implied by the membership: they are stated because LML's `trajMeasure` needs them.
* The arms are a finite type `α` with `K = Fintype.card α`; the order of the arms, where the
  learner uses it, is a numbering `e`, and the claims hold for each of them. `[Nonempty α]` is
  implied by `hK`. "`a` is sub-optimal" is `0 < gap ν a`, and `m⋆` is `⨆ b, (ν b)[id]`.
* Learners are LML algorithms, whose policies are kernels: they include the internal randomisation
  `U` of the paper. `N_a(t)` is `pullCount IT.action a t`, the number of pulls in the first `t`
  rounds (numbered from `0`). `E_ν` is the integral for `trajMeasure`.
* A `limsup` or a `liminf` of nonnegative quotients is taken in `ℝ≥0∞`, on `ENNReal.ofReal` of the
  real quotient: it has no junk value. There `1 / 𝒦` is `𝒦⁻¹`, with `1 / 0 = ∞` and `1 / ∞ = 0`.
  The quotient at the finitely many `ℓ` or `t` where the logarithm vanishes plays no role.
* "Bounded ratios" is an upper bound on `x_ℓ` for `ℓ` large, equivalent to `sup_ℓ x_ℓ < ∞`.

In this statement, a learner for imposed grids is the family `g ↦ liftThree e box β₀ g`, and
`InfoModel` contains that each of its members is batched on its grid. The parameter `β₀ ≥ 1` is
the one of Definition `def:params`. -/
theorem Incognita.Statements.P019.main_three_ends {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) :
    InfoModel (3 : ℕ∞) (liftThree e box β₀) ∧
      ∀ g : Grid (Fintype.card α), (∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) → g.HasLongBatches →
        ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) →
          ∀ a : α, 0 < gap ν a →
            limsup (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
              ∂(trajMeasure (liftThree e box β₀ g) (Environment.bandit ν))) /
                Real.log (g.t (ℓ + 2)))) atTop ≤ boxConstant box ν a := by
  sorry
