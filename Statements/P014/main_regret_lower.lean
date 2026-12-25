/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P014, `thm:main`(iii): the lower bound for the regret

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:main`(iii), lower bound] Let `g` be a grid with `limsup_ℓ x_ℓ < ∞`, `π`
a learner batched on `g` and consistent at its batch ends, and `ν ∈ 𝒫` with `E_ν[N_a(t_ℓ)] = O(log
t_ℓ)` for every sub-optimal arm `a`. Then `liminf_ℓ R_ν(t_ℓ) / log t_{ℓ+2} ≥ S(ν)`, with `S(ν) =
∑_{a : Δ_a > 0} Δ_a / 𝒦_a`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. `limsup x_ℓ < ∞` is written as in
`Incognita.Statements.P014.main_lower`. The regret `R_ν(t) = ∑_c Δ_c E_ν[N_c(t)]` is written as this
sum, with `Δ_c = gap ν c`, as in P000. -/
theorem Incognita.Statements.P014.main_regret_lower {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X)
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g (unitBandits α))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    (hlog : ∀ a : α, 0 < gap ν a → ∃ C : ℝ, ∀ᶠ ℓ in atTop,
      ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤
        C * Real.log (g.t ℓ)) :
    ∀ c' < ∑ c ∈ Finset.univ.filter (fun c ↦ 0 < gap ν c),
        gap ν c / (LMLExplore.Bandits.dInf unitLaws (ν c) (⨆ b, ∫ y, id y ∂(ν b))).toReal,
      ∀ᶠ ℓ in atTop, c' < (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log (g.t (ℓ + 2)) := by
  sorry
