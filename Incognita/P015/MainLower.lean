/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.LowerLimsup
public import Incognita.P015.Threshold

/-! # P015, `thm:main`(i) and (iv): the lower bounds for Gaussian rewards

Proofs of the frozen statements `Incognita.Statements.P015.main_lower` and
`Incognita.Statements.P015.main_degree` [INC-P015, Theorem `thm:main`(i) and (iv)]. They are the
Gaussian cases of `lower_limsup` (with the value of the supremum, `lower_sup_gaussian`) and of
`uniform_degree`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits
open Incognita.BatchedBandits

namespace Incognita.P015

/-- [INC-P015, Theorem `thm:main`(i)] In the Gaussian case, for a `β`-uniform batched learner on a
grid with `x_ℓ → x > 1`, the upper limit of `E_μ[N_a(t_ℓ)] / log t_ℓ` is at least
`(2 / Δ_a²) x² (x + β) / (1 + β)`. -/
theorem main_lower {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {β : ℝ} (hβ : 0 < β) (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hu : IsGapUniform alg g (meanClass (gaussianReal 0 1) (Set.Icc 0 1)) β)
    {μ : α → ℝ} (hμ : ∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) (hM : ⨆ c, μ c < 1)
    {a : α} (ha : μ a < ⨆ c, μ c) :
    ∀ c < 2 / ((⨆ c, μ c) - μ a) ^ 2 * x ^ 2 * ((x + β) / (1 + β)), ∃ᶠ ℓ in atTop,
      c < (∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (meanBandit (gaussianReal 0 1) μ)))) /
          Real.log (g.t ℓ) := by
  rw [← lower_sup_gaussian hK hx hβ hμ hM ha]
  exact (lower_limsup hK (gaussianReal 0 1) zero_lt_one
    (fun m _ ↦ LMLExplore.mem_expFamilyMeans_gaussianReal 0 one_ne_zero m) hx g hg hβ alg hb hu hμ
    hM ha).1

/-- [INC-P015, Theorem `thm:main`(iv)] In the Gaussian case, no batched learner on a grid with
`x_ℓ → x > 1` is `β`-uniform for `0 < β < x`. -/
theorem main_degree {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α)
    {x : ℝ} (hx : 1 < x) (g : Grid (Fintype.card α)) (hg : Tendsto g.ratio atTop (nhds x))
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 x) (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g) :
    ¬ IsGapUniform alg g (meanClass (gaussianReal 0 1) (Set.Icc 0 1)) β := fun hu ↦
  hβ.2.not_ge (uniform_degree hK (gaussianReal 0 1) zero_lt_one
    (fun m _ ↦ LMLExplore.mem_expFamilyMeans_gaussianReal 0 one_ne_zero m) hx g hg hβ.1 alg hb hu)

end Incognita.P015
