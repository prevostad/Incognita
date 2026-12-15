/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.EmbedGaussian
public import Incognita.P001.ValuesAttained

/-! # P001, `cor:examples` (last claim): the Gaussian bound on boxes, class `σ ≤ σ̄`

The frozen statement `Incognita.Statements.P001.examples_gaussian_box` [INC-P001, Corollary
`cor:examples` and Corollary `cor:u-gauss`]: for the Gaussian rewards `𝒩(μ, σ²)` with `μ ∈ [a, b]`
and `σ ≤ σ̄`, `R⋆_K(T) ≥ σ̄ √T V_K([-M, M]^K)` for every `M` and every `T ≥ (2 σ̄ M / (b - a))²`.

For `M > 0` it is the subclass `σ = σ̄` (`gaussian_box_fixed_variance`, from `lem:embed`), since the
minimax regret is nondecreasing in the class (`minimaxRegret_mono`). For `M ≤ 0` the box is empty or
`{0}`, whose value is `0` (`valueOn_box_eq_zero`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

/-- The minimax regret is nondecreasing in the class of instances: a larger class has a larger
supremum for every learner. -/
lemma minimaxRegret_mono {α : Type*} [MeasurableSpace α] {E E' : Set (Kernel α ℝ)}
    (hE : E ⊆ E') (T : ℕ) : minimaxRegret E T ≤ minimaxRegret E' T :=
  iInf_mono fun _ ↦ biSup_mono hE

/-- For `M ≤ 0` the box `[-M, M]^K` has value `0`: it is empty or `{0}`, and the instance `h = 0`
has risk `0` under any limit policy (one exists, `exists_isLimitPolicy`). -/
lemma valueOn_box_eq_zero {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {M : ℝ}
    (hM : M ≤ 0) : valueOn α (Set.univ.pi fun _ ↦ Set.Icc (-M) M) = 0 := by
  obtain ⟨Q, hQ⟩ := exists_isLimitPolicy (α := α)
  have hsub : (Set.univ.pi fun _ : α ↦ Set.Icc (-M) M) ⊆ {0} := fun h hh ↦ by
    ext k
    have hk := hh k (Set.mem_univ k)
    simp only [Set.mem_Icc] at hk
    simp only [Pi.zero_apply]
    linarith [hk.1, hk.2]
  refine le_antisymm ((valueOn_mono α hsub).trans ((iInf₂_le Q hQ).trans ?_)) bot_le
  simp [risk_zero]

/-- [INC-P001, Corollary `cor:examples` (last claim) and Corollary `cor:u-gauss` (class `σ ≤ σ̄`)]
Gaussian rewards, the bound on boxes: for every `K ≥ 2`, `a < b`, `σ̄ > 0`, for the Gaussian
rewards `𝒩(μ, σ²)` with `μ ∈ [a, b]` and `σ ≤ σ̄`, `R⋆_K(T) ≥ σ̄ √T V_K([-M, M]^K)` for every `M`
and every `T ≥ (2 σ̄ M / (b - a))²`. For `M > 0`, the class contains the class `σ = σ̄` of
`gaussian_box_fixed_variance`; for `M ≤ 0` the left side is `0` (`valueOn_box_eq_zero`). -/
theorem examples_gaussian_box
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {a b σbar : ℝ} (hab : a < b) (hσ : 0 < σbar) (M : ℝ) (T : ℕ)
    (hT : (2 * σbar * M / (b - a)) ^ 2 ≤ T) :
    ENNReal.ofReal (σbar * Real.sqrt T) *
        Incognita.StochasticBandits.LimitGame.valueOn α (Set.univ.pi fun _ ↦ Set.Icc (-M) M) ≤
      Incognita.StochasticBandits.minimaxRegret
        (Incognita.StochasticBandits.productClass fun _ : α ↦
          {ν | ∃ μ ∈ Set.Icc a b, ∃ v : NNReal, (v : ℝ) ≤ σbar ^ 2 ∧
            ν = ProbabilityTheory.gaussianReal μ v}) T := by
  rcases lt_or_ge 0 M with hM | hM
  · refine (gaussian_box_fixed_variance hab hσ hM T hT).trans (minimaxRegret_mono ?_ T)
    rintro ν hν k
    obtain ⟨μ, hμ, hνk⟩ := hν k
    exact ⟨μ, hμ, (σbar ^ 2).toNNReal, by simp [sq_nonneg], hνk⟩
  · rw [valueOn_box_eq_zero hM, mul_zero]
    exact bot_le

end Incognita.P001
