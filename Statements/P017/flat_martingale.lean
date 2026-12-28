/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.PosteriorStates

/-! # P017, `lem:flat`(i), other claims: the likelihood is a martingale -/

@[expose] public section

/-- [INC-P017, Lemma `lem:flat`(i), the sentences "Consequently…" and "Moreover…"] Let `Q ∈ 𝒲^inv`
and `g ∈ ℝ^K`. Then `(Λ_g(u))_{u ∈ (0, 1]}` is a continuous `𝒥`-martingale under `Q` with mean `1`.
Moreover `E_Q[Λ_g(u)²] ≤ e^{|g|²}` for `u ∈ (0, 1]`, and `Λ_{g + c𝟙} = Λ_g` for `c ∈ ℝ`.

Differences of form with the paper:

* Arms: a type `α` with `[Fintype α] [Nontrivial α]` (`K = |α| ≥ 2`, the paper's convention) and
  `[DecidableEq α]`; `ℝ^K` is `α → ℝ`, `|g|² = ∑_k g_k²` and `g + c𝟙` is `g + fun _ ↦ c`.
* `𝒲^inv`, `𝒥` and `Λ_g(u)` are `LimitGame.IsInvariantPolicy α`, `LimitGame.invariantFiltration α`
  and `LimitGame.invariantLikelihood g u` (Definition `def:invariant`).
* The times are those of `(0, 1]` and the filtration is indexed by `[0, 1]`, so the martingale is
  written by its definition: for `u > 0`, `Λ_g(u)` is `𝒥_u`-measurable and integrable, with mean
  `1`, and `E_Q[Λ_g(v) | 𝒥_u] = Λ_g(u)` almost surely for `v ≥ u`. "Continuous" is said of every
  path.
* The second moment is a lower Lebesgue integral, in `[0, ∞]`.
* `Λ_{g + c𝟙} = Λ_g` is an equality of functions on the paper's `Ω`, on which `τ` is a clock. Lean's
  `Omega α` is larger, so the equality is said for `τ ∈ allocations α`; it uses `∑_k τ_k(u) = u`. -/
theorem Incognita.Statements.P017.flat_martingale
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsInvariantPolicy α Q) (g : α → ℝ) :
    (∀ u : unitInterval, 0 < u →
      @MeasureTheory.StronglyMeasurable _ _ _
          (Incognita.StochasticBandits.LimitGame.invariantFiltration α u)
          (Incognita.StochasticBandits.LimitGame.invariantLikelihood g u) ∧
        MeasureTheory.Integrable
          (Incognita.StochasticBandits.LimitGame.invariantLikelihood g u) Q ∧
        ∫ ω, Incognita.StochasticBandits.LimitGame.invariantLikelihood g u ω ∂Q = 1 ∧
        ∀ v : unitInterval, u ≤ v →
          MeasureTheory.condExp (Incognita.StochasticBandits.LimitGame.invariantFiltration α u) Q
              (Incognita.StochasticBandits.LimitGame.invariantLikelihood g v) =ᵐ[Q]
            Incognita.StochasticBandits.LimitGame.invariantLikelihood g u) ∧
    (∀ ω : Incognita.StochasticBandits.LimitGame.Omega α, ContinuousOn
      (fun u ↦ Incognita.StochasticBandits.LimitGame.invariantLikelihood g u ω) (Set.Ioi 0)) ∧
    (∀ u : unitInterval, 0 < u →
      ∫⁻ ω, ENNReal.ofReal
          (Incognita.StochasticBandits.LimitGame.invariantLikelihood g u ω) ^ 2 ∂Q ≤
        ENNReal.ofReal (Real.exp (∑ k, g k ^ 2))) ∧
    ∀ (c : ℝ) (u : unitInterval), 0 < u →
      ∀ ω : Incognita.StochasticBandits.LimitGame.Omega α,
        ω.2 ∈ Incognita.StochasticBandits.LimitGame.allocations α →
        Incognita.StochasticBandits.LimitGame.invariantLikelihood (g + fun _ ↦ c) u ω =
          Incognita.StochasticBandits.LimitGame.invariantLikelihood g u ω := by
  sorry
