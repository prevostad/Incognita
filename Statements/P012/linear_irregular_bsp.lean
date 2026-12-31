/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP
public import Mathlib.Analysis.Convex.Hull

/-! # P012, after `cor:linear`: a linear instance at which the bound of `BSP(ε)` fails

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`), for the entry
SC1 of its `statement-corrections.md`; its docstring gives the statement in words and every
difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:linear`, the example in the text after it, the learner] Take
`d = K = 2`, the canonical features, the open triangle
`D = int conv {(0.5, 0.5), (0.3, 0.48), (0.8, 0.1)}` and `θ = (Ber(0.5), Ber(0.4)) ∈ Θ_lin`, at
which `C(θ) = 0`. For every `ε ∈ (0, 1)`, `x ∈ (1, ∞)` and every grid with ratio limit `x`, under
`BSP(ε)` at `θ`:
* almost surely, the leader `ĉ_ℓ` is arm `1` and is certified for every large `ℓ`, and
  `η̂_{ℓ,2} → 1 / kl(0.4, 0.5)`, which is positive;
* the upper bound of Theorem `thm:struct-upper`(ii) and of Corollary `cor:linear`(ii) is false:
  `limsup_ℓ R_θ(t_ℓ) / log t_ℓ > (1 + ε) x² C(θ) = 0`.

Differences of form with the paper:
* The paper does not name the mode of convergence of the random `η̂_{ℓ,2}`; it is the almost sure
  one here (the deterministic form is `Incognita.Statements.P012.linear_irregular_allocation`). The
  paper defines `η̂_ℓ` only when `ĉ_ℓ` is certified, so its limit supposes that the leader is
  certified for every large `ℓ`: the statement says it, since `BSP.batchAllocation` has a value in
  all cases.
* "Regularity is needed for the upper bound of `BSP(ε)`" is the failure of this bound at `θ`, which
  is not regular in `Θ_lin` (`linear_irregular_allocation`); the inequality is in `ℝ≥0∞`, written as
  in `Incognita.Statements.P012.bsp_limsup_regret`.
* The arms, `θ`, the features, the triangle and the class are written as in
  `linear_irregular_allocation`, where it is proved that the class satisfies the conditions of
  Definition `def:linear`, that `θ` belongs to it and that the limit is positive. The learner, its
  leader, its verdict and its allocation at the history of the rounds `< t ℓ` are written as in
  `Incognita.Statements.P012.bsp_batch_bounds` and `Incognita.Statements.P012.bsp_good_batches`; `e`
  is any order of the arms. -/
theorem Incognita.Statements.P012.linear_irregular_bsp {q : unitInterval}
    (hq : (q : ℝ) = 2 / 5) {φ : Bool → EuclideanSpace ℝ (Fin 2)}
    (hφ : φ = fun b ↦ EuclideanSpace.single (if b then (0 : Fin 2) else 1) (1 : ℝ))
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hD : D = interior (convexHull ℝ {!₂[(1 / 2 : ℝ), 1 / 2], !₂[(3 / 10 : ℝ), 12 / 25],
      !₂[(4 / 5 : ℝ), 1 / 10]}))
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = Incognita.BatchedBandits.linearClass φ D)
    (e : Fin (Fintype.card Bool) ≃ Bool) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    (∀ᵐ τ ∂(Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
        (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance q))),
      (∀ᶠ ℓ : ℕ in Filter.atTop,
        Incognita.BatchedBandits.BSP.leader e g ℓ
            (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback
              (g.t ℓ) τ) = true ∧
          Incognita.BatchedBandits.BSP.IsCertified Θ e ε g ℓ
            (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback
              (g.t ℓ) τ)) ∧
      Filter.Tendsto (fun ℓ : ℕ ↦ Incognita.BatchedBandits.BSP.batchAllocation Θ e ε g ℓ
          (Learning.history Learning.IT.obs Learning.IT.action Learning.IT.feedback (g.t ℓ) τ)
          false)
        Filter.atTop (nhds (1 / (LMLExplore.klBer (2 / 5) (1 / 2)).toReal))) ∧
    ENNReal.ofReal ((1 + ε) * x ^ 2) * Incognita.BatchedBandits.structuredConstant Θ
        (Incognita.BatchedBandits.twoArmInstance q) <
      Filter.limsup (fun ℓ : ℕ ↦ ENNReal.ofReal
        ((∑ b, Bandits.gap (Incognita.BatchedBandits.twoArmInstance q) b *
          ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
            ∂(Learning.trajMeasure (Incognita.BatchedBandits.bsp Θ e ε g)
              (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance q)))) /
          Real.log (g.t ℓ))) Filter.atTop := by
  sorry
