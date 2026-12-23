/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BSP

/-! # P012, `lem:bsp-decomp`: decomposition of the counts of `BSP`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`); its docstring
gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Lemma `lem:bsp-decomp`] Under the assumptions of Lemma `lem:bsp-good`, let
`ℓ_3 ≥ ℓ_2` and `X ≥ 1` with `x_j ≤ X` for every `j ≥ ℓ_3`. Pathwise, for every `L ≥ ℓ_3` and
`b ≠ a = a⋆(θ)`, `N_b(t_L) ≤ t_{ℓ_3} + M_b(L) + ∑_{j=ℓ_3}^{L-1} (K + U_{j+1}) 1(ĉ_j = a, 𝒢_jᶜ) +
∑_{j=ℓ_3}^{L-1} B_{j+1} 1(ĉ_j ≠ a)`, where
`M_b(L) = K + max(⌈(log t_L)^{3/4}⌉, ⌈(1 + 3ε/4) X² (η⋆_b + δ_1) log t_L⌉)`.

Differences of form with the paper: those common to the frozen statements of P012 about `BSP`,
listed in the docstring of `Incognita.Statements.P012.bsp_batch_bounds` (runs, histories), and
those of `Incognita.Statements.P012.bsp_good_batches` (`η⋆`, `δ_1`, `𝒢_j`). The rank `ℓ_2` of Lemma
`lem:bsp-good` is a number `ℓ_2 ≥ 3` from which a series converges; the convergence does not depend
on the rank, so `ℓ_3 ≥ ℓ_2` is `ℓ_3 ≥ 3`. The indicators are `Set.indicator` of sets of ranks `j`,
the sums over `ℓ_3 ≤ j ≤ L - 1` are over `Finset.Ico ℓ_3 L`, and `B_{j+1} = t_{j+1} - t_j` is a
difference of reals. -/
theorem Incognita.Statements.P012.bsp_count_decomposition {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Θ ⊆ Incognita.BatchedBandits.bernoulliClass α)
    (e : Fin (Fintype.card α) ≃ α)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    {x : ℝ} (hx : 1 < x) (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x))
    {θ : ProbabilityTheory.Kernel α ℝ} (hθ : θ ∈ Θ)
    (hr : Incognita.BatchedBandits.IsRegularIn Θ θ) {η : α → ℝ}
    (hη : η = Incognita.BatchedBandits.BSP.allocation Θ
      (Incognita.BatchedBandits.BSP.exponent (Fintype.card α) ε)
      (Incognita.BatchedBandits.meanVec θ) (Bandits.bestArm θ) 0) {δ₁ : ℝ}
    (hδ : (Incognita.BatchedBandits.confusing Θ θ).Nonempty →
      0 < δ₁ ∧ ∀ b, b ≠ Bandits.bestArm θ → 0 < η b → δ₁ ≤ ε / 20 * η b)
    (hδ' : Incognita.BatchedBandits.confusing Θ θ = ∅ → δ₁ = 0)
    {Ω : Type*} (O : ℕ → Ω → Unit) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hrun : ∀ n, A n ω = Incognita.BatchedBandits.BSP.next Θ e ε g n (Learning.history O A Y n ω))
    {ℓ₃ : ℕ} (hℓ₃ : 3 ≤ ℓ₃) {X : ℝ} (hX : 1 ≤ X) (hX' : ∀ j, ℓ₃ ≤ j → g.ratio j ≤ X)
    {L : ℕ} (hL : ℓ₃ ≤ L) {b : α} (hb : b ≠ Bandits.bestArm θ) :
    (Learning.pullCount A b (g.t L) ω : ℝ) ≤
      g.t ℓ₃ + (Fintype.card α + max ⌈Real.log (g.t L) ^ (3 / 4 : ℝ)⌉₊
          ⌈(1 + 3 * ε / 4) * X ^ 2 * (η b + δ₁) * Real.log (g.t L)⌉₊ : ℕ) +
        ∑ j ∈ Finset.Ico ℓ₃ L, Set.indicator
          {j | Incognita.BatchedBandits.BSP.leader e g j (Learning.history O A Y (g.t j) ω) =
              Bandits.bestArm θ ∧
            ¬ Incognita.BatchedBandits.BSP.IsGood Θ e ε g θ δ₁ j (Learning.history O A Y (g.t j) ω)}
          (fun j ↦ (Fintype.card α + g.netSize 2 (j + 1) : ℝ)) j +
        ∑ j ∈ Finset.Ico ℓ₃ L, Set.indicator
          {j | Incognita.BatchedBandits.BSP.leader e g j (Learning.history O A Y (g.t j) ω) ≠
            Bandits.bestArm θ}
          (fun j ↦ (g.t (j + 1) : ℝ) - g.t j) j := by
  sorry
