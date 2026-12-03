/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid

/-! # P000, `lem:sumC`: summability

One frozen statement of the paper P000 (`papers/P000-hy-unknown-imposed-grid`); its
docstring gives the statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P000, Lemma `lem:sumC`] Let `ε > 0`, `η₀ > 0`, `C₀ ≥ 0`, `u_j = (1 + η₀) log t_j / (2ε²)`
and `π_j = (2K / (1 - e^(-2ε²)) + 2 C₀ (1 + u_j⁴)) t_j^(-(1+η₀))`. Then for every `L`,
`∑_{j=2}^L B_j π_j ≤ C_π(ε) = (2K (1 + 1/(2ε²)) + 2 C₀)(1 + 2/η₀)
  + 2 C₀ ((1 + η₀)/(2ε²))⁴ (8/(e η₀))⁴ (1 + 2/η₀)`, where `B_j = t_j - t_(j-1)`.

Differences of form with the paper:
* The grid is `g : Incognita.BatchedBandits.Grid K` [INC-P006] (batch ends `0 = t 0 < t 1 < ⋯`,
  `t 1 ≥ max(2, K)`); `K` is its number of arms, `log t_j` is `g.logEnd j`, `B_j` is
  `(g.t j : ℝ) - g.t (j - 1)`, the sum `∑_{j=2}^L` is over `Finset.Icc 2 L`.
* The paper takes `ε ∈ (0, ε₀]`, the gain `η₀ > 0` and the constant
  `C₀ = (4 + 2κ(m⋆ + ε₀)) e^(2(1+2η₀)) > 0` of [INC-P000, Definition `def:constC`] (written `C0`
  and `η` here), and `u_j` is its count threshold `u_j(ε)`. The lemma and its proof use nothing of
  these constants but `ε > 0`, `η₀ > 0` and `C₀ ≥ 0`, so the statement is made for every such
  values: it contains the paper's lemma, with no instance, arm or accuracy bound `ε₀` in it.
  Likewise the standing assumption `x_ℓ → 1` of the appendix "Upper bound when `x = 1`" is not
  used: the statement is made on every grid.
* Real powers are `Real.rpow`; `e` is `Real.exp 1`. -/
theorem Incognita.Statements.P000.sum_batch_pi_le {K : ℕ} (g : Incognita.BatchedBandits.Grid K)
    {ε η C0 : ℝ} (hε : 0 < ε) (hη : 0 < η) (hC0 : 0 ≤ C0) (L : ℕ) :
    ∑ j ∈ Finset.Icc 2 L, ((g.t j : ℝ) - g.t (j - 1)) *
        ((2 * K / (1 - Real.exp (-(2 * ε ^ 2))) +
          2 * C0 * (1 + ((1 + η) * g.logEnd j / (2 * ε ^ 2)) ^ 4)) * (g.t j : ℝ) ^ (-(1 + η))) ≤
      (2 * K * (1 + 1 / (2 * ε ^ 2)) + 2 * C0) * (1 + 2 / η) +
        2 * C0 * ((1 + η) / (2 * ε ^ 2)) ^ 4 * (8 / (Real.exp 1 * η)) ^ 4 * (1 + 2 / η) := by
  sorry
