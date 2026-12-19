/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # P009, `lem:crossing`(iii): an explicit bound on `Ψ₂(-b)`

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:crossing`(iii)] For `b > 0`, `Ψ₂(-b) ≤ φ(b) (2/b³ + 3/b⁵)`, where
`Ψ₂(x) = E[(Z + x)₊²]` with `Z ∼ 𝒩(0, 1)` and `φ` is the density of `𝒩(0, 1)`.

Differences of form with the paper (`blueprint.md`, decision 21): `Ψ₂(-b)` is
`∫ z, max (z - b) 0 ^ 2 ∂gaussianReal 0 1` and `φ` is `gaussianPDFReal 0 1`; the other hypotheses
of `lem:crossing` (`γ`, `m`, `Δ`) do not enter item (iii). -/
theorem Incognita.Statements.P009.psi2_neg_le {b : ℝ} (hb : 0 < b) :
    ∫ z, max (z - b) 0 ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 ≤
      ProbabilityTheory.gaussianPDFReal 0 1 b * (2 / b ^ 3 + 3 / b ^ 5) := by
  sorry
