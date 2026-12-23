/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift
public import Incognita.TransferBandits.UnitTvDual

/-! # P013, thm:tv-dual (b): strong duality for the programme of total variation

[INC-P013, Theorem (thm:tv-dual), item (b)]. Let `d = TV`, `ν_a, ν'_a` laws on `[0, 1]`,
`μ ∈ [0, 1)`, `L_a ∈ (0, 1)` and `x, c > 0`. The polytope `𝒟_{x,c}(μ)` is compact; the dual
objective `G(λ, η, v) = ∫_{[0,1]} Φ_{x,c}(p(y), p'(y); u - λ (y - μ), v, η) dσ(y)`,
`u = x + c - v - η L_a`, with `σ = ν_a + ν'_a` and the densities `p = dν_a/dσ`, `p' = dν'_a/dσ`, is
concave on `𝒟_{x,c}(μ)`, does not depend on the choice of the dominating measure `σ`, and its
maximum over `𝒟_{x,c}(μ)` is `inf {x KL(ν_a, Q) + c KL(ν'_a, Q') : m(Q) ≥ μ, TV(Q, Q') ≤ L_a}`. In
particular, for `μ = μ⋆`, this maximum is `J_a(x, c)`.

Form: the arm enters only through `P = ν_a`, `P' = ν'_a` and `l = L_a`. The infimum is
`unitProgramme unitTvClass l P P' μ x c`, which is `J_a(x, c)` by definition when `μ = μ⋆`: the last
sentence is the case `μ = μ⋆`. `G` takes values in `[-∞, ∞)`, so concavity is the inequality
`a G(z) + b G(z') ≤ G(a z + b z')` in `EReal`, for `a, b ≥ 0` with `a + b = 1`. "Does not depend on
the dominating measure": `G` has the same values on the polytope for every `σ`-finite measure `σ`
with `ν_a, ν'_a ≪ σ` (Radon–Nikodym densities are considered for `σ`-finite measures). "Maximum" is
`IsGreatest`: the value is attained.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.Statements.P013

/-- [INC-P013, Theorem `thm:tv-dual`(b)] The programme for total variation is the maximum of a
concave function of three real variables over a compact polytope. -/
theorem tv_dual {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws)
    (hP' : P' ∈ unitIntervalLaws) {μ : ℝ} (hμ : μ ∈ Set.Ico (0 : ℝ) 1) {l : ℝ}
    (hl : l ∈ Set.Ioo (0 : ℝ) 1) {x c : ℝ} (hx : 0 < x) (hc : 0 < c)
    {G : ℝ × ℝ × ℝ → EReal}
    (hG : G = tvDualObjective l μ x c P P' ((P : Measure ℝ) + (P' : Measure ℝ))) :
    IsCompact (tvDualPolytope l μ x c) ∧
    (∀ z ∈ tvDualPolytope l μ x c, ∀ z' ∈ tvDualPolytope l μ x c, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a + b = 1 → (a : EReal) * G z + (b : EReal) * G z' ≤ G (a • z + b • z')) ∧
    (∀ σ : Measure ℝ, SigmaFinite σ → (P : Measure ℝ) ≪ σ → (P' : Measure ℝ) ≪ σ →
      ∀ z ∈ tvDualPolytope l μ x c, tvDualObjective l μ x c P P' σ z = G z) ∧
    IsGreatest (G '' tvDualPolytope l μ x c)
      ((unitProgramme unitTvClass l P P' μ x c : ℝ≥0∞) : EReal) := by
  sorry

end Incognita.Statements.P013
