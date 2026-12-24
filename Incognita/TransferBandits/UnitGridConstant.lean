/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitRounding

/-! # The constants of the rounded instance on the grid `S_M`

The objects of [INC-P013, def:constant-M]: the programme `J^(M)_a(x, c)`, the constant `D^(M)_a(c)`
and the divergence `𝒦^(M)_a` of the rounded laws `ν_a ρ_M`, `ν'_a ρ_M`, with alternatives carried by
the grid `S_M`. They are the objects `programme`, `driftConstant` and `vecKs` of [INC-P002] on the
finite set `S_M`, at the vectors of the rounded laws and for the restrictions to `S_M` of the test
functions: no new notion, only names. `unitGridProgramme_eq_iInf` and `unitGridKs_eq_iInf`
(`Incognita.TransferBandits.UnitRelations`) are the formulas of the paper, infima over laws on
`[0, 1]` carried by `S_M`, with `d_𝓕` and Mathlib's `klDiv`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace Incognita.TransferBandits

/-- The programme on the grid `J^(M)_a(x, c) = inf {x KL(ν_a ρ_M, q) + c KL(ν'_a ρ_M, q') :
(q, q') ∈ 𝒫_M², m(q) ≥ μ⋆, d(q, q') ≤ L_a}` [INC-P013, def:constant-M], with `P = ν_a`, `P' = ν'_a`,
`l = L_a` and `μ = μ⋆` (for `M ≥ 1`): the programme of [INC-P002] on `S_M` for the rounded laws. -/
noncomputable def unitGridProgramme (M : ℕ) (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : Measure ℝ)
    (μ x c : ℝ) : ℝ≥0∞ :=
  programme ((fun f (y : unitGrid M) ↦ f y) '' 𝓕) l (lawVec (unitGrid M) (roundLaw M P))
    (lawVec (unitGrid M) (roundLaw M P')) μ x c

/-- The constant on the grid `D^(M)_a(c) = inf {x > 0 : J^(M)_a(x, c) ≥ 1}`
[INC-P013, def:constant-M], with the arguments of `unitGridProgramme`: a real infimum, of a set
which is nonempty for a suboptimal arm. -/
noncomputable def unitGridDriftConstant (M : ℕ) (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P P' : Measure ℝ)
    (μ c : ℝ) : ℝ :=
  driftConstant ((fun f (y : unitGrid M) ↦ f y) '' 𝓕) l (lawVec (unitGrid M) (roundLaw M P))
    (lawVec (unitGrid M) (roundLaw M P')) μ c

/-- The divergence on the grid `𝒦^(M)_a = inf {KL(ν_a ρ_M, q) : q ∈ 𝒫_M, m(q) ≥ μ⋆}`
[INC-P013, def:constant-M], with `P = ν_a` and `μ = μ⋆`. -/
noncomputable def unitGridKs (M : ℕ) (P : Measure ℝ) (μ : ℝ) : ℝ≥0∞ :=
  vecKs (unitGrid M) (lawVec (unitGrid M) (roundLaw M P)) μ

end Incognita.TransferBandits
