/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.EReal.Basic

/-! # P002, lem:lsc (b): an infimum over a compact set is attained and lower semicontinuous

[INC-P002, Lemma (lem:lsc), item (b)]. Let `ϑ` range over a metric space `𝒳`, let `𝒵` be a
compact metric space, and let `h : 𝒳 × 𝒵 → (-∞, ∞]` be lower semicontinuous. Then for every `ϑ`
the infimum `g(ϑ) = inf_{z ∈ 𝒵} h(ϑ, z)` is attained, and `g` is lower semicontinuous.

Differences of form with the paper: `h` takes values in `EReal`, with `h ≠ ⊥` everywhere (the
paper's `(-∞, ∞]`); `g ϑ = ⨅ z, h (ϑ, z)`. The hypothesis `[Nonempty 𝒵]` is added: over the empty
compact space the infimum is `∞` and is not attained (errata `E1` of P002; every use of the lemma
in the paper is over a nonempty set: `Γ_a(μ)`, `{m ≥ ℓ}` with `ℓ ≤ x_max`, the index set when it is
nonempty).
-/

@[expose] public section

namespace Incognita.Statements.P002

/-- [INC-P002, Lemma `lem:lsc`(b)] For `h : 𝒳 × 𝒵 → (-∞, ∞]` lower semicontinuous with `𝒵`
compact (and nonempty), `g(ϑ) = inf_z h(ϑ, z)` is attained for every `ϑ`, and `g` is lower
semicontinuous. -/
theorem lsc_inf
    {X Z : Type*} [MetricSpace X] [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
    {h : X × Z → EReal} (hh : LowerSemicontinuous h) (hbot : ∀ p, h p ≠ ⊥) :
    (∀ θ : X, ∃ z : Z, h (θ, z) = ⨅ z' : Z, h (θ, z')) ∧
      LowerSemicontinuous fun θ : X ↦ ⨅ z : Z, h (θ, z) := by
  sorry

end Incognita.Statements.P002
