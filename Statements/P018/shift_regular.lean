/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredExamples

/-! # P018, `prop:shift`, the assumption and (i): the common shift is regular -/

@[expose] public section

open Bandits Incognita.TransferBandits

namespace Incognita.Statements.P018

/-- [INC-P018, Proposition `prop:shift`, first claim and (i)] In the model of a common shift,
Assumption `ass:model` holds. Let `θ = (μ, b) ∈ Θ_1` satisfy `μ_k, μ_k + b ∈ (μlow, 1 - μlow)` for
every `k`, and `|b| < bmax`. If `b - Δ_k ≠ -bmax` for every `k ≠ k⋆`, then `θ` is regular.

Form: `μlow ∈ (0, 1/2)` and `bmax > 0` are the paper's `μ̲` and `b̄`; the set `𝒥 ⊂ [K]` is `J`, and
the sources are its elements. The parameter `θ` is a pair with `θ.val.1 = μ` and `θ.val.2 = b`. -/
theorem shift_regular {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {μlow bmax : ℝ}
    (hμlow : μlow ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hbmax : 0 < bmax) (J : Set α) [Fintype J] :
    (commonShiftModel J μlow bmax).HasContinuousDivergences ∧
      ∀ θ ∈ (commonShiftModel J μlow bmax).uniqueOptimal,
        (∀ k, θ.val.1 k ∈ Set.Ioo μlow (1 - μlow)) →
        (∀ k, θ.val.1 k + θ.val.2 ∈ Set.Ioo μlow (1 - μlow)) → |θ.val.2| < bmax →
        (∀ k ≠ bestArm ((commonShiftModel J μlow bmax).target θ),
          θ.val.2 - gap ((commonShiftModel J μlow bmax).target θ) k ≠ -bmax) →
        (commonShiftModel J μlow bmax).IsRegular θ := by
  sorry

end Incognita.Statements.P018
