/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.EvidenceSchedule

/-! # P018, `lem:quant`: uniform approximation on the cells -/

@[expose] public section

open Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P018

/-- [INC-P018, Lemma `lem:quant`] For every `η > 0` there is `h_0` such that, for every `h ≥ h_0`,
there is `ρ > 0` with the properties (a) and (b) of the lemma, for all the parameters, all the
probability vectors on the `2^h` cells, all the arms and all the sources:
(a) a law on the cells at `ℓ₁` distance at most `ρ` from that of `ν_{θ',k}` has a divergence from
that of `ν_{ϑ,k}` of at least `κ_k(θ', ϑ) - η`;
(b) if the laws of `ν_{θ',k}` and `ν_{θ'',k}` on the cells are at `ℓ₁` distance at most `2ρ`, the
means and the divergences `κ_k(·, ϑ)` at `θ'` and `θ''` differ by at most `η`; and the same for
the sources, without the means.

Form: (a) and (b) are the four fields of `StructuredModel.IsCellPrecision η h ρ`. There,
`|x - y| ≤ η` for divergences is written `x ≤ y + η` in `[0, ∞]` for all the pairs `(θ', θ'')`, a
condition symmetric in the pair. -/
theorem cell_precision {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences) {η : ℝ} (hη : 0 < η) :
    ∃ h₀ : ℕ, ∀ h ≥ h₀, ∃ ρ : ℝ, 0 < ρ ∧ M.IsCellPrecision η h ρ := by
  sorry

end Incognita.Statements.P018
