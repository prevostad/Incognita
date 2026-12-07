/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.Consistency

/-! # P003, lem:source-law: law of the source data of a size rule

[INC-P003, Lemma (lem:source-law)]. Let `N'` be a size rule. For every `n ∈ ℕ^K` there is a
measurable `g_n : 𝒮_n → [0, 1]`, independent of `ν'`, such that for every `ν' ∈ 𝒫^K` and every
measurable `G ⊆ 𝒮_n`, `P^D_{ν',N'}({n} × G) = ∫_G g_n d(⊗_{(k,j) ∈ B(n)} ν'_k)`.

Differences of form with the paper (conventions of `Incognita.TransferBandits.Setting`):

* arms are a finite type `α` with `2 ≤ Fintype.card α` (the paper's `K ≥ 2`);
* stacks are real-valued and `0`-indexed, so the box slice `𝒮_n = [0, 1]^{B(n)}` is modelled as
  `(a : α) → Fin (n a) → ℝ` with product measure
  `Measure.pi fun a ↦ Measure.pi fun _ : Fin (n a) ↦ ν' a`;
* the event `{n} × G` in `Source α = (α → ℕ) × (α → ℕ → ℝ)` is
  `{s | s.1 = n ∧ (fun a (j : Fin (n a)) ↦ s.2 a j) ∈ G}` (on the range of `sourceData N`, the
  entries outside the box are `0`, so this has the same `sourceLaw ν' N`-measure as the image of
  `{n} × G`);
* `g_n` has codomain `ℝ≥0∞` with `g_n x ≤ 1` (representing `[0, 1]`), and the integral is the
  Lebesgue integral in `ℝ≥0∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.Statements.P003

/-- [INC-P003, lem:source-law] For a size rule `N'` and `n ∈ ℕ^K`, there is a measurable
`g_n : 𝒮_n → [0, 1]`, independent of `ν'`, such that for every `ν' ∈ 𝒫^K` and measurable
`G ⊆ 𝒮_n`, `P^D_{ν',N'}({n} × G) = ∫_G g_n d(⊗_{(k,j) ∈ B(n)} ν'_k)`. -/
theorem source_law {α : Type*} [Fintype α] [MeasurableSpace α]
    (hK : 2 ≤ Fintype.card α) {N : SourceSpace α → α → ℕ} (hN : IsSizeRule N) (n : α → ℕ) :
    ∃ g : ((a : α) → Fin (n a) → ℝ) → ℝ≥0∞,
      Measurable g ∧ (∀ x, g x ≤ 1) ∧
      ∀ (ν' : Kernel α ℝ), ν' ∈ unitBandits α →
        ∀ (G : Set ((a : α) → Fin (n a) → ℝ)), MeasurableSet G →
          sourceLaw ν' N {s : Source α | s.1 = n ∧ (fun a (j : Fin (n a)) ↦ s.2 a j) ∈ G} =
            ∫⁻ x in G, g x ∂(Measure.pi fun a ↦ Measure.pi fun _ : Fin (n a) ↦ ν' a) := by
  sorry

end Incognita.Statements.P003
