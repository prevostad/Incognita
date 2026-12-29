/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.StructuredExamples
public import Incognita.TransferBandits.StructuredGame
public import Mathlib.NumberTheory.Real.Irrational

/-! # P018, `prop:frontier`: no learner attains the value everywhere -/

@[expose] public section

open MeasureTheory Filter Topology Incognita.TransferBandits

open scoped ENNReal unitInterval

namespace Incognita.Statements.P018

/-- [INC-P018, Proposition `prop:frontier`] There is a model with `K = 2` and `𝒥 = ∅`, satisfying
`ass:model`, in which `Θ_1` contains an open subset `{θ_s : s ∈ [0, 1]}` homeomorphic to `[0, 1]`
such that:
(i) for every irrational `s`, `V_{θ_s} = 0`, and some consistent learner has
`E_{θ_s}[R_T] = o(log T)`;
(ii) for every consistent learner, there is a meagre set `𝓜 ⊆ [0, 1]` such that, for every
`s ∉ 𝓜`, `limsup_T E_{θ_s}[R_T] / log T ≥ V̄_{θ_s} > 0`;
(iii) one consistent learner has `E_{θ_s}[R_T] = o(log T)` for Lebesgue-almost every `s`. For this
learner, every set `𝓜` as in (ii) has full Lebesgue measure.

Form: `s ↦ θ_s` is the open embedding `e` of `[0, 1]` in `Θ`, with values in `Θ_1`; `Θ_1` is open
(`lem:cont`), so open in `Θ_1` and open in `Θ` are the same. The arms are `Bool`, and the sources
the empty type: the prior data are trivial, and the argument `0` of the values is the only one.
`E π T s` is `E_{θ_s}[R_T]` for the learner `π`. The upper limit is in `[0, ∞]`. "As in (ii)" is:
meagre, and with the inequalities of (ii) outside it; "full measure" is: of complement of measure
`0`. -/
theorem no_uniform_learner :
    ∃ (Θ : Type) (_ : MetricSpace Θ) (_ : CompactSpace Θ) (M : StructuredModel Θ Bool Empty)
      (e : I → Θ) (E : (ℕ → PriorDataAlgorithm (Source Empty) Bool) → ℕ → I → ℝ),
      M.HasContinuousDivergences ∧ IsOpenEmbedding e ∧ (∀ s, e s ∈ M.uniqueOptimal) ∧
      (∀ π T s, E π T s = ∫ x, onlineRegret (M.target (e s)) x.2 ∂(priorGame
        (M.sourcePrior (fun _ ↦ constSize 0) T (e s)) (M.target (e s)) (π T) T)) ∧
      (∀ s : I, Irrational s → M.value (e s) 0 = 0 ∧
        ∃ π, M.IsConsistentLearner (M.sourcePrior fun _ ↦ constSize 0) π ∧
          Tendsto (fun T : ℕ ↦ E π T s / Real.log T) atTop (𝓝 0)) ∧
      (∀ π, M.IsConsistentLearner (M.sourcePrior fun _ ↦ constSize 0) π →
        ∃ 𝓜 : Set I, IsMeagre 𝓜 ∧ ∀ s ∉ 𝓜, 0 < M.closedValue (e s) 0 ∧
          M.closedValue (e s) 0 ≤
            limsup (fun T : ℕ ↦ ENNReal.ofReal (E π T s / Real.log T)) atTop) ∧
      ∃ π, M.IsConsistentLearner (M.sourcePrior fun _ ↦ constSize 0) π ∧
        (∀ᵐ s : I, Tendsto (fun T : ℕ ↦ E π T s / Real.log T) atTop (𝓝 0)) ∧
        ∀ 𝓜 : Set I, (IsMeagre 𝓜 ∧ ∀ s ∉ 𝓜, 0 < M.closedValue (e s) 0 ∧
          M.closedValue (e s) 0 ≤
            limsup (fun T : ℕ ↦ ENNReal.ofReal (E π T s / Real.log T)) atTop) →
          volume 𝓜ᶜ = 0 := by
  sorry

end Incognita.Statements.P018
