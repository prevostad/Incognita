/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box
public import Incognita.BatchedBandits.Relations

/-! # The number of future ends needed for the exact constant

For a class `F` of reward laws, [INC-P019, Corollary `cor:ends`] asks for the smallest `k` such that
a learner that knows `k` future ends of the grid attains the constant `x² / 𝒦_a` on all the grids
with a limit `x` and long batches: this is the number `k⋆(F)`.

## Main definitions

* `exactFutureEnds α F`: the set of these `k`, for the arms `α`. So `k⋆(F) = k` is
  `IsLeast (exactFutureEnds α F) k`.

## Main statements (checks)

* `exactFutureEnds_mono`: with more information, the constant is still attained.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter Incognita.StochasticBandits

open scoped ENNReal Topology

namespace Incognita.BatchedBandits

variable (α : Type*) [Fintype α] [DecidableEq α] [MeasurableSpace α]

/-- The numbers `k` of **future ends that suffice for the exact constant** of the class `F`
[INC-P019, Corollary `cor:ends`]: some learner `π` of `𝓜_k` for the arms `α` satisfies
`E_ν[N_a(t_ℓ)] / log t_ℓ → x² / 𝒦_a` for every `x ∈ [1, ∞)`, every grid with limit `x` and long
batches, every instance `ν` of elements of `F` and every sub-optimal arm `a`. The learner does not
depend on `x`. The limit is in `ℝ≥0∞`, with `𝒦_a = dInf F (ν a) m⋆`. The paper's `k⋆(F)` is the
least element of this set. -/
def exactFutureEnds (F : Set (Measure ℝ)) : Set ℕ :=
  {k | ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, InfoModel (k : ℕ∞) π ∧
    ∀ x : ℝ, 1 ≤ x → ∀ g : Grid (Fintype.card α), Tendsto g.ratio atTop (𝓝 x) →
      g.HasLongBatches → ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ productClass (fun _ ↦ F) →
        ∀ a : α, 0 < gap ν a →
          Tendsto (fun ℓ ↦ ENNReal.ofReal ((∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
            ∂(trajMeasure (π g) (Environment.bandit ν))) / Real.log (g.t ℓ))) atTop
              (𝓝 (ENNReal.ofReal (x ^ 2) *
                (LMLExplore.Bandits.dInf F (ν a) (⨆ b, (ν b)[id]))⁻¹))}

variable {α}

/-- **Known case**: `𝓜_k ⊆ 𝓜_{k'}` for `k ≤ k'`, so if `k` future ends suffice, `k'` suffice. -/
lemma exactFutureEnds_mono {F : Set (Measure ℝ)} {k k' : ℕ} (h : k ≤ k')
    (hk : k ∈ exactFutureEnds α F) : k' ∈ exactFutureEnds α F := by
  obtain ⟨π, hπ, hlim⟩ := hk
  exact ⟨π, hπ.mono (by exact_mod_cast h), hlim⟩

end Incognita.BatchedBandits
