/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Benchmark
public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances

/-! # P014, after `thm:allgrids`: the common value of the two benchmarks is optimal

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`), for the entry SC3 of its
`statement-corrections.md`; its docstring gives the statement in words and every difference of form
with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:allgrids`, the paragraph "Interpretation" after it, the common value of
the two benchmarks] Let `g` be a grid with `limsup_ℓ x_ℓ < ∞`, `w > 0` a constant window and `ϑ` a
window with `ϑ_ℓ → ∞`. "When the two benchmarks agree at first order for some diverging window,
their common value is optimal among the learners with logarithmic regret":
* there is a learner, batched on `g` and consistent at its batch ends, whose regret is `O(log t_ℓ)`
  for every `ν ∈ 𝒫` with a sub-optimal arm, and with `R_ν(t_ℓ) / Γ_ℓ(w) → 1` and
  `R_ν(t_ℓ) / Γ_ℓ(ϑ) → 1` for every such `ν` with `Γ_ℓ(ϑ) / Γ_ℓ(w) → 1`;
* for every such `ν` with `Γ_ℓ(ϑ) / Γ_ℓ(w) → 1`, every learner batched on `g`, consistent at its
  batch ends and with `R_ν(t_ℓ) = O(log t_ℓ)` has `liminf_ℓ R_ν(t_ℓ) / Γ_ℓ(w) ≥ 1` and
  `liminf_ℓ R_ν(t_ℓ) / Γ_ℓ(ϑ) ≥ 1`.

The conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The ratios, the regret, the windows and `Γ_ℓ(ϑ)` are
written as in `Incognita.Statements.P014.allgrids_lower` and
`Incognita.Statements.P014.allgrids_upper`.
* The benchmarks depend on `ν`, and so does their agreement: it is a condition on each `ν`. The
  learner is chosen before `ν`; it may depend on `g`, `w` and `ϑ`.
* "Agree at first order" is `Γ_ℓ(ϑ) / Γ_ℓ(w) → 1`; `Γ_ℓ` is positive for `ℓ ≥ 1`
  (`Incognita.Statements.P014.benchmark_properties`). The paper does not say for which constant
  window: here it is any one, `w`.
* "Their common value" is each of the two benchmarks: `θ` below is `w` or `ϑ`. -/
theorem Incognita.Statements.P014.allgrids_common_value {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) {w : ℝ} (hw : 0 < w)
    {ϑ : ℕ → ℝ} (hϑ : g.IsWindow ϑ) (hϑtop : Tendsto ϑ atTop atTop) :
    (∃ alg : Algorithm Unit α ℝ, IsBatched alg g ∧
      IsConsistentAtBatchEnds alg g (unitBandits α) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → (∃ a : α, 0 < gap ν a) →
        (∃ C : ℝ, ∀ᶠ ℓ in atTop, ∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) ∧
        (Tendsto (fun ℓ ↦ benchmark g ν ϑ ℓ / benchmark g ν (fun _ ↦ w) ℓ) atTop (nhds 1) →
          ∀ θ : ℕ → ℝ, θ = (fun _ ↦ w) ∨ θ = ϑ →
            Tendsto (fun ℓ ↦ (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
              ∂(trajMeasure alg (Environment.bandit ν))) / benchmark g ν θ ℓ) atTop (nhds 1))) ∧
    ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → (∃ a : α, 0 < gap ν a) →
      Tendsto (fun ℓ ↦ benchmark g ν ϑ ℓ / benchmark g ν (fun _ ↦ w) ℓ) atTop (nhds 1) →
      ∀ alg : Algorithm Unit α ℝ, IsBatched alg g →
        IsConsistentAtBatchEnds alg g (unitBandits α) →
        (∃ C : ℝ, ∀ᶠ ℓ in atTop, ∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) ≤ C * Real.log (g.t ℓ)) →
        ∀ θ : ℕ → ℝ, θ = (fun _ ↦ w) ∨ θ = ϑ → ∀ c' < (1 : ℝ), ∀ᶠ ℓ in atTop,
          c' < (∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
            ∂(trajMeasure alg (Environment.bandit ν))) / benchmark g ν θ ℓ := by
  sorry
