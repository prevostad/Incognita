/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Benchmark
public import Incognita.BatchedBandits.Instances

/-! # P014, after `thm:allgrids`: when the two benchmarks agree

One frozen statement of the paper P014 (`papers/P014-grid-by-grid`), for the entry SC3 of its
`statement-corrections.md`; its docstring gives the statement in words and every difference of form
with the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

/-- [INC-P014, Theorem `thm:allgrids`, the paragraph "Interpretation" after it, when the two
benchmarks agree] Let `g` be a grid with `limsup_ℓ x_ℓ < ∞`, `C > 0` and `ω_ℓ → ∞` such that every
group of batches that follows an end `t_ℓ` is either at most `C log t_ℓ` long or at least
`ω_ℓ log t_ℓ` long. Then the two benchmarks agree for some diverging window: there is a window `ϑ`
with `ϑ_ℓ → ∞` such that, for every `ν ∈ 𝒫` with a sub-optimal arm, `Γ_ℓ(ϑ) = Γ_ℓ(C)` for every
large `ℓ`, and so `Γ_ℓ(ϑ) / Γ_ℓ(C) → 1`, `Γ_ℓ(C)` being the benchmark of the constant window `C`.

This is the condition of `Incognita.Statements.P014.allgrids_common_value` with `w = C`. The
conventions common to the frozen statements of P014 are in the docstring of
`Incognita.Statements.P014.skip_short_batches`. The ratios, the windows and `Γ_ℓ(ϑ)` are written as
in `Incognita.Statements.P014.allgrids_upper`.
* A group of batches that follows `t_ℓ` is the set of the batches `ℓ + 1, …, q`, for some `q > ℓ`;
  its length is `t_q - t_ℓ`.
* "Much longer" is written with one sequence `ω_ℓ → ∞` for all the groups: the groups that follow
  `t_ℓ` and are longer than `C log t_ℓ` have length at least `ω_ℓ log t_ℓ`, whatever `q`. No
  condition is put on the first terms of `ω`, so that only the large `ℓ` matter.
* `C > 0` is implicit in "for one constant `C`"; it makes the constant window `C` a window.
* The paper says that the benchmarks agree "at first order", which is the last claim. The equality
  for large `ℓ` is what the hypothesis gives. -/
theorem Incognita.Statements.P014.allgrids_benchmarks_agree {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (hratio : ∃ X : ℝ, ∀ᶠ ℓ in atTop, g.ratio ℓ ≤ X) {C : ℝ} (hC : 0 < C)
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop)
    (hgroup : ∀ ℓ, 1 ≤ ℓ → ∀ q, ℓ < q → (g.t q : ℝ) - g.t ℓ ≤ C * Real.log (g.t ℓ) ∨
      ω ℓ * Real.log (g.t ℓ) ≤ (g.t q : ℝ) - g.t ℓ) :
    ∃ ϑ : ℕ → ℝ, g.IsWindow ϑ ∧ Tendsto ϑ atTop atTop ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν], ν ∈ unitBandits α → (∃ a : α, 0 < gap ν a) →
        (∀ᶠ ℓ in atTop, benchmark g ν ϑ ℓ = benchmark g ν (fun _ ↦ C) ℓ) ∧
        Tendsto (fun ℓ ↦ benchmark g ν ϑ ℓ / benchmark g ν (fun _ ↦ C) ℓ) atTop (nhds 1) := by
  sorry
