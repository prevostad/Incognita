/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.BernoulliClasses

/-! # P012, abstract: two Bernoulli instances with full support, above `x` times `C(θ)`

One frozen statement of the paper P012 (`papers/P012-finite-classes-linear-factor`), for the entry
SC8 of its `statement-corrections.md`; its docstring gives the statement in words and every
difference of form with the paper. -/

@[expose] public section

/-- [INC-P012, Corollary `cor:twofull`, the claim of the abstract on every class of two Bernoulli
instances with two arms and full support] Let `Θ = {θ, λ}` be a class of two Bernoulli instances
with two arms, whose means are in `(0, 1)`. If `C(θ) > 0`, then for every `x ∈ (1, ∞)` and every
grid with ratio limit `x`, the optimal batch-end constant `κ(θ)` of `Θ` is strictly above
`x C(θ)`.

Corollary `cor:twofull` is about the class `Θ_{q,r}`, whose first arm has the law `Ber(1/2)` under
both instances (`Incognita.Statements.P012.twoFull_batchEndConstant`). The sentence of the abstract
is about every such class: "On a class of two Bernoulli instances with two arms and full support,
the constant is strictly above `x` times the sequential one for every `x > 1`, at an instance where
the latter is positive".

Differences of form with the paper: the arms are `Bool`, as in the other two-arm statements of P012,
but neither of them is assumed to be the optimal one. An instance with full support is an element of
`bernoulliClass Bool` (Definition `def:bernoulli`): its means are in `(0, 1)` and its optimal arm is
unique, which is Assumption `ass:class`. The instance of the claim is the first one, `θ`; since
`{θ, λ} = {λ, θ}`, the statement also holds at the second one. `θ = λ` is allowed, but then
`C(θ) = 0`. The sequential constant is `C(θ)`, `structuredConstant Θ θ`; the constant is `κ(θ)`
(Definition `def:kappa`), `batchEndConstant Θ g θ`, which depends on the grid; the inequality is in
`ℝ≥0∞`. `[IsMarkovKernel θ]` is implied by `hθ` and only makes `batchEndConstant Θ g θ` well
formed. -/
theorem Incognita.Statements.P012.twoBernoulli_batchEndConstant
    {θ l : ProbabilityTheory.Kernel Bool ℝ} [ProbabilityTheory.IsMarkovKernel θ]
    (hθ : θ ∈ Incognita.BatchedBandits.bernoulliClass Bool)
    (hl : l ∈ Incognita.BatchedBandits.bernoulliClass Bool)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)} (hΘ : Θ = {θ, l})
    (hC : 0 < Incognita.BatchedBandits.structuredConstant Θ θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) {x : ℝ} (hx : 1 < x)
    (hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) :
    ENNReal.ofReal x * Incognita.BatchedBandits.structuredConstant Θ θ <
      Incognita.BatchedBandits.batchEndConstant Θ g θ := by
  sorry
