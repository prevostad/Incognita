/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Data.EReal.Operations
public import Mathlib.Probability.HasLaw

/-! # P009, `lem:ma3-tail`(o): the fall of the optimal index, split at the plateau

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:ma3-tail`(o)] In the setting of Appendix `sec:pf-ma3` (`k_M > 0`,
`c_M ≥ 0`, `γ ≥ 0`, `Y₀ ≥ 0`, `ϑ ∈ [0, 1]`, `e^y < 2 √π`; `K` arms, horizon `T`), let `ℓ_T` be the
plateau and `Λ_T(n)` the level of `MA-3`, `b_k = √(2 Λ_T(k))`, `Λ̲(n) = min {ℓ_T, c_M +
log (1 + T / (k_M K n))}` the lower envelope and `n_p = T / (k_M K (e^{ℓ_T - c_M} - 1))`. Let `S'_k`
be the sum of `k` i.i.d. variables of law `𝒩(0, 1)` (the centred sum of the first `k` samples of an
optimal arm), `D = max_{1 ≤ k ≤ T} (-S'_k / k - b_k / √k)` the fall of its index,
`D_p = max_{1 ≤ k ≤ n_p} (-S'_k / k - √(2 Λ̲(k) / k))` and
`D_b = max_{n_p < k ≤ T} (-S'_k / k - √(2 Λ̲(k) / k))`. Then `D ≤ max {D_p, D_b}` almost surely.

Differences of form with the paper (conventions of `blueprint.md`, decision 21):
* `ℓ_T` is `ma3Plateau cM y T`, `Λ_T(n)` is `ma3Level kM cM γ Y₀ y ϑ K T n`; `K ≥ 2` and `T ≥ 3`
  are natural numbers (the number of arms and a horizon of the appendix, `T ≥ 3` as in
  `lem:blocks`, which the lemma uses).
* The variables are `ξ : ℕ → Ω → ℝ` on a probability space `(Ω, ℙ)`, independent of law `𝒩(0, 1)`,
  and `S'_k = ∑_{i < k} ξ i` (decision 21).
* `D` is the real supremum of the finite family over `k ∈ [1, T]` (non-empty); `D_p` and `D_b` are
  suprema in `EReal` of the real terms over the counts of their ranges, `⊥` (the maximum of an
  empty family) when the range is empty, and the inequality is in `EReal`. -/
theorem Incognita.Statements.P009.ma3_fall_split {kM cM γ Y₀ y ϑ : ℝ} (hkM : 0 < kM)
    (hcM : 0 ≤ cM) (hγ : 0 ≤ γ) (hY₀ : 0 ≤ Y₀) (hϑ : ϑ ∈ Set.Icc 0 1)
    (hy : Real.exp y < 2 * √Real.pi) {K T : ℕ} (hK : 2 ≤ K) (hT : 3 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) :
    let ℓT := Incognita.StochasticBandits.ma3Plateau cM y T
    let b : ℕ → ℝ := fun k ↦ √(2 * Incognita.StochasticBandits.ma3Level kM cM γ Y₀ y ϑ K T k)
    let Λlo : ℝ → ℝ := fun n ↦ min ℓT (cM + Real.log (1 + T / (kM * K * n)))
    let np : ℝ := T / (kM * K * (Real.exp (ℓT - cM) - 1))
    let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, ξ i ω
    let term : ℕ → Ω → ℝ := fun k ω ↦ -(S k ω / k) - √(2 * Λlo k / k)
    let D : Ω → ℝ := fun ω ↦ ⨆ k : Finset.Icc 1 T, (-(S k ω / k) - b k / √(k : ℝ))
    let Dp : Ω → EReal := fun ω ↦ ⨆ k ∈ {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ np}, (term k ω : EReal)
    let Db : Ω → EReal := fun ω ↦ ⨆ k ∈ {k : ℕ | np < k ∧ k ≤ T}, (term k ω : EReal)
    ∀ᵐ ω ∂ℙ, (D ω : EReal) ≤ max (Dp ω) (Db ω) := by
  sorry
