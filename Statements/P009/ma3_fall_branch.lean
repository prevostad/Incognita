/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.SecondOrderIndices
public import Mathlib.Data.EReal.Operations
public import Mathlib.Probability.HasLaw

/-! # P009, `lem:ma3-tail`(ii): the fall of the optimal index on the branch

One frozen statement of the paper P009 (`papers/P009-regret-beyond-log`); its docstring gives the
statement in words and every difference of form with the paper. -/

@[expose] public section

/-- [INC-P009, Lemma `lem:ma3-tail`(ii)] In the setting of Appendix `sec:pf-ma3` and with the
notation of `ma3_fall_split` (`ℓ_T`, the lower envelope `Λ̲`, `n_p`, the walk `S'_k` and
`D_b = max_{n_p < k ≤ T} (-S'_k / k - √(2 Λ̲(k) / k))`), for every `x > 0` and `z > 0`,
`T x² P(D_b > x) ≤ 62 k_M K e^{-c_M}` and `E[(D_b)_+ ∧ z] ≤ 2 √(62 k_M K e^{-c_M} / T)`.

Differences of form with the paper (conventions of `blueprint.md`, decision 21), those of
`Incognita.Statements.P009.ma3_fall_split`:
* `ℓ_T` is `ma3Plateau cM y T`; `K ≥ 2` and `T ≥ 3` are natural numbers; the variables are
  `ξ : ℕ → Ω → ℝ`, independent of law `𝒩(0, 1)` under `ℙ`, and `S'_k = ∑_{i < k} ξ i`.
* `D_b` is the supremum in `EReal` of the real terms over the counts `n_p < k ≤ T` (`⊥` if there
  is none). `P(D_b > x)` is the measure `ℙ` of `{x < D_b}`, in `ℝ≥0∞`, multiplied by
  `ENNReal.ofReal (T x²)` and compared with `ENNReal.ofReal (62 k_M K e^{-c_M})`;
  `E[(D_b)_+ ∧ z]` is the integral of the real number `min (max D_b 0) z ∈ [0, z]`. -/
theorem Incognita.Statements.P009.ma3_fall_branch {kM cM γ Y₀ y ϑ : ℝ} (hkM : 0 < kM)
    (hcM : 0 ≤ cM) (hγ : 0 ≤ γ) (hY₀ : 0 ≤ Y₀) (hϑ : ϑ ∈ Set.Icc 0 1)
    (hy : Real.exp y < 2 * √Real.pi) {K T : ℕ} (hK : 2 ≤ K) (hT : 3 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    let ℓT := Incognita.StochasticBandits.ma3Plateau cM y T
    let Λlo : ℝ → ℝ := fun n ↦ min ℓT (cM + Real.log (1 + T / (kM * K * n)))
    let np : ℝ := T / (kM * K * (Real.exp (ℓT - cM) - 1))
    let S : ℕ → Ω → ℝ := fun k ω ↦ ∑ i ∈ Finset.range k, ξ i ω
    let term : ℕ → Ω → ℝ := fun k ω ↦ -(S k ω / k) - √(2 * Λlo k / k)
    let Db : Ω → EReal := fun ω ↦ ⨆ k ∈ {k : ℕ | np < k ∧ k ≤ T}, (term k ω : EReal)
    ENNReal.ofReal (T * x ^ 2) * ℙ {ω | (x : EReal) < Db ω} ≤
        ENNReal.ofReal (62 * kM * K * Real.exp (-cM)) ∧
      ∫ ω, (min (max (Db ω) 0) (z : EReal)).toReal ∂ℙ ≤
        2 * √(62 * kM * K * Real.exp (-cM) / T) := by
  sorry
