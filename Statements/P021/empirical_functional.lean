/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P021, lem:sanov: exponential functionals of empirical laws

[INC-P021, Lemma (lem:sanov)]. Let `c ∈ (0, ∞)^M` and let `Q` be a family of `M` laws on `[0, 1]`.
For `T` large, let `Q̂_{T,i}` be the empirical law of `⌊c_i log T⌋` i.i.d. variables of law `Q_i`,
independent for different `i`. Let `F ≥ 0` be lower semicontinuous on the families of `M` laws on
`[0, 1]`. Then
`limsup_T (1/log T) log E[e^{-F(Q̂_T) log T}] ≤ -inf_P {F(P) + ∑_i c_i KL(P_i, Q_i)}`.

Form: the topology is that of weak convergence, on Mathlib's `ProbabilityMeasure ℝ`, and the laws
on `[0, 1]` are LMLExplore's `unitIntervalLaws`. The samples of `i` are the first terms of one
i.i.d. sequence `X i`; this loses nothing, since the claim reads only the law of `Q̂_T` at each
`T`. The infimum is in `[0, ∞]`. The upper limit could be `-∞`, which a real `limsup` does not see,
so the conclusion is written without logarithm: for every real `A` whose positive part is below the
infimum, `E[e^{-F(Q̂_T) log T}] ≤ T^{-A}` for all large `T`. If the infimum is `0`, the bound of the
paper is clear, as `F ≥ 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open Incognita.BatchedBandits (unitLaws)
open LMLExplore.Identification (unitIntervalLaws)

open scoped ENNReal

namespace Incognita.Statements.P021

/-- [INC-P021, Lemma `lem:sanov`] **Exponential functionals of empirical laws**: with `⌊c_i log T⌋`
samples of law `Q_i`, the expectation of `T^{-F(Q̂_T)}` is at most `T^{-I + o(1)}`, where `I` is the
infimum of `F(P) + ∑_i c_i KL(P_i, Q_i)`. -/
theorem empirical_functional {M : ℕ} (hM : 1 ≤ M) {c : Fin M → ℝ} (hc : ∀ i, 0 < c i)
    {Q : Fin M → Measure ℝ} (hQ : ∀ i, Q i ∈ unitLaws) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Fin M → ℕ → Ω → ℝ}
    (hX : ∀ i l, HasLaw (X i l) (Q i) μ) (hind : iIndepFun (fun p : Fin M × ℕ ↦ X p.1 p.2) μ)
    {Qhat : ℕ → Ω → Fin M → ProbabilityMeasure ℝ}
    (hQhat : ∀ᶠ T : ℕ in atTop, ∀ ω i, (Qhat T ω i : Measure ℝ) =
      (⌊c i * Real.log T⌋₊ : ℝ≥0∞)⁻¹ •
        ∑ l ∈ Finset.range ⌊c i * Real.log T⌋₊, Measure.dirac (X i l ω))
    {F : (Fin M → ProbabilityMeasure ℝ) → ℝ}
    (hF0 : ∀ P ∈ Set.univ.pi fun _ ↦ unitIntervalLaws, 0 ≤ F P)
    (hF : LowerSemicontinuousOn F (Set.univ.pi fun _ ↦ unitIntervalLaws)) {A : ℝ}
    (hA : ENNReal.ofReal A < ⨅ P ∈ Set.univ.pi fun _ : Fin M ↦ unitIntervalLaws,
      ENNReal.ofReal (F P) + ∑ i, ENNReal.ofReal (c i) * klDiv (P i : Measure ℝ) (Q i)) :
    ∀ᶠ T : ℕ in atTop, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(F (Qhat T ω) * Real.log T))) ∂μ ≤
      ENNReal.ofReal ((T : ℝ) ^ (-A)) := by
  sorry

end Incognita.Statements.P021
