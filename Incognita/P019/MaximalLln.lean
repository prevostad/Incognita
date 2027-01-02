/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.StrongLawDeviation

/-! # P019, `lem:lln`: a maximal law of large numbers

`maximal_lln`: the frozen statement of [INC-P019, Lemma `lem:lln`]. It is a case of
`Incognita.tendsto_measure_exists_mul_add_lt_sum_range`, with the margin `ζ / (2c)` for each term
and the level `ζ L / 2`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

namespace Incognita.P019

/-- [INC-P019, Lemma `lem:lln`] Let `(W_n)_{n ≥ 1}` be i.i.d. integrable variables with mean
`v ≥ 0`, and `S_n = W_1 + ⋯ + W_n`. For all `c > 0` and `ζ > 0`,
`ℙ(max_{0 ≤ n ≤ c L} S_n > (c v + ζ) L) → 0` as `L → ∞`. -/
theorem maximal_lln {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → ℝ} (hint : Integrable (W 0) P) (hindep : iIndepFun W P)
    (hident : ∀ i, IdentDistrib (W i) (W 0) P P) {v : ℝ} (hv : P[W 0] = v) (hv0 : 0 ≤ v)
    {c ζ : ℝ} (hc : 0 < c) (hζ : 0 < ζ) :
    Tendsto (fun L : ℝ ↦ P {ω | ∃ n : ℕ, (n : ℝ) ≤ c * L ∧
      (c * v + ζ) * L < ∑ i ∈ Finset.range n, W i ω}) atTop (nhds 0) := by
  have h := (tendsto_measure_exists_mul_add_lt_sum_range hint
    (fun i j hij ↦ hindep.indepFun hij) hident (ε := ζ / (2 * c)) (by positivity)).comp
      (tendsto_id.const_mul_atTop (half_pos hζ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun L ↦ measure_mono ?_
  rintro ω ⟨n, hn, hlt⟩
  refine ⟨n, lt_of_le_of_lt ?_ hlt⟩
  rw [hv]
  calc n * (v + ζ / (2 * c)) + ζ / 2 * L ≤ c * L * (v + ζ / (2 * c)) + ζ / 2 * L := by gcongr
    _ = (c * v + ζ) * L := by
        field_simp
        ring

end Incognita.P019
