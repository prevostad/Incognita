/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitDrift
public import Mathlib.MeasureTheory.Function.Floor

/-! # The grid `S_M` and the randomised rounding `r_M` on `[0, 1]`

The objects of [INC-P013, def:rounding]: the grid `S_M = {0, 1/M, …, 1}`, the randomised rounding
`r_M(x, w)` of a point `x ∈ [0, 1]` with a uniform variable `w ∈ [0, 1]`, and the rounded law
`P ρ_M`, the law of `r_M(X, W)` for `X ∼ P` independent of `W` uniform on `[0, 1]`.

## Main definitions

* `unitGrid M` (`S_M`), `roundPoint M x w` (`r_M(x, w)`), `roundLaw M P` (`P ρ_M`).

## Checks

* `measurable_roundPoint`; `roundPoint_mem_unitGrid` (`r_M(x, w) ∈ S_M`);
  `isProbabilityMeasure_roundLaw` (witness); `roundPoint_zero` (known case: `0` is rounded to `0`),
  `roundPoint_one_half` (exclusion: the rounding is random, `r_1(1/2, 0) = 1 ≠ 0 = r_1(1/2, 1)`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Incognita.TransferBandits

/-- The grid `S_M = {0, 1/M, …, 1}` [INC-P013, def:rounding] (for `M ≥ 1`). -/
noncomputable def unitGrid (M : ℕ) : Finset ℝ :=
  (Finset.range (M + 1)).image fun i : ℕ ↦ (i : ℝ) / M

/-- The randomised rounding `r_M(x, w) = (j + 𝟙(w < M x - j)) / M`, with
`j = min(⌊M x⌋, M - 1)` [INC-P013, def:rounding] (for `M ≥ 1`, `x, w ∈ [0, 1]`; `⌊M x⌋` is the
natural floor, which is the paper's floor for `x ≥ 0`). Up to the value at `w = M x - j`, it is
LMLExplore's `stochasticRound` between the two neighbours `j / M` and `(j + 1) / M` of `x`
(`ofReal_roundPoint_eq_stochasticRound`). -/
noncomputable def roundPoint (M : ℕ) (x w : ℝ) : ℝ :=
  ((min ⌊(M : ℝ) * x⌋₊ (M - 1) : ℕ) +
    if w < (M : ℝ) * x - (min ⌊(M : ℝ) * x⌋₊ (M - 1) : ℕ) then 1 else 0) / M

/-- The rounded law `P ρ_M` [INC-P013, def:rounding]: the law of `r_M(X, W)` for `X ∼ P`
independent of `W` uniform on `[0, 1]` (the image of `P ⊗ Leb|_{[0,1]}` by `r_M`). -/
noncomputable def roundLaw (M : ℕ) (P : Measure ℝ) : Measure ℝ :=
  (P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))).map fun p ↦ roundPoint M p.1 p.2

/-! ### Checks -/

lemma measurable_roundPoint (M : ℕ) :
    Measurable fun p : ℝ × ℝ ↦ roundPoint M p.1 p.2 := by
  have hj : Measurable fun p : ℝ × ℝ ↦ (min ⌊(M : ℝ) * p.1⌋₊ (M - 1) : ℕ) :=
    (measurable_from_nat (f := fun n : ℕ ↦ min n (M - 1))).comp
      ((Nat.measurable_floor.comp (measurable_const.mul measurable_fst)))
  have hjr : Measurable fun p : ℝ × ℝ ↦ ((min ⌊(M : ℝ) * p.1⌋₊ (M - 1) : ℕ) : ℝ) :=
    measurable_from_nat.comp hj
  unfold roundPoint
  refine (hjr.add (Measurable.ite ?_ measurable_const measurable_const)).div_const _
  exact measurableSet_lt measurable_snd ((measurable_const.mul measurable_fst).sub hjr)

/-- The rounded point is on the grid: `r_M(x, w) ∈ S_M` [INC-P013, def:rounding]. (For `M = 0`, both
sides are the junk value `0`.) -/
lemma roundPoint_mem_unitGrid (M : ℕ) (x w : ℝ) : roundPoint M x w ∈ unitGrid M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [roundPoint, unitGrid]
  refine Finset.mem_image.2
    ⟨min ⌊(M : ℝ) * x⌋₊ (M - 1) +
      if w < (M : ℝ) * x - (min ⌊(M : ℝ) * x⌋₊ (M - 1) : ℕ) then 1 else 0, ?_, ?_⟩
  · rw [Finset.mem_range]
    split_ifs <;> omega
  · unfold roundPoint
    push_cast
    rfl

/-- Witness: the rounded law of a probability law is a probability law. -/
lemma isProbabilityMeasure_roundLaw (M : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (roundLaw M P) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  exact (Measure.isProbabilityMeasure_map_iff (measurable_roundPoint M).aemeasurable).2
    inferInstance

/-- Known case: `0` is rounded to `0`. -/
lemma roundPoint_zero (M : ℕ) {w : ℝ} (hw : 0 ≤ w) : roundPoint M 0 w = 0 := by
  simp [roundPoint, not_lt.mpr hw]

/-- Exclusion: the rounding is random: with `M = 1`, the point `1/2` is rounded to `1` by `w = 0`
and to `0` by `w = 1`. -/
lemma roundPoint_one_half : roundPoint 1 (1 / 2) 0 = 1 ∧ roundPoint 1 (1 / 2) 1 = 0 := by
  have h : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  constructor <;> norm_num [roundPoint, h]

end Incognita.TransferBandits
