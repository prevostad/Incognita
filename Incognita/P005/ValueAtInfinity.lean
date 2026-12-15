/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.Basic
public import Incognita.P005.LargestAtom

/-! # P005, `prop:kinfty`(iii): `𝒦` at a Dirac mass is the value at infinity

Proof of the frozen statement `Incognita.Statements.P005.kinf_dirac` ([INC-P005, Proposition
`prop:kinfty`(iii)]): `𝒦(δ_y, μ) = 𝒦_∞(κ)` for all `y, μ`.

* Lower bound (`ofReal_kurtKinfInfty_le_klDiv_dirac`): `KL(δ_y, Q) ≥ kl(1, Q({y})) = log (1/Q({y}))`
  by LMLExplore's data processing inequality `klBer_measureReal_le_klDiv` on the set `{y}`, and
  `Q({y}) ≤ q_κ` on `𝓗_κ` (`measure_singleton_le_kurtLargestAtom`). The paper goes through `𝒢` and
  `lem:repr`; on `𝓗_κ` directly the argument is the same.
* Upper bound: the two-point law `q_κ δ_y + (1 - q_κ) δ_{y'}` lies in `𝓗_κ`
  (`twoPoint_kurtLargestAtom`), its mean exceeds `μ` when `y'` is large, and it dominates
  `q_κ δ_y`, so `KL(δ_y, ·) ≤ log (1/q_κ)` (`Incognita.klDiv_le_ofReal_neg_log_of_smul_le`). The
  paper uses `lem:mixture` (a mixture with a far atom and `p ↓ 1 - q_κ`); at a Dirac mass the
  two-point law attains the bound directly.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory

open scoped ENNReal NNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-- For `κ > 1`, `Q ∈ 𝓗_κ` and `y ∈ ℝ`, `KL(δ_y, Q) ≥ log (1 / q_κ) = 𝒦_∞(κ)`: data processing on
`{y}` gives `KL(δ_y, Q) ≥ kl(1, Q({y}))`, and `kl(1, ·)` is non-increasing while `Q({y}) ≤ q_κ`. -/
lemma ofReal_kurtKinfInfty_le_klDiv_dirac {κ : ℝ} (hκ : 1 < κ) {Q : Measure ℝ}
    (hQ : Q ∈ kurtosisLaws κ) (y : ℝ) :
    ENNReal.ofReal (kurtKinfInfty κ) ≤ klDiv (Measure.dirac y) Q := by
  have := hQ.1
  obtain ⟨hk1, hk2⟩ := kurtLargestAtom_mem_Ioo hκ
  have hq : Q.real {y} ≤ kurtLargestAtom κ := by
    have h := measure_singleton_le_kurtLargestAtom hκ hQ y
    rw [← ofReal_measureReal (measure_ne_top Q {y})] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h
  have hq0 : Q.real {y} ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hk : kurtLargestAtom κ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hk2.le⟩
  have hp : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  calc ENNReal.ofReal (kurtKinfInfty κ) = LMLExplore.klBer 1 (kurtLargestAtom κ) := by
        rw [LMLExplore.klBer_eq_ofReal_klBerReal hp hk
          ((LMLExplore.klBer_ne_top_iff hp hk).2 ⟨fun h ↦ by linarith, fun _ ↦ rfl⟩),
          InformationTheory.klBerReal_one_left, kurtKinfInfty, one_div, Real.log_inv]
    _ ≤ LMLExplore.klBer 1 (Q.real {y}) :=
        (LMLExplore.strictAntiOn_klBer hp).antitoneOn hq0 hk hq
    _ = LMLExplore.klBer ((Measure.dirac y).real {y}) (Q.real {y}) := by simp
    _ ≤ klDiv (Measure.dirac y) Q :=
        LMLExplore.klBer_measureReal_le_klDiv (measurableSet_singleton y)

/-- [INC-P005, Proposition `prop:kinfty`(iii)] Let `κ > 1`. For every `y ∈ ℝ` and every `μ ∈ ℝ`,
`𝒦(δ_y, μ) = 𝒦_∞(κ)`. -/
theorem kinf_dirac {κ : ℝ} (hκ : 1 < κ) (y μ : ℝ) :
    LMLExplore.Bandits.dInf (Incognita.StochasticBandits.kurtosisLaws κ)
        (MeasureTheory.Measure.dirac y) μ =
      ENNReal.ofReal (Incognita.StochasticBandits.kurtKinfInfty κ) := by
  refine le_antisymm ?_ (LMLExplore.Bandits.le_dInf_iff.2 fun Q hQ _ ↦
    ofReal_kurtKinfInfty_le_klDiv_dirac hκ hQ y)
  obtain ⟨hk1, hk2⟩ := kurtLargestAtom_mem_Ioo hκ
  have h1q : 0 < 1 - kurtLargestAtom κ := by linarith
  have hd : 0 < (|μ - y| + 1) / (1 - kurtLargestAtom κ) := by positivity
  have hy' : y + (|μ - y| + 1) / (1 - kurtLargestAtom κ) ≠ y := by linarith
  obtain ⟨hmem, -, -⟩ := twoPoint_kurtLargestAtom hκ hy'
  have hmean : μ < ∫ x, id x ∂(ENNReal.ofReal (kurtLargestAtom κ) • Measure.dirac y +
      ENNReal.ofReal (1 - kurtLargestAtom κ) •
        Measure.dirac (y + (|μ - y| + 1) / (1 - kurtLargestAtom κ))) := by
    rw [integral_twoPoint (by linarith) hk2.le]
    simp only [id_eq]
    rw [mul_add, mul_div_cancel₀ _ h1q.ne']
    linarith [le_abs_self (μ - y)]
  refine (LMLExplore.Bandits.dInf_le hmem hmean).trans ?_
  have := isProbabilityMeasure_twoPoint (by linarith) hk2.le y
    (y + (|μ - y| + 1) / (1 - kurtLargestAtom κ))
  have hc : 0 < (kurtLargestAtom κ).toNNReal := Real.toNNReal_pos.mpr (by linarith)
  have hle : (kurtLargestAtom κ).toNNReal • Measure.dirac y ≤
      ENNReal.ofReal (kurtLargestAtom κ) • Measure.dirac y +
        ENNReal.ofReal (1 - kurtLargestAtom κ) •
          Measure.dirac (y + (|μ - y| + 1) / (1 - kurtLargestAtom κ)) := by
    rw [ENNReal.smul_def]
    exact Measure.le_add_right le_rfl
  refine (Incognita.klDiv_le_ofReal_neg_log_of_smul_le hc hle).trans_eq ?_
  rw [Real.coe_toNNReal _ (by linarith), kurtKinfInfty, one_div, Real.log_inv]

end Incognita.P005
