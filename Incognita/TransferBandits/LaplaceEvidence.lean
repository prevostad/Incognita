/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LMLExplore.InformationTheory.LaplaceMixture
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Function.Floor
public import TauCeti.MeasureTheory.Constructions.UnitInterval
import LMLExplore.Data.EReal.BigOperators

/-! # Dyadic cells and the Laplace evidence

The objects of [INC-P018, def:cells and def:laplace] (paper `P018-structured-prior-data`): the
partition of `[0, 1]` into `2^h` dyadic cells, the law of the cell of an observation, and the
log-likelihood ratio of Laplace's rule of succession on the cells against a law.

## Conventions

* The cells are indexed by `Fin (2^h)`, from `0`: the paper's `C_{h,i}` is the cell `i - 1`. The
  map `dyadicCell h` is defined on `ℝ`; only its values on `[0, 1]` matter.
* Observations are a sequence `y : ℕ → ℝ` from the index `0`; the evidence reads
  `y 0, …, y (n - 1)`.
* The evidence is in `EReal`; it is `⊤` when the law does not charge a cell that was observed, and
  never `⊥`.

## Main definitions

* `dyadicCell h`, `cellLaw P h` (the law `P^{(h)}`), `cellFreq h y n` (the frequencies of the
  cells), `cellDist P h y n` (their `ℓ₁` distance to `P^{(h)}`).
* `laplaceEvidence h n y P`: the evidence `ℓ^h_n(P)`, with LMLExplore's `laplacePredictor`.

## Main statements

* `dyadicCell_eq_iff`, `dyadicCell_zero` (known cases): the cells are those of the paper.
* `coe_dyadicCell_eq_sub_cellIdx`: they are TauCeti's cells, reflected by `x ↦ 1 - x`.
* `measureReal_empiricalFiniteMeasure_dyadicCell`: `cellFreq` is TauCeti's empirical law.
* `laplaceEvidence_eq_coe` (known case): the formula of the paper when every cell is charged.
* `laplaceEvidence_eq_log_predictorLikelihoodRatio`: the logarithm of LMLExplore's ratio.
* `laplaceEvidence_eq_top` (known case), `laplaceEvidence_ne_bot`.
-/

@[expose] public section

open MeasureTheory Learning LMLExplore

open scoped ENNReal

namespace Incognita.TransferBandits

/-! ### Cells -/

/-- The index (from `0`) of the **dyadic cell** of level `h` of a point of `[0, 1]`
[INC-P018, def:cells]: the cell `0` is `[0, 2^{-h}]`, the cell `i ≥ 1` is `(i 2^{-h}, (i+1) 2^{-h}]`
(`dyadicCell_eq_iff`, `dyadicCell_zero`). TauCeti's `unitInterval.cellIdx (2 ^ h)` cuts `[0, 1]`
into the cells `[i 2^{-h}, (i+1) 2^{-h})`, closed on the left; the paper's are closed on the right,
and `x ↦ 1 - x` exchanges the two (`coe_dyadicCell_eq_sub_cellIdx`). -/
noncomputable def dyadicCell (h : ℕ) (x : ℝ) : Fin (2 ^ h) :=
  ⟨min (⌈x * 2 ^ h⌉₊ - 1) (2 ^ h - 1), by have := Nat.one_le_two_pow (n := h); omega⟩

/-- Known case: `0` is in the first cell. -/
@[simp]
lemma dyadicCell_zero (h : ℕ) : (dyadicCell h 0 : ℕ) = 0 := by simp [dyadicCell]

/-- Known case: for `x ∈ (0, 1]`, the cell of `x` is `i` if and only if
`i 2^{-h} < x ≤ (i + 1) 2^{-h}`. -/
lemma dyadicCell_eq_iff {h : ℕ} {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) (i : Fin (2 ^ h)) :
    dyadicCell h x = i ↔ (i : ℝ) / 2 ^ h < x ∧ x ≤ ((i : ℝ) + 1) / 2 ^ h := by
  have hp : (0 : ℝ) < 2 ^ h := by positivity
  have h1 : 1 ≤ ⌈x * 2 ^ h⌉₊ := Nat.one_le_ceil_iff.2 (mul_pos hx.1 hp)
  have h2 : ⌈x * 2 ^ h⌉₊ ≤ 2 ^ h := Nat.ceil_le.2 (by
    push_cast; exact mul_le_of_le_one_left hp.le hx.2)
  rw [div_lt_iff₀ hp, le_div_iff₀ hp, ← Nat.lt_ceil, ← Nat.cast_add_one, ← Nat.ceil_le, Fin.ext_iff]
  simp only [dyadicCell]
  omega

/-- The cells are those of TauCeti's equipartition of `[0, 1]`, reflected by `x ↦ 1 - x`. -/
lemma coe_dyadicCell_eq_sub_cellIdx (h : ℕ) (x : unitInterval) :
    (dyadicCell h x : ℕ) =
      2 ^ h - 1 - TauCeti.unitInterval.cellIdx (2 ^ h) (unitInterval.symm x) := by
  have hp : (0 : ℝ) < 2 ^ h := by positivity
  have hi := TauCeti.unitInterval.cellIdx_lt (Nat.two_pow_pos h) (unitInterval.symm x)
  have h1 := TauCeti.unitInterval.cellIdx_div_le (2 ^ h) (unitInterval.symm x)
  have h2 := fun hlt : _ + 1 < 2 ^ h ↦ ((TauCeti.unitInterval.cellIdx_eq_iff_of_succ_lt hlt
    (unitInterval.symm x)).1 rfl).2
  set i := TauCeti.unitInterval.cellIdx (2 ^ h) (unitInterval.symm x)
  rw [unitInterval.coe_symm_eq, Nat.cast_pow, Nat.cast_ofNat] at h1 h2
  rw [div_le_iff₀ hp] at h1
  have h3 : ⌈(x : ℝ) * 2 ^ h⌉₊ ≤ 2 ^ h - i := Nat.ceil_le.2 (by
    rw [Nat.cast_sub hi.le]; push_cast; linarith)
  have h4 (hlt : i + 1 < 2 ^ h) : 2 ^ h - (i + 1) < ⌈(x : ℝ) * 2 ^ h⌉₊ := Nat.lt_ceil.2 (by
    have := (lt_div_iff₀ hp).1 (h2 hlt)
    rw [Nat.cast_sub hlt.le]; push_cast; linarith)
  simp only [dyadicCell]
  omega

@[fun_prop]
lemma measurable_dyadicCell (h : ℕ) : Measurable (dyadicCell h) := by
  have h0 := Nat.two_pow_pos h
  exact (measurable_from_nat (f := fun n ↦ (⟨min (n - 1) (2 ^ h - 1), by omega⟩ : Fin _))).comp
    (Nat.measurable_ceil.comp (measurable_id.mul_const _))

/-- The law `P^{(h)}` of the cell of level `h` of an observation of law `P`
[INC-P018, def:cells]. -/
noncomputable def cellLaw (P : Measure ℝ) (h : ℕ) : Measure (Fin (2 ^ h)) := P.map (dyadicCell h)

instance isProbabilityMeasure_cellLaw (P : Measure ℝ) [IsProbabilityMeasure P] (h : ℕ) :
    IsProbabilityMeasure (cellLaw P h) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_dyadicCell h).aemeasurable).2 inferInstance

/-- The frequencies of the cells of level `h` in the observations `y 0, …, y (n - 1)`: the masses of
their empirical law (`measureReal_empiricalFiniteMeasure_dyadicCell`). -/
noncomputable def cellFreq (h : ℕ) (y : ℕ → ℝ) (n : ℕ) (i : Fin (2 ^ h)) : ℝ :=
  pullCount (fun u (z : ℕ → ℝ) ↦ dyadicCell h (z u)) i n y / n

/-- The frequencies of the cells are the masses of the empirical law of the cells observed,
TauCeti's `empiricalFiniteMeasure`. -/
lemma measureReal_empiricalFiniteMeasure_dyadicCell (h : ℕ) (y : ℕ → ℝ) (n : ℕ) (i : Fin (2 ^ h)) :
    (TauCeti.Probability.empiricalFiniteMeasure fun u : Fin n ↦ dyadicCell h (y u) :
      Measure (Fin (2 ^ h))).real {i} = cellFreq h y n i := by
  rw [measureReal_empiricalFiniteMeasure_singleton, cellFreq,
    ← typeCount_eq_pullCount (ξ := fun u (z : ℕ → ℝ) ↦ dyadicCell h (z u))]

/-- The `ℓ₁` distance between the frequencies of the cells in `y 0, …, y (n - 1)` and the law
`P^{(h)}` [INC-P018, alg:ptc and def:good]. -/
noncomputable def cellDist (P : Measure ℝ) (h : ℕ) (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i, |cellFreq h y n i - (cellLaw P h).real {i}|

/-- The `ℓ₁` distance between the frequencies of the cells and a law is at most `2`. -/
lemma cellDist_le_two (P : Measure ℝ) [IsProbabilityMeasure P] (h : ℕ) (y : ℕ → ℝ) (n : ℕ) :
    cellDist P h y n ≤ 2 := by
  have h1 : ∑ i, cellFreq h y n i ≤ 1 := by
    simp only [cellFreq, ← Finset.sum_div, ← Nat.cast_sum, sum_pullCount]
    exact div_self_le_one _
  have h2 : ∑ i, (cellLaw P h).real {i} = 1 := by simp
  calc cellDist P h y n ≤ ∑ i, (cellFreq h y n i + (cellLaw P h).real {i}) :=
        Finset.sum_le_sum fun i _ ↦ by
          have : 0 ≤ cellFreq h y n i := by unfold cellFreq; positivity
          have : 0 ≤ (cellLaw P h).real {i} := measureReal_nonneg
          rw [abs_le]; constructor <;> linarith
    _ ≤ 2 := by rw [Finset.sum_add_distrib]; linarith

/-! ### The Laplace evidence -/

/-- The **Laplace evidence** `ℓ^h_n(P)` of the observations `y 0, …, y (n - 1)` against the law `P`
[INC-P018, def:laplace]: the sum over `i < n` of the logarithm of the ratio of the probability that
Laplace's rule of succession (LMLExplore's `laplacePredictor`, on the `2^h` cells) gives to the cell
of `y i` after `y 0, …, y (i - 1)`, and of the probability `P(C(y_i))` of this cell. It is the
logarithm of LMLExplore's `predictorLikelihoodRatio` when `P` charges the cells observed
(`laplaceEvidence_eq_log_predictorLikelihoodRatio`); that real ratio is `0` where `P` does not
charge one of them, and the evidence is then `∞`, as in the paper. -/
noncomputable def laplaceEvidence (h n : ℕ) (y : ℕ → ℝ) (P : Measure ℝ) : EReal :=
  ∑ i ∈ Finset.range n,
    ((Real.log (laplacePredictor (fun u (z : ℕ → ℝ) ↦ dyadicCell h (z u)) i y
      (dyadicCell h (y i))) : EReal) - ENNReal.log (cellLaw P h {dyadicCell h (y i)}))

/-- Without observations the evidence is `0`. -/
@[simp]
lemma laplaceEvidence_zero (h : ℕ) (y : ℕ → ℝ) (P : Measure ℝ) : laplaceEvidence h 0 y P = 0 := by
  simp [laplaceEvidence]

/-- Known case: when `P` charges the cells observed, the evidence is the real number
`∑_{i < n} log ((1 + #{u < i : y_u ∈ C(y_i)}) / ((i + 2^h) P(C(y_i))))`, the formula of
[INC-P018, def:laplace] (with `i` from `0`). -/
lemma laplaceEvidence_eq_coe {h n : ℕ} {y : ℕ → ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ i < n, cellLaw P h {dyadicCell h (y i)} ≠ 0) :
    laplaceEvidence h n y P = ((∑ i ∈ Finset.range n,
      Real.log
        ((1 + ((Finset.range i).filter fun u ↦ dyadicCell h (y u) = dyadicCell h (y i)).card) /
        ((i + 2 ^ h) * (cellLaw P h).real {dyadicCell h (y i)})) : ℝ) : EReal) := by
  rw [laplaceEvidence, EReal.coe_finsetSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h0 := hP i (Finset.mem_range.1 hi)
  have hpos : 0 < (cellLaw P h).real {dyadicCell h (y i)} :=
    ENNReal.toReal_pos h0 (measure_ne_top _ _)
  rw [ENNReal.log_pos_real h0 (measure_ne_top _ _), ← EReal.coe_sub, laplacePredictor_def,
    ← div_div, Real.log_div (by positivity) hpos.ne']
  simp [pullCount, Measure.real, add_comm (1 : ℝ)]

/-- When `P` charges the cells observed, the evidence is the logarithm of LMLExplore's likelihood
ratio of Laplace's rule of succession against the law `P^{(h)}` of the cells. -/
lemma laplaceEvidence_eq_log_predictorLikelihoodRatio {h n : ℕ} {y : ℕ → ℝ} {P : Measure ℝ}
    [IsProbabilityMeasure P] (hP : ∀ i < n, cellLaw P h {dyadicCell h (y i)} ≠ 0) :
    laplaceEvidence h n y P = ((Real.log (predictorLikelihoodRatio (cellLaw P h)
      (laplacePredictor fun u (z : ℕ → ℝ) ↦ dyadicCell h (z u))
      (fun u z ↦ dyadicCell h (z u)) n y) : ℝ) : EReal) := by
  rw [laplaceEvidence_eq_coe hP, predictorLikelihoodRatio_def, Real.log_prod fun i hi ↦ ?_]
  · simp [laplacePredictor_def, div_div, pullCount, add_comm (1 : ℝ)]
  · have := ENNReal.toReal_pos (hP i (Finset.mem_range.1 hi)) (measure_ne_top _ _)
    rw [laplacePredictor_def, Measure.real]
    positivity

private lemma laplaceEvidence_term_ne_bot {h : ℕ} (y : ℕ → ℝ) (P : Measure ℝ)
    [IsProbabilityMeasure P] (i : ℕ) :
    ((Real.log (laplacePredictor (fun u (z : ℕ → ℝ) ↦ dyadicCell h (z u)) i y
      (dyadicCell h (y i))) : EReal) - ENNReal.log (cellLaw P h {dyadicCell h (y i)})) ≠ ⊥ := by
  rw [sub_eq_add_neg, EReal.add_ne_bot_iff]
  refine ⟨EReal.coe_ne_bot _, ?_⟩
  rw [Ne, EReal.neg_eq_bot_iff, ENNReal.log_eq_top_iff]
  exact measure_ne_top _ _

/-- Known case: the evidence is `∞` when an observed cell has probability `0` under `P`. -/
lemma laplaceEvidence_eq_top {h n : ℕ} {y : ℕ → ℝ} {P : Measure ℝ} {i : ℕ} (hi : i < n)
    (hP : cellLaw P h {dyadicCell h (y i)} = 0) [IsProbabilityMeasure P] :
    laplaceEvidence h n y P = ⊤ := by
  rw [laplaceEvidence, ← Finset.sum_erase_add _ _ (Finset.mem_range.2 hi), hP, ENNReal.log_zero,
    EReal.coe_sub_bot]
  exact EReal.add_top_of_ne_bot (EReal.sum_ne_bot.2 fun j _ ↦ laplaceEvidence_term_ne_bot y P j)

/-- The evidence is never `⊥`. -/
lemma laplaceEvidence_ne_bot (h n : ℕ) (y : ℕ → ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    laplaceEvidence h n y P ≠ ⊥ :=
  EReal.sum_ne_bot.2 fun j _ ↦ laplaceEvidence_term_ne_bot y P j

end Incognita.TransferBandits
