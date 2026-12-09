/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Deviations
public import Incognita.BatchedBandits.KInf.Deviations
public import Incognita.BatchedBandits.KInf.Dual
public import Incognita.BatchedBandits.KInf.Shift
public import Mathlib.Probability.HasLaw

/-! # P000: deviations of the empirical `𝒦_inf`

Proofs of the frozen statements of [INC-P000] on the deviations of `𝒦_inf(ν̂_n, ·)` for the
empirical law `ν̂_n = n⁻¹ ∑_{i < n} δ_(Y_i)` of i.i.d. variables `Y_i` of law `ν` on `[0, 1]`,
with exactly the frozen types:

* `kinf_lower_deviation` (Lemma `lem:lowerdev`), from `measure_forall_sum_log_le_le` at an
  `ε'/4`-optimal `λ` of the dual formula of `𝒦_inf(ν, μ)` (`exists_dInf_sub_lt_dual`);
* `kinf_upper_deviation` (Lemma `lem:upperdev`), from `measure_exists_add_le_sum_log_le` with the
  bound `K = 𝒦_inf(ν, μ)` of the dual formula (`ofReal_dual_le_dInf`);
* `single_gain` (Lemma `lem:single`), from `measure_exists_le_sum_log_le`;
* `pair_gain` (Lemma `lem:pair`), from `measure_exists_le_sum_log_le_and_le_sum`.

These library lemmas are stated with the sums `F(λ) = ∑_{i < n} log (1 - λ (Y_i - μ))`, for
measurable variables. The bridges: `empirical_mem_unitLaws` and `integral_empirical`
(`F(λ) = n E_(ν̂_n)[log (1 - λ (X - μ))]`), `exists_le_sum_log_of_le_mul_dInf` (the dual formula
at accuracy `1/n` turns `n 𝒦_inf(ν̂_n, r) ≥ z` into some `F(λ) ≥ z - 1`), and
`exists_measurable_hasLaw` with `measure_congr_seq` (a measurable version of the variables, which
`HasLaw` only gives up to null sets).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory LMLExplore LMLExplore.Bandits
  Incognita.BatchedBandits Finset
open scoped ENNReal

namespace Incognita.P000

/-- The empirical law `n⁻¹ ∑_{i < n} δ_(y_i)` of `n ≥ 1` points of `[0, 1]` is a law on `[0, 1]`. -/
lemma empirical_mem_unitLaws {n : ℕ} (hn : 1 ≤ n) {y : ℕ → ℝ}
    (hy : ∀ i < n, y i ∈ Set.Icc (0 : ℝ) 1) :
    (n : ℝ≥0∞)⁻¹ • ∑ i ∈ range n, Measure.dirac (y i) ∈ unitLaws := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  refine ⟨⟨?_⟩, ?_⟩
  · rw [smul_apply, _root_.sum_apply, smul_eq_mul]
    simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top n)
  · rw [ae_iff, smul_apply, ← Set.compl_ofPred, Set.ofPred_mem_eq,
      _root_.sum_apply, smul_eq_mul,
      Finset.sum_eq_zero fun i hi ↦ ?_, mul_zero]
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    exact Set.indicator_of_notMem (not_not.mpr (hy i (Finset.mem_range.mp hi))) _

/-- The integral against the empirical law `n⁻¹ ∑_{i < n} δ_(y_i)` is the average
`n⁻¹ ∑_{i < n} f(y_i)`. -/
lemma integral_empirical (n : ℕ) (y : ℕ → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂((n : ℝ≥0∞)⁻¹ • ∑ i ∈ range n, Measure.dirac (y i)) =
      (n : ℝ)⁻¹ * ∑ i ∈ range n, f (y i) := by
  rw [integral_smul_measure,
    integral_finsetSum_measure fun i _ ↦ integrable_dirac eNorm_lt_top,
    Finset.sum_congr rfl fun i _ ↦ integral_dirac _ _, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]

/-- `F(λ) = ∑_{i < n} log (1 - λ (y_i - μ))` is `n` times the dual function of the empirical law. -/
lemma sum_log_eq_mul_integral {n : ℕ} (hn : 1 ≤ n) (y : ℕ → ℝ) (lam μ : ℝ) :
    ∑ i ∈ range n, Real.log (1 - lam * (y i - μ)) =
      n * ∫ x, Real.log (1 - lam * (x - μ))
        ∂((n : ℝ≥0∞)⁻¹ • ∑ i ∈ range n, Measure.dirac (y i)) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [integral_empirical, ← mul_assoc, mul_inv_cancel₀ hnR, one_mul]

/-- [INC-P000, proof of Lemma `lem:single`, the event] For `n ≥ 1` points `y_i ∈ [0, 1]`,
`r ∈ [0, 1)` and every `z`: if `n 𝒦_inf(ν̂_n, r) ≥ z`, some `λ ∈ [0, 1/(1-r))` has
`F(λ) = ∑_{i < n} log (1 - λ (y_i - r)) ≥ z - 1` (the dual formula at accuracy `1/n`,
`exists_dInf_sub_lt_dual`). -/
lemma exists_le_sum_log_of_le_mul_dInf {n : ℕ} (hn : 1 ≤ n) {y : ℕ → ℝ}
    (hy : ∀ i < n, y i ∈ Set.Icc (0 : ℝ) 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℝ}
    (hK : ENNReal.ofReal z ≤
      n * dInf unitLaws ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ range n, Measure.dirac (y i)) r) :
    ∃ lam, 0 ≤ lam ∧ lam * (1 - r) < 1 ∧
      z - 1 ≤ ∑ i ∈ range n, Real.log (1 - lam * (y i - r)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hG := empirical_mem_unitLaws hn hy
  have hfin := dInf_unitLaws_ne_top hG hr1
  obtain ⟨lam, hlam0, hlam1, hlam⟩ := exists_dInf_sub_lt_dual hG hr0 hr1 (ε := 1 / n)
    (by positivity)
  refine ⟨lam, hlam0, hlam1, ?_⟩
  set D := (dInf unitLaws ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ range n, Measure.dirac (y i)) r).toReal
  have hzD : z ≤ n * D := by
    rcases le_or_gt z 0 with hz | hz
    · exact hz.trans (mul_nonneg hnR.le ENNReal.toReal_nonneg)
    · have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hfin) hK
      rwa [ENNReal.toReal_ofReal hz.le, ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  rw [sum_log_eq_mul_integral hn]
  have h := mul_lt_mul_of_pos_left hlam hnR
  rw [mul_sub, mul_one_div_cancel hnR.ne'] at h
  linarith

/-- A measurable version of i.i.d. variables: for `Y_i` independent of law `ν`, some measurable
`Y'_i`, almost surely equal to all the `Y_i`, are independent of law `ν`. -/
lemma exists_measurable_hasLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ν : Measure ℝ} {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) ν P) :
    ∃ Y' : ℕ → Ω → ℝ, (∀ i, Measurable (Y' i)) ∧ (∀ᵐ ω ∂P, ∀ i, Y' i ω = Y i ω) ∧
      iIndepFun Y' P ∧ ∀ i, HasLaw (Y' i) ν P := by
  refine ⟨fun i ↦ (hlaw i).aemeasurable.mk (Y i), fun i ↦ (hlaw i).aemeasurable.measurable_mk,
    ae_all_iff.mpr fun i ↦ (hlaw i).aemeasurable.ae_eq_mk.symm,
    hind.congr fun i ↦ (hlaw i).aemeasurable.ae_eq_mk,
    fun i ↦ (hlaw i).congr (hlaw i).aemeasurable.ae_eq_mk.symm⟩

/-- An event that reads a sequence of variables has the same probability for two sequences that
are almost surely equal. -/
lemma measure_congr_seq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y Y' : ℕ → Ω → ℝ} (h : ∀ᵐ ω ∂P, ∀ i, Y' i ω = Y i ω) (S : (ℕ → ℝ) → Prop) :
    P {ω | S fun i ↦ Y i ω} = P {ω | S fun i ↦ Y' i ω} := by
  refine measure_congr (h.mono fun ω hω ↦ ?_)
  have : (fun i ↦ Y' i ω) = fun i ↦ Y i ω := funext hω
  change S (fun i ↦ Y i ω) ↔ S (fun i ↦ Y' i ω)
  rw [this]

/-- The variables of law `ν` on `[0, 1]` lie in `[0, 1]`, almost surely all together. -/
lemma ae_forall_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ν : Measure ℝ} (hν : ν ∈ unitLaws) {Y : ℕ → Ω → ℝ} (hlaw : ∀ i, HasLaw (Y i) ν P) :
    ∀ᵐ ω ∂P, ∀ i, Y i ω ∈ Set.Icc (0 : ℝ) 1 :=
  ae_all_iff.mpr fun i ↦
    ((hlaw i).ae_iff (p := fun x ↦ x ∈ Set.Icc (0 : ℝ) 1) measurableSet_Icc.mem).mpr hν.2

/-- [INC-P000, Lemma `lem:lowerdev`] For i.i.d. `Y_i` of law `ν` on `[0, 1]`, `μ ∈ [0, 1)`,
`ε' > 0` and `N ≥ 1`, `P(𝒦_inf(ν̂_N, μ) ≤ 𝒦_inf(ν, μ) - ε') ≤ e^(-ρ' N)`. With `λ` such that
`A = E_ν[log (1 - λ (Y - μ))] > 𝒦_inf(ν, μ) - ε'/4` (`exists_dInf_sub_lt_dual`), the event is
contained in `{∀ λ'', F(λ'') ≤ N (A - 3ε'/4)}` (`ofReal_dual_le_dInf` for `ν̂_N`), bounded by
`measure_forall_sum_log_le_le`. -/
theorem kinf_lower_deviation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {ν : MeasureTheory.Measure ℝ} (hν : ν ∈ Incognita.BatchedBandits.unitLaws)
    {Y : ℕ → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (Y i) ν P) {μ ε' : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hε' : 0 < ε') {N : ℕ} (hN : 1 ≤ N) :
    P {ω | LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
          ((N : ENNReal)⁻¹ • ∑ i ∈ Finset.range N, MeasureTheory.Measure.dirac (Y i ω)) μ +
            ENNReal.ofReal ε' ≤ LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws ν μ} ≤
      ENNReal.ofReal (Real.exp (-(ε' ^ 2 / (2 * (Real.log (1 / (1 - μ)) -
        Real.log (1 - Real.exp (-(ε' / 4)))) ^ 2) * N))) := by
  have := hν.1
  obtain ⟨Y', hmeas, hae, hind', hlaw'⟩ := exists_measurable_hasLaw hind hlaw
  set K := dInf unitLaws ν μ with hKdef
  have hKfin : K ≠ ⊤ := dInf_unitLaws_ne_top hν hμ1
  obtain ⟨lam, hlam0, hlam1, hlam⟩ := exists_dInf_sub_lt_dual hν hμ0 hμ1 (ε := ε' / 4)
    (by positivity)
  rw [measure_congr_seq hae (fun y ↦ dInf unitLaws
    ((N : ℝ≥0∞)⁻¹ • ∑ i ∈ range N, Measure.dirac (y i)) μ + ENNReal.ofReal ε' ≤ K)]
  refine le_trans (measure_mono_ae ?_) (measure_forall_sum_log_le_le hind' hmeas
    (fun i ↦ (hlaw' i).map_eq) hν.2 hμ0 hμ1 hε' hlam0 hlam1 hN)
  filter_upwards [ae_forall_mem_Icc hν hlaw'] with ω hω
  intro hev l hl0 hl1
  set G := (N : ℝ≥0∞)⁻¹ • ∑ i ∈ range N, Measure.dirac (Y' i ω) with hGdef
  have hG : G ∈ unitLaws := empirical_mem_unitLaws hN fun i _ ↦ hω i
  have hGfin := dInf_unitLaws_ne_top hG hμ1
  -- `E_G[g_l] ≤ 𝒦_inf(G, μ) ≤ 𝒦_inf(ν, μ) - ε'`
  have hle : (dInf unitLaws G μ).toReal + ε' ≤ K.toReal := by
    have := ENNReal.toReal_mono hKfin hev
    rwa [ENNReal.toReal_add hGfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε'.le] at this
  have hdual : ∫ x, Real.log (1 - l * (x - μ)) ∂G ≤ (dInf unitLaws G μ).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hGfin).mp (ofReal_dual_le_dInf hG hl0 hl1)
  have hN' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [sum_log_eq_mul_integral hN]
  exact mul_le_mul_of_nonneg_left (by linarith) hN'

/-- [INC-P000, Lemma `lem:upperdev`] For i.i.d. `Y_i` of law `ν` on `[0, 1]`, `μ ∈ [0, 1)`,
`ε' > 0` and `n ≥ 1`, `P(𝒦_inf(ν̂_n, μ) ≥ 𝒦_inf(ν, μ) + ε') ≤ n_g e^(-ρ' n)`. With
`K = 𝒦_inf(ν, μ)`, an upper bound of the dual formula of `ν` (`ofReal_dual_le_dInf`), the event is
contained in `{∃ λ, F(λ) ≥ n (K + 7ε'/8)}` (an `ε'/8`-optimal `λ` for `ν̂_n`,
`exists_dInf_sub_lt_dual`), bounded by `measure_exists_add_le_sum_log_le`. -/
theorem kinf_upper_deviation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {ν : MeasureTheory.Measure ℝ} (hν : ν ∈ Incognita.BatchedBandits.unitLaws)
    {Y : ℕ → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (Y i) ν P) {μ ε' : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hε' : 0 < ε') {n : ℕ} (hn : 1 ≤ n) :
    P {ω | LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws ν μ + ENNReal.ofReal ε' ≤
          LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
            ((n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, MeasureTheory.Measure.dirac (Y i ω)) μ} ≤
      ENNReal.ofReal ((⌈8 / (ε' * (1 - Real.exp (-(ε' / 4))) * (1 - μ))⌉₊ + 1 : ℕ) *
        Real.exp (-(ε' ^ 2 / (2 * (Real.log (1 / (1 - μ)) -
          Real.log (1 - Real.exp (-(ε' / 4)))) ^ 2) * n))) := by
  have := hν.1
  obtain ⟨Y', hmeas, hae, hind', hlaw'⟩ := exists_measurable_hasLaw hind hlaw
  set K := dInf unitLaws ν μ with hKdef
  have hKfin : K ≠ ⊤ := dInf_unitLaws_ne_top hν hμ1
  have hK : ∀ l, 0 ≤ l → l * (1 - μ) < 1 → ∫ y, Real.log (1 - l * (y - μ)) ∂ν ≤ K.toReal :=
    fun l hl0 hl1 ↦ (ENNReal.ofReal_le_iff_le_toReal hKfin).mp (ofReal_dual_le_dInf hν hl0 hl1)
  rw [measure_congr_seq hae (fun y ↦ K + ENNReal.ofReal ε' ≤ dInf unitLaws
    ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ range n, Measure.dirac (y i)) μ)]
  refine le_trans (measure_mono_ae ?_) (measure_exists_add_le_sum_log_le hind' hmeas
    (fun i ↦ (hlaw' i).map_eq) hν.2 hμ0 hμ1 hε' hK hn)
  filter_upwards [ae_forall_mem_Icc hν hlaw'] with ω hω
  intro hev
  set G := (n : ℝ≥0∞)⁻¹ • ∑ i ∈ range n, Measure.dirac (Y' i ω) with hGdef
  have hG : G ∈ unitLaws := empirical_mem_unitLaws hn fun i _ ↦ hω i
  have hGfin := dInf_unitLaws_ne_top hG hμ1
  have hle : K.toReal + ε' ≤ (dInf unitLaws G μ).toReal := by
    have := ENNReal.toReal_mono hGfin hev
    rwa [ENNReal.toReal_add hKfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε'.le] at this
  obtain ⟨l, hl0, hl1, hl⟩ := exists_dInf_sub_lt_dual hG hμ0 hμ1 (ε := ε' / 8) (by positivity)
  refine ⟨l, hl0, hl1, ?_⟩
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [sum_log_eq_mul_integral hn]
  exact mul_le_mul_of_nonneg_left (by linarith) hn'

/-- The second bound of Lemmas `lem:single` and `lem:pair`:
`k_n e^(2s) e^(-s z) ≤ (4 + 2κ(r)) e^(2s) n² e^(-s z)`, from `k_n ≤ (4 + 2κ(r)) n²`
(`dualGridSize_le`). -/
lemma dualGridSize_mul_exp_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (η z : ℝ) :
    ((⌈2 * n * Real.log (n / (1 - r))⌉₊ + 1 : ℕ) : ℝ) *
        Real.exp (2 * (1 + 2 * η)) * Real.exp (-(1 + 2 * η) * z) ≤
      (4 + 2 * Real.log (1 / (1 - r))) * Real.exp (2 * (1 + 2 * η)) * n ^ 2 *
        Real.exp (-(1 + 2 * η) * z) := by
  have h := mul_le_mul_of_nonneg_right (dualGridSize_le hn hr0 hr1)
    (by positivity : 0 ≤ Real.exp (2 * (1 + 2 * η)) * Real.exp (-(1 + 2 * η) * z))
  linarith

/-- [INC-P000, Lemma `lem:single`] For i.i.d. `Y_i` of law `ν` on `[0, 1]` of mean `m`,
`0 ≤ r < m`, `η ≥ 0` with `2ηr ≤ m - r`, `n ≥ 1` and every `z`,
`P(n 𝒦_inf(ν̂_n, r) ≥ z) ≤ k_n e^(2(1+2η)) e^(-(1+2η)z) ≤ (4 + 2κ(r)) e^(2(1+2η)) n² e^(-(1+2η)z)`.
The event is contained in `{∃ λ, F(λ) ≥ z - 1}` (`exists_le_sum_log_of_le_mul_dInf`), bounded by
`measure_exists_le_sum_log_le`; the second bound is `dualGridSize_mul_exp_le`. -/
theorem single_gain {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {ν : MeasureTheory.Measure ℝ} (hν : ν ∈ Incognita.BatchedBandits.unitLaws)
    {Y : ℕ → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (Y i) ν P) {r η : ℝ} (hr0 : 0 ≤ r)
    (hrm : r < ∫ x, x ∂ν) (hη : 0 ≤ η) (hηr : 2 * η * r ≤ (∫ x, x ∂ν) - r)
    {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    P {ω | ENNReal.ofReal z ≤ n * LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
          ((n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, MeasureTheory.Measure.dirac (Y i ω)) r} ≤
        ENNReal.ofReal ((⌈2 * n * Real.log (n / (1 - r))⌉₊ + 1 : ℕ) *
          Real.exp (2 * (1 + 2 * η)) * Real.exp (-(1 + 2 * η) * z)) ∧
      ((⌈2 * n * Real.log (n / (1 - r))⌉₊ + 1 : ℕ) : ℝ) *
          Real.exp (2 * (1 + 2 * η)) * Real.exp (-(1 + 2 * η) * z) ≤
        (4 + 2 * Real.log (1 / (1 - r))) * Real.exp (2 * (1 + 2 * η)) * n ^ 2 *
          Real.exp (-(1 + 2 * η) * z) := by
  have := hν.1
  have hr1 : r < 1 := hrm.trans_le (integral_id_mem_Icc_of_mem_unitLaws hν).2
  refine ⟨?_, dualGridSize_mul_exp_le hn hr0 hr1 η z⟩
  obtain ⟨Y', hmeas, hae, hind', hlaw'⟩ := exists_measurable_hasLaw hind hlaw
  rw [measure_congr_seq hae (fun y ↦ ENNReal.ofReal z ≤ n * dInf unitLaws
    ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ range n, Measure.dirac (y i)) r)]
  have hb : ∀ i, ∀ᵐ ω ∂P, Y' i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mp (ae_forall_mem_Icc hν hlaw')
  refine le_trans (measure_mono_ae ?_) (measure_exists_le_sum_log_le hind' hmeas hb
    (fun i ↦ (hlaw' i).integral_eq) hr0 hr1 hη hηr hn z)
  filter_upwards [ae_forall_mem_Icc hν hlaw'] with ω hω
  exact exists_le_sum_log_of_le_mul_dInf hn (fun i _ ↦ hω i) hr0 hr1

/-- [INC-P000, Lemma `lem:pair`] For i.i.d. `Y_i` of law `ν` on `[0, 1]`, `0 ≤ r < 1`, `θ ≥ 0` and
`η ≥ 0` with `e^(2ηκ(r)) Φ_ν(θ, q) ≤ 1` and `e^(2ηκ(r)) Ψ_ν(θ, q) ≤ 1 - r`, `1 ≤ n ≤ n'` and
every `z`, `P(n 𝒦_inf(ν̂_n, r) ≥ z, S_(n') ≥ n' q) ≤ k_n e^(2(1+2η)) e^(-(1+2η)z)
≤ (4 + 2κ(r)) e^(2(1+2η)) n² e^(-(1+2η)z)`. The event is contained in
`{∃ λ, F(λ) ≥ z - 1, S_(n') ≥ n' q}` (`exists_le_sum_log_of_le_mul_dInf`), bounded by
`measure_exists_le_sum_log_le_and_le_sum` (whose moment conditions read on the law `ν` of each
`Y_i`); the second bound is `dualGridSize_mul_exp_le`. -/
theorem pair_gain {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {ν : MeasureTheory.Measure ℝ} (hν : ν ∈ Incognita.BatchedBandits.unitLaws)
    {Y : ℕ → Ω → ℝ} (hind : ProbabilityTheory.iIndepFun Y P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (Y i) ν P) {r q θ η : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hθ : 0 ≤ θ) (hη : 0 ≤ η)
    (hΦ : Real.exp (2 * η * Real.log (1 / (1 - r))) * ∫ y, Real.exp (θ * (y - q)) ∂ν ≤ 1)
    (hΨ : Real.exp (2 * η * Real.log (1 / (1 - r))) *
      ∫ y, (1 - y) * Real.exp (θ * (y - q)) ∂ν ≤ 1 - r)
    {n n' : ℕ} (hn : 1 ≤ n) (hnn' : n ≤ n') (z : ℝ) :
    P {ω | ENNReal.ofReal z ≤ n * LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws
          ((n : ENNReal)⁻¹ • ∑ i ∈ Finset.range n, MeasureTheory.Measure.dirac (Y i ω)) r ∧
        n' * q ≤ ∑ i ∈ Finset.range n', Y i ω} ≤
        ENNReal.ofReal ((⌈2 * n * Real.log (n / (1 - r))⌉₊ + 1 : ℕ) *
          Real.exp (2 * (1 + 2 * η)) * Real.exp (-(1 + 2 * η) * z)) ∧
      ((⌈2 * n * Real.log (n / (1 - r))⌉₊ + 1 : ℕ) : ℝ) *
          Real.exp (2 * (1 + 2 * η)) * Real.exp (-(1 + 2 * η) * z) ≤
        (4 + 2 * Real.log (1 / (1 - r))) * Real.exp (2 * (1 + 2 * η)) * n ^ 2 *
          Real.exp (-(1 + 2 * η) * z) := by
  refine ⟨?_, dualGridSize_mul_exp_le hn hr0 hr1 η z⟩
  obtain ⟨Y', hmeas, hae, hind', hlaw'⟩ := exists_measurable_hasLaw hind hlaw
  rw [measure_congr_seq hae (fun y ↦ ENNReal.ofReal z ≤ n * dInf unitLaws
    ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ range n, Measure.dirac (y i)) r ∧ n' * q ≤ ∑ i ∈ range n', y i)]
  have hb : ∀ i, ∀ᵐ ω ∂P, Y' i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.mp (ae_forall_mem_Icc hν hlaw')
  have hΦ' : ∀ i, Real.exp (2 * η * Real.log (1 / (1 - r))) *
      ∫ ω, Real.exp (θ * (Y' i ω - q)) ∂P ≤ 1 := fun i ↦ by
    have h := (hlaw' i).integral_comp (f := fun y ↦ Real.exp (θ * (y - q)))
      (by fun_prop : Measurable fun y : ℝ ↦ Real.exp (θ * (y - q))).aestronglyMeasurable
    simp only [Function.comp_def] at h
    rwa [h]
  have hΨ' : ∀ i, Real.exp (2 * η * Real.log (1 / (1 - r))) *
      ∫ ω, (1 - Y' i ω) * Real.exp (θ * (Y' i ω - q)) ∂P ≤ 1 - r := fun i ↦ by
    have h := (hlaw' i).integral_comp (f := fun y ↦ (1 - y) * Real.exp (θ * (y - q)))
      (by fun_prop : Measurable fun y : ℝ ↦ (1 - y) * Real.exp (θ * (y - q))).aestronglyMeasurable
    simp only [Function.comp_def] at h
    rwa [h]
  refine le_trans (measure_mono_ae ?_) (measure_exists_le_sum_log_le_and_le_sum hind' hmeas hb
    hr0 hr1 hθ hη hΦ' hΨ' hn hnn' z)
  filter_upwards [ae_forall_mem_Icc hν hlaw'] with ω hω
  rintro ⟨hK, hS⟩
  exact ⟨exists_le_sum_log_of_le_mul_dInf hn (fun i _ ↦ hω i) hr0 hr1 hK, hS⟩

end Incognita.P000
