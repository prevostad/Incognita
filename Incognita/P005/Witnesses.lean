/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P007.Kurtosis
public import Incognita.StochasticBandits.KLUCBKurt
public import Incognita.StochasticBandits.KurtosisDual
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Joint satisfiability of the hypotheses of the frozen statements of P005

For each frozen statement `Incognita.Statements.P005.<name>`, the lemma
`Incognita.P005.<name>_satisfiable` exhibits an explicit instance that satisfies all its
hypotheses at once. Throughout `κ = 3`.

* Statements about one law `P` (`prop:dual`, `prop:kinfty`, `prop:regularity`, `cor:largegap`):
  `δ_0` when `P` is any law (or any law with a finite fourth moment, or a finitely supported law),
  and `Ber(1/2) ∈ 𝓗_3` (P007's `kurtosisLaws_witnesses`) when `P ∈ 𝓗_κ` or when `P` must not be
  a Dirac mass; the sequences of `prop:regularity`(i) and `lem:escape` are constant.
* Statements about the index (`lem:index`(ii)–(iii)): the arms `Bool` and the history of one round
  that pulls `true` and receives `0`, with `N = 1 ≤ g(1, 1) / 𝒦_∞(3)` (since `𝒦_∞(3) < log 2 < 1`
  and `g ≥ 1`); `lem:index`(i): the arms `Bool` and `n = 1`.
* `prop:kinfty`(iv) has no hypothesis but `κ > 1`, inside the statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

open scoped ENNReal

namespace Incognita.P005

open Incognita.StochasticBandits

/-! ### The laws -/

/-- The law `Ber(1/2)` on `{0, 1} ⊆ ℝ`, of kurtosis `1`. -/
noncomputable abbrev bernHalf : Measure ℝ :=
  bernoulliMeasure (1 : ℝ) 0 (Set.projIcc 0 1 zero_le_one (1 / 2))

lemma bernHalf_mem : bernHalf ∈ kurtosisLaws 3 :=
  (Incognita.P007.kurtosisLaws_witnesses (by norm_num)).1

lemma bernHalf_ne_dirac (x : ℝ) : bernHalf ≠ Measure.dirac x := fun h ↦
  dirac_not_mem_kurtosisLaws 3 x (h ▸ bernHalf_mem)

/-- `Ber(1/2)` as an element of `ProbabilityMeasure ℝ`. -/
noncomputable abbrev bernHalfPM : ProbabilityMeasure ℝ := ⟨bernHalf, inferInstance⟩

lemma integrable_pow_four_dirac (y : ℝ) : Integrable (fun x : ℝ ↦ x ^ 4) (Measure.dirac y) :=
  integrable_dirac (by simp)

/-! ### `prop:dual` -/

/-- `prop:dual`(i), formulas: `κ = 3`, `P = δ_0`. -/
lemma kinf_eq_normalised_satisfiable :
    ∃ (κ : ℝ) (P : Measure ℝ), 1 < κ ∧ IsProbabilityMeasure P :=
  ⟨3, Measure.dirac 0, by norm_num, inferInstance⟩

/-- `prop:dual`(i), in the level: `κ = 3`, `P = δ_0`. -/
lemma kinf_mono_rightContinuous_satisfiable :
    ∃ (κ : ℝ) (P : Measure ℝ), 1 < κ ∧ IsProbabilityMeasure P :=
  kinf_eq_normalised_satisfiable

/-- `prop:dual`(ii): `κ = 3`. -/
lemma normalised_class_satisfiable : ∃ κ : ℝ, 1 < κ := ⟨3, by norm_num⟩

/-- `prop:dual`(iii): `κ = 3`. -/
lemma dual_set_satisfiable : ∃ κ : ℝ, 1 < κ := ⟨3, by norm_num⟩

/-- `prop:dual`(iv): `κ = 3`, `R = δ_0`, for which `E_R log (1 + |Y|) = 0 < ∞` (the second case of
the item). -/
lemma normalisedKinf_dual_satisfiable :
    ∃ (κ : ℝ) (R : Measure ℝ), 1 < κ ∧ IsProbabilityMeasure R ∧
      ∫⁻ y, ENNReal.ofReal (Real.log (1 + |y|)) ∂R < ⊤ :=
  ⟨3, Measure.dirac 0, by norm_num, inferInstance, by simp⟩

/-- `prop:dual`(v): `κ = 3`, `P = δ_0`. -/
lemma kinf_dual_satisfiable : ∃ (κ : ℝ) (P : Measure ℝ), 1 < κ ∧ IsProbabilityMeasure P :=
  kinf_eq_normalised_satisfiable

/-- `prop:dual`(vi): `κ = 3`, `R = δ_0`, supported by `{0}`. -/
lemma normalisedKinf_finite_support_satisfiable :
    ∃ (κ : ℝ) (R : Measure ℝ), 1 < κ ∧ IsProbabilityMeasure R ∧
      ∃ S : Finset ℝ, R (↑S)ᶜ = 0 :=
  ⟨3, Measure.dirac 0, by norm_num, inferInstance, {0}, by simp⟩

/-! ### `prop:kinfty` -/

/-- `prop:kinfty`(i): `κ = 3` (and `y = 0`, `y' = 1` for the two-point law). -/
lemma largest_atom_satisfiable : ∃ κ y y' : ℝ, 1 < κ ∧ y' ≠ y :=
  ⟨3, 0, 1, by norm_num, one_ne_zero⟩

/-- `prop:kinfty`(ii): `κ = 3`, `P = δ_0`. -/
lemma kinf_le_kinfInfty_satisfiable :
    ∃ (κ : ℝ) (P : Measure ℝ), 1 < κ ∧ IsProbabilityMeasure P ∧ Integrable (fun x ↦ x ^ 4) P :=
  ⟨3, Measure.dirac 0, by norm_num, inferInstance, integrable_pow_four_dirac 0⟩

/-- `prop:kinfty`(iii): `κ = 3`. -/
lemma kinf_dirac_satisfiable : ∃ κ : ℝ, 1 < κ := ⟨3, by norm_num⟩

/-- `prop:kinfty`(iv): `κ = 3` (the only hypothesis, inside the statement). -/
lemma kinfInfty_bounds_satisfiable : ∃ κ : ℝ, 1 < κ := ⟨3, by norm_num⟩

/-! ### `prop:regularity` and `cor:largegap` -/

/-- `prop:regularity`(i): `κ = 3`, `P = Ber(1/2)`, `μ = 0`, and the constant sequences. -/
lemma kinf_lowerSemicontinuous_satisfiable :
    ∃ (κ : ℝ) (P : ProbabilityMeasure ℝ) (μ : ℝ) (Pseq : ℕ → ProbabilityMeasure ℝ)
      (μseq : ℕ → ℝ), 1 < κ ∧ Integrable (fun x ↦ x ^ 4) (P : Measure ℝ) ∧
      (∀ x : ℝ, (P : Measure ℝ) ≠ Measure.dirac x) ∧
      Filter.Tendsto Pseq Filter.atTop (nhds P) ∧ Filter.Tendsto μseq Filter.atTop (nhds μ) :=
  ⟨3, bernHalfPM, 0, fun _ ↦ bernHalfPM, fun _ ↦ 0, by norm_num, bernHalf_mem.2.1,
    bernHalf_ne_dirac, tendsto_const_nhds, tendsto_const_nhds⟩

/-- `prop:regularity`(ii): `κ = 3`, `P = Ber(1/2)`. -/
lemma kinf_continuous_level_satisfiable :
    ∃ (κ : ℝ) (P : Measure ℝ), 1 < κ ∧ IsProbabilityMeasure P ∧
      Integrable (fun x ↦ x ^ 4) P ∧ ∀ x : ℝ, P ≠ Measure.dirac x :=
  ⟨3, bernHalf, by norm_num, inferInstance, bernHalf_mem.2.1, bernHalf_ne_dirac⟩

/-- `prop:regularity`(iii): `κ = 3`, `P = Ber(1/2)` and `μ = m(P) + 1`. -/
lemma kinf_pos_satisfiable :
    ∃ (κ : ℝ) (P : Measure ℝ) (μ : ℝ), 1 < κ ∧ IsProbabilityMeasure P ∧
      Integrable (fun x ↦ x ^ 4) P ∧ (∀ x : ℝ, P ≠ Measure.dirac x) ∧ ∫ x, id x ∂P < μ :=
  ⟨3, bernHalf, (∫ x, id x ∂bernHalf) + 1, by norm_num, inferInstance, bernHalf_mem.2.1,
    bernHalf_ne_dirac, lt_add_one _⟩

/-- `cor:largegap`: `κ = 3`, `P = Ber(1/2)`, its mean and standard deviation. -/
lemma kinf_large_gap_satisfiable :
    ∃ (κ : ℝ) (P : Measure ℝ) (m σ : ℝ), 1 < κ ∧ P ∈ kurtosisLaws κ ∧ m = ∫ x, id x ∂P ∧
      σ = √(variance id P) :=
  ⟨3, bernHalf, _, _, by norm_num, bernHalf_mem, rfl, rfl⟩

/-! ### `lem:index` -/

/-- `lem:index`(i), the empirical `𝒦`: `κ = 3`, `n = 1`. -/
lemma kinf_empirical_usc_satisfiable : ∃ (κ : ℝ) (n : ℕ), 1 < κ ∧ 1 ≤ n :=
  ⟨3, 1, by norm_num, le_rfl⟩

/-- `lem:index`(i), the index and the algorithm: the arms `Bool`, `κ = 3`. -/
lemma klucbKurt_wellDefined_satisfiable :
    Finite Bool ∧ Nontrivial Bool ∧ MeasurableSingletonClass Bool ∧ ∃ κ : ℝ, 1 < κ :=
  ⟨inferInstance, inferInstance, inferInstance, 3, by norm_num⟩

/-- The history of one round that pulls `true` and receives `0`. -/
def histOne : Hist Unit Bool ℝ 1 := fun _ ↦ ((), true, 0)

lemma pullCount'_histOne : pullCount' 1 histOne true = 1 := by
  simp [pullCount', histOne]

/-- `N 𝒦_∞(3) ≤ g(1, N)` for `N = 1`: `𝒦_∞(3) < log 2 < 1 ≤ g(1, 1)`. -/
lemma histOne_threshold :
    (pullCount' 1 histOne true : ℝ) * kurtKinfInfty 3 ≤
      klucbKurtThreshold 1 (pullCount' 1 histOne true) := by
  rw [pullCount'_histOne, Nat.cast_one, one_mul]
  refine ((kurtKinfInfty_lt_log_two (by norm_num)).trans ?_).le.trans
    (klucbKurtThreshold_ge_one 1 1)
  exact Real.log_two_lt_d9.trans (by norm_num)

/-- `lem:index`(ii): `κ = 3`, the history `histOne` and the arm `true`. -/
lemma klucbKurtIndex_eq_top_satisfiable :
    ∃ (κ : ℝ) (h : Hist Unit Bool ℝ 1) (a : Bool), 1 < κ ∧ pullCount' 1 h a ≠ 0 ∧
      (pullCount' 1 h a : ℝ) * kurtKinfInfty κ ≤ klucbKurtThreshold 1 (pullCount' 1 h a) :=
  ⟨3, histOne, true, by norm_num, by rw [pullCount'_histOne]; exact one_ne_zero,
    histOne_threshold⟩

/-- `lem:index`(iii): `κ = 3`, the history `histOne` (one reward) and the arm `true`. -/
lemma klucbKurtIndex_const_rewards_satisfiable :
    ∃ (κ : ℝ) (h : Hist Unit Bool ℝ 1) (a : Bool), 1 < κ ∧ pullCount' 1 h a ≠ 0 ∧
      ∀ s s' : Fin 1, (h s).action = a → (h s').action = a → (h s).feedback = (h s').feedback :=
  ⟨3, histOne, true, by norm_num, by rw [pullCount'_histOne]; exact one_ne_zero,
    fun s s' _ _ ↦ by rw [Subsingleton.elim s s']⟩

/-! ### `lem:escape` -/

/-- `lem:escape`: `κ = 3`, `P = Ber(1/2)`, the constant sequences `P_n = P`, `c_n = 0`,
`s_n = 1`. -/
lemma escape_satisfiable :
    ∃ (κ : ℝ) (P : ProbabilityMeasure ℝ) (Pseq : ℕ → ProbabilityMeasure ℝ) (c s : ℕ → ℝ),
      1 < κ ∧ (∀ x : ℝ, (P : Measure ℝ) ≠ Measure.dirac x) ∧
        Filter.Tendsto Pseq Filter.atTop (nhds P) ∧ (∀ n, 0 < s n) ∧ BddBelow (Set.range c) :=
  ⟨3, bernHalfPM, fun _ ↦ bernHalfPM, fun _ ↦ 0, fun _ ↦ 1, by norm_num, bernHalf_ne_dirac,
    tendsto_const_nhds, fun _ ↦ one_pos, ⟨0, by rintro _ ⟨n, rfl⟩; exact le_rfl⟩⟩

end Incognita.P005
