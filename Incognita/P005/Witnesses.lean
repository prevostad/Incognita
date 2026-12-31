/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.Witnesses
public import Incognita.P005.FiniteDuality
public import Incognita.P005.Regularity
public import Incognita.P007.Kurtosis
public import Incognita.StochasticBandits.TruncatedMean
public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.KLUCBKurt
public import Incognita.StochasticBandits.KurtosisDual
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real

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
* `prop:kinfty`(iv) and `lem:expansion` have no hypothesis but `κ > 1`, inside the statement.
* The appendix lemmas on `𝒢` and `Λ`: `½ δ_{-1} + ½ δ_1 ∈ 𝒢` (with `R = Q` for `lem:weak`) and
  `λ = 0 ∈ Λ`; `lem:finite`: the one-point law `δ_0`; `lem:mixkl`: `P = Q = Q' = δ_0`, `θ = 1`;
  `lem:mixbound`: one point `y_1 = 0`.
* The concentration statements (`thm:deviation`, `cor:confseq`): the coordinates of the infinite
  product `Ber(1/2)^ℕ` (P000's `iid_coord`), `x = 0`, `ε = 1`.
* The regret statements (`thm:main`, `cor:exact`, `lem:decomp`, `lem:termA`–`lem:termC`): here
  `κ = 4`, the arms `Bool` and the Gaussian instance `gaussianExampleInst = (𝒩(1, 1), 𝒩(0, 1))`
  (arm `true` optimal, arm `false` suboptimal with gap `1`), in `𝓗_4^Bool` and in the strict class
  `(𝓗_4^<)^Bool` (kurtosis `3 < 4`); `ε = 𝒦_false / 2` with `𝒦_false = 𝒦(𝒩(0, 1), 1) ∈ (0, ∞)`
  (`kinf_pos`, `kinf_le_kinfInfty`). A learner with `IsKLUCBKurt 4` on two arms needs the
  measurable index of `lem:index`(i) (`klucbKurt_wellDefined`, open): the witnesses of the
  statements that take such a learner assume one (the hypothesis `h`), as P004's
  `ufc_lower_bound_satisfiable`; that of `lem:termC` assumes the constants of
  `thm:deviation`(ii) (`kinf_lower_deviation`, open) at `(𝒩(0, 1), 1, ε)`.
* The consequence of `cor:exact` on an unknown `κ`: the same `κ = 4` and `gaussianExampleInst`, with
  the learner `truncatedMeanLearner`, consistent over `𝓗_{κ'}^Bool` for every `κ'`: no assumption.
* The paragraph after `prop:regularity` (failure at Dirac masses): `κ = 3` and the Gaussian laws of
  the statement.
* The paragraph after `prop:dual` (weights of the optimal laws): `κ = 4`, `R = δ_0` and the
  maximiser `λ⋆ = (0, 1/12)`, for which `h_{λ⋆}(y) = (y² - 4)² / 12` has the zeros `±2`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits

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

/-- The paragraph "Failure at Dirac masses" after `prop:regularity`: `κ = 3` and
`P_n = 𝒩(0, n⁻²)` (for `n = 0`, Mathlib's `𝒩(0, 0) = δ_0`). -/
lemma kinf_lsc_fails_dirac_satisfiable :
    ∃ (κ : ℝ) (P : ℕ → ProbabilityMeasure ℝ), 3 ≤ κ ∧
      ∀ n : ℕ, 1 ≤ n → (P n : Measure ℝ) = gaussianReal 0 ((n : NNReal) ^ 2)⁻¹ :=
  ⟨3, fun n ↦ ⟨gaussianReal 0 ((n : NNReal) ^ 2)⁻¹, inferInstance⟩, le_rfl, fun _ _ ↦ rfl⟩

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

/-! ### The lemmas of the proof of `prop:dual` (`lem:G` to `lem:alllaws`, `lem:mixkl`) -/

/-- `lem:G`(a), `lem:G`(c), `lem:lsc`, `lem:lambda`, `lem:atom`, `lem:expansion`, `lem:tail`:
`κ = 3`, their only hypothesis. -/
lemma kappa_satisfiable : ∃ κ : ℝ, 1 < κ := ⟨3, by norm_num⟩

/-- `lem:G`(a). -/
lemma normalised_moments_satisfiable : ∃ κ : ℝ, 1 < κ := kappa_satisfiable

/-- `lem:G`(b): `κ = 3`, `Q = δ_0` (and any `c`). -/
lemma kurtosisLaws_iff_normalised_satisfiable :
    ∃ (κ : ℝ) (Q : Measure ℝ), 1 < κ ∧ IsProbabilityMeasure Q :=
  kinf_eq_normalised_satisfiable

/-- `lem:G`(c). -/
lemma normalised_convex_compact_satisfiable : ∃ κ : ℝ, 1 < κ := kappa_satisfiable

/-- `lem:G`(d): `κ = 3`, `P = δ_0`, `s = 1` (and any `c`). -/
lemma kinf_affine_satisfiable :
    ∃ (κ : ℝ) (P : Measure ℝ) (s : ℝ), 1 < κ ∧ IsProbabilityMeasure P ∧ 0 < s :=
  ⟨3, Measure.dirac 0, 1, by norm_num, inferInstance, one_pos⟩

/-- `lem:repr`: `κ = 3`, `P = δ_0`. -/
lemma kinf_repr_satisfiable : ∃ (κ : ℝ) (P : Measure ℝ), 1 < κ ∧ IsProbabilityMeasure P :=
  kinf_eq_normalised_satisfiable

/-- `lem:strict`(a): `κ = 3`, `P = δ_0`. -/
lemma kinf_eq_kinf_ge_satisfiable :
    ∃ (κ : ℝ) (P : Measure ℝ), 1 < κ ∧ IsProbabilityMeasure P :=
  kinf_eq_normalised_satisfiable

/-- `lem:strict`(b): `κ = 3`, `P = δ_0`. -/
lemma kinf_strict_class_satisfiable :
    ∃ (κ : ℝ) (P : Measure ℝ), 1 < κ ∧ IsProbabilityMeasure P :=
  kinf_eq_normalised_satisfiable

/-- `lem:lsc`. -/
lemma normalisedKinf_lsc_satisfiable : ∃ κ : ℝ, 1 < κ := kappa_satisfiable

/-- `lem:lambda`. -/
lemma dual_set_structure_satisfiable : ∃ κ : ℝ, 1 < κ := kappa_satisfiable

/-- `lem:weak`: `κ = 3`, `R = Q = ½ δ_{-1} + ½ δ_1 ∈ 𝒢`, so that `KL(R, Q) = 0 < ∞`, and
`λ = 0 ∈ Λ`. -/
lemma weak_duality_satisfiable :
    ∃ (κ : ℝ) (R Q : Measure ℝ) (lam : ℝ × ℝ), 1 < κ ∧ IsProbabilityMeasure R ∧
      Q ∈ normalisedKurtosisLaws κ ∧ InformationTheory.klDiv R Q < ⊤ ∧ lam ∈ kurtDualSet κ := by
  have hQ := twoPoint_mem_normalisedKurtosisLaws (κ := 3) (by norm_num)
  have := hQ.1
  refine ⟨3, _, _, 0, by norm_num, this, hQ, ?_, zero_mem_kurtDualSet 3⟩
  rw [InformationTheory.klDiv_self]
  exact ENNReal.zero_lt_top

/-- `lem:finite`: `κ = 3`, the one-point law `R = δ_0` (`k = 1`, `y_1 = 0`, `p_1 = 1`), and `Φ`
its definition. -/
lemma finite_duality_satisfiable :
    ∃ (κ : ℝ) (k : ℕ) (y : Fin k → ℝ) (p : Fin k → ℝ) (R : Measure ℝ) (Φ : ℝ × ℝ → EReal),
      1 < κ ∧ Function.Injective y ∧ (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
      R = ∑ i, ENNReal.ofReal (p i) • Measure.dirac (y i) ∧
      ∀ lam, Φ lam = ∑ i, ((p i : ℝ) : EReal) *
        (if 0 < kurtDualIntegrand κ lam (y i) then
          ((Real.log (kurtDualIntegrand κ lam (y i)) : ℝ) : EReal) else ⊥) :=
  ⟨3, 1, fun _ ↦ 0, fun _ ↦ 1, _, _, by norm_num, Function.injective_of_subsingleton _,
    fun _ ↦ one_pos, by simp, rfl, fun _ ↦ rfl⟩

/-- The paragraph "Structure of the optimal alternatives" after `prop:dual`: `κ = 4`, the one-point
law `R = δ_0`, `Φ` its definition, and `λ⋆ = (0, 1/12)`. Here `h_{λ⋆}(y) = (y² - 4)² / 12 ≥ 0`, and
`λ⋆` is a maximiser: `Φ(λ) = log (1 + 4 λ₂)`, and `h_λ(2) + h_λ(-2) = 2 - 24 λ₂ ≥ 0` for `λ ∈ Λ`. An
optimal law `Q`, quantified inside the conclusion, exists by `finite_duality`. -/
lemma optimal_law_weights_satisfiable :
    ∃ (κ : ℝ) (k : ℕ) (y : Fin k → ℝ) (p : Fin k → ℝ) (R : Measure ℝ) (Φ : ℝ × ℝ → EReal)
      (lamStar : ℝ × ℝ),
      1 < κ ∧ Function.Injective y ∧ (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧
      R = ∑ i, ENNReal.ofReal (p i) • Measure.dirac (y i) ∧
      (∀ lam, Φ lam = ∑ i, ((p i : ℝ) : EReal) *
        (if 0 < kurtDualIntegrand κ lam (y i) then
          ((Real.log (kurtDualIntegrand κ lam (y i)) : ℝ) : EReal) else ⊥)) ∧
      lamStar ∈ kurtDualSet κ ∧ IsMaxOn Φ (kurtDualSet κ) lamStar ∧
      ∃ Q ∈ normalisedKurtosisLaws κ, InformationTheory.klDiv R Q = normalisedKinf κ R := by
  have hmem : ((0, 1 / 12) : ℝ × ℝ) ∈ kurtDualSet 4 := by
    refine ⟨by norm_num, fun y ↦ ?_⟩
    simp only [kurtDualIntegrand, kurtQuartic]
    nlinarith [sq_nonneg (y ^ 2 - 4)]
  have hmax : IsMaxOn (fun lam : ℝ × ℝ ↦ ∑ _i : Fin 1, (((1 : ℝ) : ℝ) : EReal) *
      (if 0 < kurtDualIntegrand 4 lam 0 then
        ((Real.log (kurtDualIntegrand 4 lam 0) : ℝ) : EReal) else ⊥))
      (kurtDualSet 4) (0, 1 / 12) := by
    refine isMaxOn_iff.2 fun lam hlam ↦ ?_
    have h1 := hlam.2 2
    have h2 := hlam.2 (-2)
    have hle : kurtDualIntegrand 4 lam 0 ≤ kurtDualIntegrand 4 (0, 1 / 12) 0 := by
      simp only [kurtDualIntegrand, kurtQuartic] at h1 h2 ⊢
      linarith
    have hpos : 0 < kurtDualIntegrand 4 (0, 1 / 12) 0 := by
      norm_num [kurtDualIntegrand, kurtQuartic]
    simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul,
      EReal.coe_one, one_mul, ite_eq_left hpos]
    split_ifs with h
    · exact EReal.coe_le_coe_iff.2 (Real.log_le_log h hle)
    · exact bot_le
  obtain ⟨-, Q, hQ, hKL, -⟩ := (finite_duality (κ := 4) (by norm_num) (fun _ : Fin 1 ↦ (0 : ℝ))
    (Function.injective_of_subsingleton _) (fun _ ↦ 1) (fun _ ↦ one_pos) (by simp) _ rfl _
    (fun _ ↦ rfl)).2 _ hmem hmax
  exact ⟨4, 1, fun _ ↦ 0, fun _ ↦ 1, _, _, (0, 1 / 12), by norm_num,
    Function.injective_of_subsingleton _, fun _ ↦ one_pos, by simp, rfl, fun _ ↦ rfl, hmem, hmax,
    Q, hQ, hKL⟩

/-- `lem:alllaws`: `κ = 3`, `R = δ_0`. -/
lemma duality_all_laws_satisfiable :
    ∃ (κ : ℝ) (R : Measure ℝ), 1 < κ ∧ IsProbabilityMeasure R :=
  kinf_eq_normalised_satisfiable

/-- `lem:mixkl`: `P = Q = Q' = δ_0` and `θ = 1`. -/
lemma klDiv_mixture_le_satisfiable :
    ∃ (P Q Q' : Measure ℝ) (θ : ℝ), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      IsProbabilityMeasure Q' ∧ θ ∈ Set.Ioc 0 1 ∧ ENNReal.ofReal θ • Q ≤ Q' :=
  ⟨Measure.dirac 0, Measure.dirac 0, Measure.dirac 0, 1, inferInstance, inferInstance,
    inferInstance, ⟨one_pos, le_rfl⟩, by simp⟩

/-! ### The lemmas of the proof of `prop:kinfty` and of `lem:escape` -/

/-- `lem:atom`. -/
lemma atom_le_satisfiable : ∃ κ : ℝ, 1 < κ := kappa_satisfiable

/-- `lem:mixture`: `κ = 3`, `P = δ_0`. -/
lemma kinf_le_far_atom_satisfiable :
    ∃ (κ : ℝ) (P : Measure ℝ), 1 < κ ∧ IsProbabilityMeasure P ∧ Integrable (fun x ↦ x ^ 4) P :=
  kinf_le_kinfInfty_satisfiable

/-- `lem:expansion` (the only hypothesis, `κ > 1`, is inside the statement). -/
lemma kinfInfty_expansion_satisfiable : ∃ κ : ℝ, 1 < κ := kappa_satisfiable

/-- `lem:tail`. -/
lemma normalisedKinf_tail_satisfiable : ∃ κ : ℝ, 1 < κ := kappa_satisfiable

/-! ### `thm:deviation`, `cor:confseq` and `lem:mixbound` -/

/-- `lem:mixbound`: `κ = 3`, `n = 1`, `y_1 = 0`. -/
lemma mixture_dual_set_satisfiable :
    ∃ (κ : ℝ) (n : ℕ) (y : Fin n → ℝ) (M : ℝ × ℝ → ℝ), 1 < κ ∧ 1 ≤ n ∧
      ∀ lam, M lam = ∏ i, kurtDualIntegrand κ lam (y i) :=
  ⟨3, 1, fun _ ↦ 0, _, by norm_num, le_rfl, fun _ ↦ rfl⟩

/-- `thm:deviation`(i): `κ = 3`, `P = Ber(1/2)`, and the coordinates of `Ber(1/2)^ℕ`. -/
lemma kinf_upper_deviation_satisfiable :
    ∃ (κ : ℝ) (Pr : Measure (ℕ → ℝ)) (P : Measure ℝ) (X : ℕ → (ℕ → ℝ) → ℝ),
      1 < κ ∧ IsProbabilityMeasure Pr ∧ P ∈ kurtosisLaws κ ∧ (∀ n, HasLaw (X n) P Pr) ∧
      iIndepFun X Pr :=
  ⟨3, _, _, _, by norm_num, inferInstance, bernHalf_mem, (P000.iid_coord bernHalf).2,
    (P000.iid_coord bernHalf).1⟩

/-- `thm:deviation`, measurability of the events: the data of `thm:deviation`(i), whose `X n` are
the coordinates of `ℕ → ℝ`, hence measurable (and `x = 0`, `μ = 0`, `ε = δ = 1`, `n = 1` for the
variables quantified inside the conclusion). -/
lemma deviation_measurableSet_satisfiable :
    ∃ (κ : ℝ) (Pr : Measure (ℕ → ℝ)) (P : Measure ℝ) (X : ℕ → (ℕ → ℝ) → ℝ),
      1 < κ ∧ IsProbabilityMeasure Pr ∧ P ∈ kurtosisLaws κ ∧ (∀ n, Measurable (X n)) ∧
      (∀ n, HasLaw (X n) P Pr) ∧ iIndepFun X Pr :=
  ⟨3, _, _, _, by norm_num, inferInstance, bernHalf_mem, measurable_pi_apply,
    (P000.iid_coord bernHalf).2, (P000.iid_coord bernHalf).1⟩

/-- `thm:deviation`(ii): `κ = 3`, `P = Ber(1/2)`, `ε = 1` (the sample is quantified inside the
conclusion; `kinf_upper_deviation_satisfiable` gives one). -/
lemma kinf_lower_deviation_satisfiable :
    ∃ (κ : ℝ) (P : Measure ℝ) (ε : ℝ), 1 < κ ∧ P ∈ kurtosisLaws κ ∧ 0 < ε :=
  ⟨3, bernHalf, 1, by norm_num, bernHalf_mem, one_pos⟩

/-- `cor:confseq`: the data of `thm:deviation`(i) and `x = 0`. -/
lemma confidence_sequence_satisfiable :
    ∃ (κ : ℝ) (Pr : Measure (ℕ → ℝ)) (P : Measure ℝ) (X : ℕ → (ℕ → ℝ) → ℝ) (x : ℝ),
      1 < κ ∧ IsProbabilityMeasure Pr ∧ P ∈ kurtosisLaws κ ∧ (∀ n, HasLaw (X n) P Pr) ∧
      iIndepFun X Pr ∧ 0 ≤ x :=
  ⟨3, _, _, _, 0, by norm_num, inferInstance, bernHalf_mem, (P000.iid_coord bernHalf).2,
    (P000.iid_coord bernHalf).1, le_rfl⟩

/-! ### `thm:main`, `cor:exact`, `lem:decomp` and `lem:termA`–`lem:termC` -/

/-- `𝒩(μ₀, 1)` is in the strict class `𝓗_4^<`: its kurtosis is `3 < 4`. -/
lemma gaussianReal_mem_strict (μ₀ : ℝ) :
    gaussianReal μ₀ 1 ∈ {Q ∈ kurtosisLaws 4 | kurtosis Q < 4} := by
  refine ⟨((P007.kurtosisLaws_witnesses (by norm_num : (1 : ℝ) < 4)).2 μ₀ 1 one_pos).2
    (by norm_num), ?_⟩
  rw [(P007.kurtosis_gaussianReal μ₀ one_pos).2]
  norm_num

lemma gaussianExampleInst_mem_strict : gaussianExampleInst ∈
    productClass (fun _ : Bool ↦ {Q ∈ kurtosisLaws 4 | kurtosis Q < 4}) := fun b ↦ by
  rw [LMLExplore.Bandits.gaussianBandit_apply]
  exact gaussianReal_mem_strict _

lemma gaussianExampleInst_mem :
    gaussianExampleInst ∈ productClass (fun _ : Bool ↦ kurtosisLaws 4) :=
  fun b ↦ (gaussianExampleInst_mem_strict b).1

lemma gaussianExampleInst_false : gaussianExampleInst false = gaussianReal 0 1 := by
  simp

lemma bestMean_gaussianExampleInst : (⨆ b, ∫ x, id x ∂(gaussianExampleInst b)) = 1 := by
  simp only [LMLExplore.Bandits.integral_id_gaussianBandit, iSup_bool_real]
  norm_num

/-- `𝒦_false = 𝒦(𝒩(0, 1), 1)` is positive and finite (`kinf_pos`, `kinf_le_kinfInfty`). -/
lemma kinf_gaussian_toReal_pos :
    0 < (LMLExplore.Bandits.dInf (kurtosisLaws 4) (gaussianReal 0 1) 1).toReal := by
  have hmem := (gaussianReal_mem_strict 0).1
  refine ENNReal.toReal_pos (kinf_pos (by norm_num) _ hmem.2.1
    (fun x h ↦ dirac_not_mem_kurtosisLaws 4 x (h ▸ hmem)) ?_).ne' ?_
  · simp
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (kinf_le_kinfInfty (by norm_num) _ hmem.2.1 1)

/-- `𝒦_false`, through `toReal`, for the instance `gaussianExampleInst`. -/
lemma kinf_gaussianExampleInst_false :
    (LMLExplore.Bandits.dInf (kurtosisLaws 4) (gaussianExampleInst false)
      (⨆ b, ∫ x, id x ∂(gaussianExampleInst b))).toReal =
    (LMLExplore.Bandits.dInf (kurtosisLaws 4) (gaussianReal 0 1) 1).toReal := by
  rw [gaussianExampleInst_false, bestMean_gaussianExampleInst]

/-- `thm:main`(i): `κ = 4`, `P = 𝒩(0, 1)`, `m = 1`, `ε = 𝒦(𝒩(0, 1), 1)/2`; inside the conclusion,
the arms `Bool`, `gaussianExampleInst`, its arm `false`, and a learner with `IsKLUCBKurt 4`
(assumed, `h`). -/
lemma klucbKurt_pullCount_le_satisfiable
    (h : ∃ alg : Algorithm Unit Bool ℝ, IsKLUCBKurt 4 alg) :
    ∃ (κ : ℝ) (P : Measure ℝ) (m ε : ℝ), 1 < κ ∧ P ∈ kurtosisLaws κ ∧ ∫ x, id x ∂P < m ∧
      0 < ε ∧ ε < (LMLExplore.Bandits.dInf (kurtosisLaws κ) P m).toReal ∧
      ∃ (ν : Kernel Bool ℝ) (a : Bool) (alg : Algorithm Unit Bool ℝ), IsMarkovKernel ν ∧
        ν ∈ productClass (fun _ : Bool ↦ kurtosisLaws κ) ∧ ν a = P ∧
        (⨆ b, ∫ x, id x ∂(ν b)) = m ∧ IsKLUCBKurt κ alg := by
  obtain ⟨alg, halg⟩ := h
  have hK := kinf_gaussian_toReal_pos
  exact ⟨4, gaussianReal 0 1, 1, _, by norm_num, (gaussianReal_mem_strict 0).1, by simp,
    half_pos hK, half_lt_self hK, gaussianExampleInst, false, alg, inferInstance,
    gaussianExampleInst_mem, gaussianExampleInst_false, bestMean_gaussianExampleInst, halg⟩

/-- `thm:main`(ii): `κ = 4`, `gaussianExampleInst`, its arm `false`, and a learner with
`IsKLUCBKurt 4` (assumed, `h`). -/
lemma klucbKurt_limsup_satisfiable (h : ∃ alg : Algorithm Unit Bool ℝ, IsKLUCBKurt 4 alg) :
    ∃ (κ : ℝ) (ν : Kernel Bool ℝ) (a : Bool) (alg : Algorithm Unit Bool ℝ), 1 < κ ∧
      IsMarkovKernel ν ∧ ν ∈ productClass (fun _ : Bool ↦ kurtosisLaws κ) ∧ 0 < gap ν a ∧
      IsKLUCBKurt κ alg := by
  obtain ⟨alg, halg⟩ := h
  exact ⟨4, gaussianExampleInst, false, alg, by norm_num, inferInstance, gaussianExampleInst_mem,
    by rw [gap_gaussianExampleInst_false]; norm_num, halg⟩

/-- `cor:exact`(i): `κ = 4` and `gaussianExampleInst`, with its suboptimal arm `false` (the
consistent learners are quantified inside the conclusion). -/
lemma cstar_lower_bound_satisfiable :
    ∃ (κ : ℝ) (ν : Kernel Bool ℝ), 1 < κ ∧ IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ kurtosisLaws κ) ∧ ∃ a, 0 < gap ν a :=
  ⟨4, gaussianExampleInst, by norm_num, inferInstance, gaussianExampleInst_mem, false,
    by rw [gap_gaussianExampleInst_false]; norm_num⟩

/-- `cor:exact`(ii): `κ = 4`, `gaussianExampleInst` (arm `false` suboptimal), and a learner with
`IsKLUCBKurt 4` (assumed, `h`). -/
lemma klucbKurt_tendsto_regret_satisfiable
    (h : ∃ alg : Algorithm Unit Bool ℝ, IsKLUCBKurt 4 alg) :
    ∃ (κ : ℝ) (ν : Kernel Bool ℝ) (alg : Algorithm Unit Bool ℝ), 1 < κ ∧ IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ kurtosisLaws κ) ∧ (∃ a, 0 < gap ν a) ∧
      IsKLUCBKurt κ alg := by
  obtain ⟨κ, ν, a, alg, hκ, hν, hmem, ha, halg⟩ := klucbKurt_limsup_satisfiable h
  exact ⟨κ, ν, alg, hκ, hν, hmem, ⟨a, ha⟩, halg⟩

/-- `cor:exact`(iii): `κ = 4`, `gaussianExampleInst` and its arm `false`. -/
lemma cstar_term_ge_satisfiable :
    ∃ (κ : ℝ) (ν : Kernel Bool ℝ) (a : Bool), 1 < κ ∧ IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ kurtosisLaws κ) ∧ 0 < gap ν a :=
  ⟨4, gaussianExampleInst, false, by norm_num, inferInstance, gaussianExampleInst_mem,
    by rw [gap_gaussianExampleInst_false]; norm_num⟩

/-- Consequence of `cor:exact`, "Why `κ` must be known": `κ = 4`, `gaussianExampleInst` (arm `false`
suboptimal), and `truncatedMeanLearner`, which is consistent over `𝓗_{κ'}^Bool` for every `κ'`
(`isConsistent_truncatedMeanLearner_kurtosisLaws`). -/
lemma unknown_kurtosis_regret_satisfiable :
    ∃ (κ : ℝ) (ν : Kernel Bool ℝ) (alg : Algorithm Unit Bool ℝ), 1 < κ ∧ IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ kurtosisLaws κ) ∧ (∃ a, 0 < gap ν a) ∧
      ∀ κ' : ℝ, 1 < κ' →
        LMLExplore.Bandits.IsConsistent alg (productClass (fun _ : Bool ↦ kurtosisLaws κ')) :=
  ⟨4, gaussianExampleInst, truncatedMeanLearner, by norm_num, inferInstance,
    gaussianExampleInst_mem, ⟨false, by rw [gap_gaussianExampleInst_false]; norm_num⟩,
    fun κ' _ ↦ isConsistent_truncatedMeanLearner_kurtosisLaws κ'⟩

/-- `cor:exact`(iv), item (i): `κ = 4` and `gaussianExampleInst ∈ (𝓗_4^<)^Bool`, with its
suboptimal arm `false`. -/
lemma strict_class_lower_bound_satisfiable :
    ∃ (κ : ℝ) (ν : Kernel Bool ℝ), 1 < κ ∧ IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ {Q ∈ kurtosisLaws κ | kurtosis Q < κ}) ∧
      ∃ a, 0 < gap ν a :=
  ⟨4, gaussianExampleInst, by norm_num, inferInstance, gaussianExampleInst_mem_strict, false,
    by rw [gap_gaussianExampleInst_false]; norm_num⟩

/-- `cor:exact`(iv), item (ii): `κ = 4`, `gaussianExampleInst ∈ (𝓗_4^<)^Bool` (arm `false`
suboptimal), and a learner with `IsKLUCBKurt 4` (assumed, `h`). -/
lemma klucbKurt_strict_class_satisfiable
    (h : ∃ alg : Algorithm Unit Bool ℝ, IsKLUCBKurt 4 alg) :
    ∃ (κ : ℝ) (ν : Kernel Bool ℝ) (alg : Algorithm Unit Bool ℝ), 1 < κ ∧ IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ {Q ∈ kurtosisLaws κ | kurtosis Q < κ}) ∧
      (∃ a, 0 < gap ν a) ∧ IsKLUCBKurt κ alg := by
  obtain ⟨alg, halg⟩ := h
  exact ⟨4, gaussianExampleInst, alg, by norm_num, inferInstance, gaussianExampleInst_mem_strict,
    ⟨false, by rw [gap_gaussianExampleInst_false]; norm_num⟩, halg⟩

/-- `lem:decomp`: `κ = 4`, `gaussianExampleInst`, `a = false`, `a⋆ = true`, `δ = 1`, `T = 3`, and
a learner with `IsKLUCBKurt 4` (assumed, `h`). -/
lemma klucbKurt_decomp_satisfiable (h : ∃ alg : Algorithm Unit Bool ℝ, IsKLUCBKurt 4 alg) :
    ∃ (κ : ℝ) (ν : Kernel Bool ℝ) (a aStar : Bool) (δ : ℝ) (T : ℕ)
      (alg : Algorithm Unit Bool ℝ), 1 < κ ∧ IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ kurtosisLaws κ) ∧ 0 < gap ν a ∧ gap ν aStar = 0 ∧
      0 < δ ∧ 3 ≤ T ∧ IsKLUCBKurt κ alg := by
  obtain ⟨alg, halg⟩ := h
  exact ⟨4, gaussianExampleInst, false, true, 1, 3, alg, by norm_num, inferInstance,
    gaussianExampleInst_mem, by rw [gap_gaussianExampleInst_false]; norm_num,
    gap_gaussianExampleInst_true, one_pos, le_rfl, halg⟩

/-- `lem:termA`: `κ = 4`, `gaussianExampleInst`, `a⋆ = true`, `T = 3`, and a learner with
`IsKLUCBKurt 4` (assumed, `h`). -/
lemma klucbKurt_termA_satisfiable (h : ∃ alg : Algorithm Unit Bool ℝ, IsKLUCBKurt 4 alg) :
    ∃ (κ : ℝ) (ν : Kernel Bool ℝ) (aStar : Bool) (T : ℕ) (alg : Algorithm Unit Bool ℝ),
      1 < κ ∧ IsMarkovKernel ν ∧ ν ∈ productClass (fun _ : Bool ↦ kurtosisLaws κ) ∧
      gap ν aStar = 0 ∧ 3 ≤ T ∧ IsKLUCBKurt κ alg := by
  obtain ⟨alg, halg⟩ := h
  exact ⟨4, gaussianExampleInst, true, 3, alg, by norm_num, inferInstance,
    gaussianExampleInst_mem, gap_gaussianExampleInst_true, le_rfl, halg⟩

/-- `lem:termB`: `κ = 4`, `gaussianExampleInst`, its arm `false` and `ε = 𝒦_false / 2`. -/
lemma klucbKurt_termB_satisfiable :
    ∃ (κ : ℝ) (ν : Kernel Bool ℝ) (a : Bool) (ε : ℝ), 1 < κ ∧ IsMarkovKernel ν ∧
      ν ∈ productClass (fun _ : Bool ↦ kurtosisLaws κ) ∧ 0 < gap ν a ∧ 0 < ε ∧
      ε < (LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a) (⨆ b, ∫ x, id x ∂(ν b))).toReal := by
  have hK := kinf_gaussian_toReal_pos
  refine ⟨4, gaussianExampleInst, false, _, by norm_num, inferInstance, gaussianExampleInst_mem,
    by rw [gap_gaussianExampleInst_false]; norm_num, half_pos hK, ?_⟩
  rw [kinf_gaussianExampleInst_false]
  exact half_lt_self hK

/-- `lem:termC`: the data of `lem:termB` (`κ = 4`, `gaussianExampleInst`, `a = false`,
`ε = 𝒦_false / 2`), and constants `(δ, J, η)` of `thm:deviation`(ii) at `(𝒩(0, 1), 1, ε)`: assumed
(`h`, the conclusion of `kinf_lower_deviation` at this point, in the universe of `Bool`). -/
lemma klucbKurt_termC_satisfiable
    (h : ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, ∃ η : ℝ, 0 < η ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (X : ℕ → Ω → ℝ), (∀ n, HasLaw (X n) (gaussianExampleInst false) Pr) → iIndepFun X Pr →
        ∀ n : ℕ, 1 ≤ n →
          Pr {ω | LMLExplore.Bandits.dInf (kurtosisLaws 4)
              ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X l ω))
              ((⨆ b, ∫ x, id x ∂(gaussianExampleInst b)) - δ) +
                ENNReal.ofReal ((LMLExplore.Bandits.dInf (kurtosisLaws 4)
                  (gaussianExampleInst false)
                  (⨆ b, ∫ x, id x ∂(gaussianExampleInst b))).toReal / 2) ≤
            LMLExplore.Bandits.dInf (kurtosisLaws 4) (gaussianExampleInst false)
              (⨆ b, ∫ x, id x ∂(gaussianExampleInst b))} ≤
          ENNReal.ofReal (2 * J * Real.exp (-(2 * n * η ^ 2)))) :
    ∃ (κ : ℝ) (ν : Kernel Bool ℝ) (a : Bool) (ε δ : ℝ) (J : ℕ) (η : ℝ), 1 < κ ∧
      IsMarkovKernel ν ∧ ν ∈ productClass (fun _ : Bool ↦ kurtosisLaws κ) ∧ 0 < gap ν a ∧
      0 < ε ∧
      ε < (LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a) (⨆ b, ∫ x, id x ∂(ν b))).toReal ∧
      0 < δ ∧ 0 < η ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (X : ℕ → Ω → ℝ), (∀ n, HasLaw (X n) (ν a) Pr) → iIndepFun X Pr →
        ∀ n : ℕ, 1 ≤ n →
          Pr {ω | LMLExplore.Bandits.dInf (kurtosisLaws κ)
              ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X l ω))
              ((⨆ b, ∫ x, id x ∂(ν b)) - δ) + ENNReal.ofReal ε ≤
            LMLExplore.Bandits.dInf (kurtosisLaws κ) (ν a) (⨆ b, ∫ x, id x ∂(ν b))} ≤
          ENNReal.ofReal (2 * J * Real.exp (-(2 * n * η ^ 2))) := by
  obtain ⟨δ, hδ, J, η, hη, hdev⟩ := h
  have hK := kinf_gaussian_toReal_pos
  rw [← kinf_gaussianExampleInst_false] at hK
  exact ⟨4, gaussianExampleInst, false, _, δ, J, η, by norm_num, inferInstance,
    gaussianExampleInst_mem, by rw [gap_gaussianExampleInst_false]; norm_num, half_pos hK,
    half_lt_self hK, hδ, hη, hdev⟩

end Incognita.P005
