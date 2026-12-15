/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.IMED
public import Incognita.StochasticBandits.Models

/-! # The information function of the bounded-kurtosis class: normalised class and dual set

The objects of [INC-P005, Definitions `def:normalised`, `def:dualset` and `def:kinfty`] that
describe `𝒦(P, μ) = 𝒦_inf(P, μ; 𝓗_κ)`, LMLExplore's `dInf (kurtosisLaws κ) P μ`. Conventions of the
roadmap StochasticBandits: a law is a `Measure ℝ` (a probability measure in every class), its mean
is the Bochner integral, and the divergence is Mathlib's `InformationTheory.klDiv`, in `ℝ≥0∞`.
The class `𝓗_κ` and the kurtosis are reused (`kurtosisLaws`, `kurtosis`, `Models.lean`). The
normalising map `τ_{c,s}` is not a definition: `τ_{c,s} P` is written `P.map (fun x ↦ (x - c) / s)`
where it is used.

## Main definitions

* `kurtQuartic κ y`: the quartic `φ_κ(y) = y⁴ - 2 κ y² + κ` of the constraint.
* `normalisedKurtosisLaws κ`: the normalised class `𝒢 = {Q : ∫ y⁴ dQ < ∞, ∫ y dQ = 0,
  ∫ φ_κ dQ ≤ 0}`.
* `normalisedKinf κ R`: its information function `𝒦_𝒢(R) = inf_{Q ∈ 𝒢} KL(R, Q)`, in `ℝ≥0∞`.
* `kurtDualIntegrand κ λ y`: the dual integrand `h_λ(y) = 1 + λ₁ y + λ₂ φ_κ(y)`, `λ ∈ ℝ × ℝ`.
* `kurtDualSet κ`: the dual set `Λ = {λ : λ₂ ≥ 0, h_λ ≥ 0 on ℝ}`.
* `kurtDualHalfWidth κ λ₂`: the half-width `L(λ₂) = inf_{y > 0} (1 + λ₂ φ_κ(y)) / y`.
* `kurtDualObjective κ R λ`: `E_R log h_λ(Y) ∈ [-∞, ∞)`, in `EReal` (`log 0 = -∞`).
* `kurtLargestAtom κ`: the largest atom `q_κ = (1 + √((κ - 1)/(κ + 3))) / 2`.
* `kurtKinfInfty κ`: the value at infinity `𝒦_∞(κ) = log (1 / q_κ)`.

## Main statements (the optional checks of AGENTS.md §6.4)

* `kurtQuartic_eq` (known case: the two forms of `φ_κ` in the paper).
* `twoPoint_mem_normalisedKurtosisLaws` (witness: `½ δ_{-1} + ½ δ_1 ∈ 𝒢` for `κ ≥ 1`);
  `dirac_zero_not_mem_normalisedKurtosisLaws` (exclusion: `δ_0 ∉ 𝒢` for `κ > 0`).
* `normalisedKinf_eq_zero_of_mem` (known case: `𝒦_𝒢(R) = 0` for `R ∈ 𝒢`).
* Relations to the library: `normalisedKinf_eq_dInf` (`𝒦_𝒢 = dInf 𝒢 · m` for `m < 0`),
  `normalisedKurtosisLaws_subset_kurtosisLaws` (`𝒢 ⊆ 𝓗_κ` for `κ > 0`),
  `kurtDualObjective_snd_eq_zero` (at `λ₂ = 0`, P004's `dualObjective`).
* `kurtDualHalfWidth_zero` (known case: `L(0) = 0`).
* `zero_mem_kurtDualSet` (witness); `not_mem_kurtDualSet_one_zero` (exclusion: `(1, 0) ∉ Λ`).
* `kurtDualObjective_zero` (known case: `E_R log h_0 = 0`).
* `kurtLargestAtom_mem_Ioo`, `kurtLargestAtom_mul_one_sub` (known cases: `q_κ ∈ (1/2, 1)` and
  `q_κ (1 - q_κ) = 1/(κ + 3)`, the remark after `def:kinfty`); `kurtKinfInfty_pos`,
  `kurtKinfInfty_lt_log_two` (known case: `0 < 𝒦_∞(κ) < log 2`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace Incognita.StochasticBandits

/-! ### The normalised class -/

/-- The **quartic of the kurtosis constraint** [INC-P005, Definition `def:normalised`]:
`φ_κ(y) = y⁴ - 2 κ y² + κ = (y² - κ)² - κ (κ - 1)`. For `Y` of mean `0` and variance `1`,
`E φ_κ(Y) = E Y⁴ - κ`, so `E φ_κ(Y) ≤ 0` says that the kurtosis is at most `κ`. -/
def kurtQuartic (κ y : ℝ) : ℝ :=
  y ^ 4 - 2 * κ * y ^ 2 + κ

/-- **Known case**: the two forms of `φ_κ` in [INC-P005, Definition `def:normalised`]. -/
lemma kurtQuartic_eq (κ y : ℝ) : kurtQuartic κ y = (y ^ 2 - κ) ^ 2 - κ * (κ - 1) := by
  unfold kurtQuartic
  ring

/-- The **normalised class** `𝒢` [INC-P005, Definition `def:normalised`]: the probability measures
`Q` on `ℝ` with a finite fourth moment, mean `0` and `∫ φ_κ dQ ≤ 0`. The fourth moment is
`Integrable (fun y ↦ y ^ 4) Q`, as in `kurtosisLaws`; the mean and `∫ φ_κ dQ` are Bochner
integrals, which are the paper's integrals under this condition (`|y| ≤ 1 + y⁴` and `φ_κ` is a
polynomial of degree `4`). The paper takes `κ > 1`; the definition is stated for every real `κ`. -/
def normalisedKurtosisLaws (κ : ℝ) : Set (Measure ℝ) :=
  {Q | IsProbabilityMeasure Q ∧ Integrable (fun y ↦ y ^ 4) Q ∧ ∫ y, y ∂Q = 0 ∧
    ∫ y, kurtQuartic κ y ∂Q ≤ 0}

/-- The **information function of the normalised class** [INC-P005, Definition `def:normalised`]:
`𝒦_𝒢(R) = inf_{Q ∈ 𝒢} KL(R, Q)`, in `ℝ≥0∞` (`inf ∅ = ∞`), with Mathlib's `klDiv`, as LMLExplore's
`dInf`. -/
noncomputable def normalisedKinf (κ : ℝ) (R : Measure ℝ) : ℝ≥0∞ :=
  ⨅ Q ∈ normalisedKurtosisLaws κ, InformationTheory.klDiv R Q

/-- **Witness**: for `κ ≥ 1`, the symmetric two-point law `½ δ_{-1} + ½ δ_1` lies in `𝒢`: its mean
is `0` and `∫ φ_κ = 1 - κ ≤ 0`. -/
lemma twoPoint_mem_normalisedKurtosisLaws {κ : ℝ} (hκ : 1 ≤ κ) :
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 ∈
      normalisedKurtosisLaws κ := by
  have hprob : IsProbabilityMeasure
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1) := by
    constructor
    simp [ENNReal.inv_two_add_inv_two]
  have hi : ∀ (x : ℝ) (f : ℝ → ℝ), Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac x) :=
    fun x f ↦ (integrable_dirac (by simp)).smul_measure (by simp)
  refine ⟨hprob, (hi _ _).add_measure (hi _ _), ?_, ?_⟩
  · rw [integral_add_measure (hi _ _) (hi _ _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    norm_num
  · rw [integral_add_measure (hi _ _) (hi _ _), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [kurtQuartic, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    nlinarith

/-- **Exclusion**: for `κ > 0`, `δ_0 ∉ 𝒢`, since `∫ φ_κ dδ_0 = κ > 0`. -/
lemma dirac_zero_not_mem_normalisedKurtosisLaws {κ : ℝ} (hκ : 0 < κ) :
    Measure.dirac (0 : ℝ) ∉ normalisedKurtosisLaws κ := by
  rintro ⟨-, -, -, h⟩
  rw [integral_dirac] at h
  simp only [kurtQuartic] at h
  linarith

/-- **Known case**: `𝒦_𝒢(R) = 0` for every `R ∈ 𝒢` (take `Q = R`). -/
lemma normalisedKinf_eq_zero_of_mem {κ : ℝ} {R : Measure ℝ} (hR : R ∈ normalisedKurtosisLaws κ) :
    normalisedKinf κ R = 0 := by
  have := hR.1
  refine le_antisymm ?_ bot_le
  exact (biInf_le _ hR).trans_eq (InformationTheory.klDiv_self R)

/-- **Relation to LMLExplore's `dInf`**: every law of `𝒢` has mean `0`, so for `m < 0` the mean
constraint `m < Q[id]` of `dInf` holds on all of `𝒢`, and `𝒦_𝒢(R) = dInf 𝒢 R m`. -/
lemma normalisedKinf_eq_dInf (κ : ℝ) (R : Measure ℝ) {m : ℝ} (hm : m < 0) :
    normalisedKinf κ R = LMLExplore.Bandits.dInf (normalisedKurtosisLaws κ) R m := by
  have hset : {Q ∈ normalisedKurtosisLaws κ | m < Q[id]} = normalisedKurtosisLaws κ := by
    refine Set.sep_eq_self_iff_mem_true.mpr fun Q hQ ↦ ?_
    have h0 : ∫ y, id y ∂Q = 0 := hQ.2.2.1
    rw [h0]
    exact hm
  rw [LMLExplore.Bandits.dInf_def, hset]
  rfl

/-- **Relation to `kurtosisLaws`**: for `κ > 0`, `𝒢 ⊆ 𝓗_κ` (part of [INC-P005, Proposition
`prop:dual`(ii)]). With `m₂ = ∫ y² dQ` and `m₄ = ∫ y⁴ dQ`, `∫ φ_κ dQ ≤ 0` reads
`m₄ ≤ 2 κ m₂ - κ`; hence `2 κ m₂ ≥ κ > 0`, so the variance `m₂` is positive, and
`m₄ ≤ κ m₂² - κ (m₂ - 1)² ≤ κ m₂²`. -/
lemma normalisedKurtosisLaws_subset_kurtosisLaws {κ : ℝ} (hκ : 0 < κ) :
    normalisedKurtosisLaws κ ⊆ kurtosisLaws κ := by
  rintro Q ⟨hprob, h4, h1, hφ⟩
  have h2 : Integrable (fun y ↦ y ^ 2) Q := by
    refine Integrable.mono' ((integrable_const 1).add h4) (by fun_prop) (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
    nlinarith [sq_nonneg (y ^ 2 - 1)]
  have hmean : ∫ y, id y ∂Q = 0 := h1
  have hv : variance id Q = ∫ y, y ^ 2 ∂Q := by
    rw [variance_eq_integral measurable_id.aemeasurable, hmean]
    simp
  have hc4 : centralMoment id 4 Q = ∫ y, y ^ 4 ∂Q := by
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, h1, sub_zero]
  have hφ' : ∫ y, kurtQuartic κ y ∂Q = ∫ y, y ^ 4 ∂Q - 2 * κ * ∫ y, y ^ 2 ∂Q + κ := by
    have h42 : Integrable (fun y ↦ y ^ 4 - 2 * κ * y ^ 2) Q := h4.sub (h2.const_mul _)
    simp only [kurtQuartic]
    rw [integral_add h42 (integrable_const _), integral_sub h4 (h2.const_mul _),
      integral_const_mul]
    simp
  have h4nn : 0 ≤ ∫ y, y ^ 4 ∂Q := integral_nonneg fun y ↦ by positivity
  rw [hφ'] at hφ
  have hm2 : 0 < ∫ y, y ^ 2 ∂Q := by nlinarith
  refine ⟨hprob, h4, hv ▸ hm2, ?_⟩
  rw [kurtosis, hc4, hv, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hκ.le (sq_nonneg (∫ y, y ^ 2 ∂Q - 1))]

/-! ### The dual set -/

/-- The **dual integrand** [INC-P005, Definition `def:dualset`]: `h_λ(y) = 1 + λ₁ y + λ₂ φ_κ(y)`
for `λ = (λ₁, λ₂) ∈ ℝ × ℝ`; it is affine in `λ`. -/
def kurtDualIntegrand (κ : ℝ) (lam : ℝ × ℝ) (y : ℝ) : ℝ :=
  1 + lam.1 * y + lam.2 * kurtQuartic κ y

/-- The **dual set** [INC-P005, Definition `def:dualset`]: `Λ = {λ ∈ ℝ × [0, ∞) : h_λ(y) ≥ 0 for
every y ∈ ℝ}`. -/
def kurtDualSet (κ : ℝ) : Set (ℝ × ℝ) :=
  {lam | 0 ≤ lam.2 ∧ ∀ y, 0 ≤ kurtDualIntegrand κ lam y}

/-- The **half-width of the dual set** [INC-P005, Definition `def:dualset`]:
`L(λ₂) = inf_{y > 0} (1 + λ₂ φ_κ(y)) / y`, the infimum in `ℝ` over the subtype `Set.Ioi 0`. The
paper uses it for `λ₂ ≥ 0`, where the function is bounded below on `(0, ∞)` (it tends to `+∞` at
`0⁺` and at `∞` when `λ₂ > 0`, and it is positive when `λ₂ = 0`), so that the infimum is the
paper's; for `λ₂ < 0` the value is a junk value. -/
noncomputable def kurtDualHalfWidth (κ lam₂ : ℝ) : ℝ :=
  ⨅ y : Set.Ioi (0 : ℝ), (1 + lam₂ * kurtQuartic κ y) / y

/-- **Known case**: `L(0) = inf_{y > 0} 1/y = 0`, the half-width of `Λ` at `λ₂ = 0`, where
`Λ ∩ {λ₂ = 0} = {(0, 0)}`. -/
lemma kurtDualHalfWidth_zero (κ : ℝ) : kurtDualHalfWidth κ 0 = 0 := by
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  unfold kurtDualHalfWidth
  simp only [zero_mul, add_zero]
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (le_ciInf fun y ↦ (one_div_pos.mpr y.property).le)
  have hb : BddBelow (Set.range fun y : Set.Ioi (0 : ℝ) ↦ 1 / (y : ℝ)) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact (one_div_pos.mpr y.property).le⟩
  refine (ciInf_le hb ⟨2 / ε, div_pos two_pos hε⟩).trans_lt ?_
  rw [one_div_div, zero_add]
  linarith

/-- **Witness**: `(0, 0) ∈ Λ` (`h_0 = 1`). -/
lemma zero_mem_kurtDualSet (κ : ℝ) : (0 : ℝ × ℝ) ∈ kurtDualSet κ :=
  ⟨le_rfl, fun y ↦ by simp [kurtDualIntegrand]⟩

/-- **Exclusion**: `(1, 0) ∉ Λ`, since `h_{(1,0)}(-2) = -1 < 0`. -/
lemma not_mem_kurtDualSet_one_zero (κ : ℝ) : ((1, 0) : ℝ × ℝ) ∉ kurtDualSet κ := by
  rintro ⟨-, h⟩
  have := h (-2)
  simp only [kurtDualIntegrand] at this
  norm_num at this

/-- The **dual objective** `E_R log h_λ(Y)` of [INC-P005, Proposition `prop:dual`(iv)], with values
in `[-∞, ∞)` when the positive part is integrable: the lower integral of the positive part of
`log h_λ` minus the lower integral of its negative part, in `EReal`, the logarithm of a nonpositive
number counting as `-∞` (the paper's `log 0 = -∞`; for `λ ∈ Λ`, `h_λ ≥ 0`). When both parts are
infinite, `EReal`'s `⊤ - ⊤ = ⊥`; the paper uses the objective only where the positive part is
integrable, or where `λ ∈ int Λ`, where the negative part is integrable. -/
noncomputable def kurtDualObjective (κ : ℝ) (R : Measure ℝ) (lam : ℝ × ℝ) : EReal :=
  ((∫⁻ y, ENNReal.ofReal (Real.log (kurtDualIntegrand κ lam y)) ∂R : ℝ≥0∞) : EReal) -
    ((∫⁻ y, (if kurtDualIntegrand κ lam y ≤ 0 then ∞ else
      ENNReal.ofReal (-Real.log (kurtDualIntegrand κ lam y))) ∂R : ℝ≥0∞) : EReal)

/-- **Known case**: `E_R log h_0(Y) = E_R log 1 = 0`. -/
lemma kurtDualObjective_zero (κ : ℝ) (R : Measure ℝ) : kurtDualObjective κ R 0 = 0 := by
  simp [kurtDualObjective, kurtDualIntegrand]

/-- **Relation to P004's `dualObjective`**: at `λ₂ = 0`,
`h_{(λ₁, 0)}(y) = 1 + λ₁ y = 1 - (-λ₁)(y - 0)`, so the objective is the dual function `L` of
[INC-P004, Definition `def:rate`] at mean `0` and `λ = -λ₁`. -/
lemma kurtDualObjective_snd_eq_zero (κ : ℝ) (R : Measure ℝ) (lam₁ : ℝ) :
    kurtDualObjective κ R (lam₁, 0) = dualObjective R 0 (-lam₁) := by
  simp [kurtDualObjective, dualObjective, kurtDualIntegrand]

/-! ### The largest atom and the value at infinity -/

/-- The **largest atom** of a law of kurtosis at most `κ` [INC-P005, Definition `def:kinfty`]:
`q_κ = (1 + √((κ - 1)/(κ + 3))) / 2`. The paper takes `κ > 1`; for `κ ≤ 1` the value is a junk
value (`√` of a nonpositive number is `0`). -/
noncomputable def kurtLargestAtom (κ : ℝ) : ℝ :=
  (1 + √((κ - 1) / (κ + 3))) / 2

/-- The **value at infinity** [INC-P005, Definition `def:kinfty`]: `𝒦_∞(κ) = log (1 / q_κ)`, a
real number; it is compared with `𝒦 ∈ ℝ≥0∞` through `ENNReal.ofReal`. -/
noncomputable def kurtKinfInfty (κ : ℝ) : ℝ :=
  Real.log (1 / kurtLargestAtom κ)

/-- **Known case** [INC-P005, Definition `def:kinfty`]: `q_κ ∈ (1/2, 1)` for `κ > 1`. -/
lemma kurtLargestAtom_mem_Ioo {κ : ℝ} (hκ : 1 < κ) :
    kurtLargestAtom κ ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  have h3 : 0 < κ + 3 := by linarith
  have hpos : 0 < (κ - 1) / (κ + 3) := div_pos (by linarith) h3
  have hlt : (κ - 1) / (κ + 3) < 1 := (div_lt_one h3).mpr (by linarith)
  have hs0 : 0 < √((κ - 1) / (κ + 3)) := Real.sqrt_pos.mpr hpos
  have hs1 : √((κ - 1) / (κ + 3)) < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hlt)
  constructor <;> · unfold kurtLargestAtom; linarith

/-- **Known case** [INC-P005, remark after Definition `def:kinfty`]: `q_κ (1 - q_κ) = 1/(κ + 3)`
for `κ > 1`, so that a two-point law with masses `q_κ` and `1 - q_κ` has kurtosis
`1/(q_κ (1 - q_κ)) - 3 = κ`. -/
lemma kurtLargestAtom_mul_one_sub {κ : ℝ} (hκ : 1 < κ) :
    kurtLargestAtom κ * (1 - kurtLargestAtom κ) = 1 / (κ + 3) := by
  have h3 : 0 < κ + 3 := by linarith
  have hsq : √((κ - 1) / (κ + 3)) ^ 2 = (κ - 1) / (κ + 3) :=
    Real.sq_sqrt (div_nonneg (by linarith) h3.le)
  unfold kurtLargestAtom
  have : (1 + √((κ - 1) / (κ + 3))) / 2 * (1 - (1 + √((κ - 1) / (κ + 3))) / 2) =
      (1 - √((κ - 1) / (κ + 3)) ^ 2) / 4 := by ring
  rw [this, hsq]
  field_simp
  ring

/-- **Known case**: `𝒦_∞(κ) > 0` for `κ > 1`, since `q_κ < 1`. -/
lemma kurtKinfInfty_pos {κ : ℝ} (hκ : 1 < κ) : 0 < kurtKinfInfty κ := by
  obtain ⟨h1, h2⟩ := kurtLargestAtom_mem_Ioo hκ
  exact Real.log_pos ((one_lt_div (by linarith)).mpr h2)

/-- **Known case**: `𝒦_∞(κ) < log 2` for `κ > 1`, since `q_κ > 1/2`; in particular `𝒦_∞(κ) < 1`,
as the paper uses after Theorem `thm:main`. -/
lemma kurtKinfInfty_lt_log_two {κ : ℝ} (hκ : 1 < κ) : kurtKinfInfty κ < Real.log 2 := by
  obtain ⟨h1, h2⟩ := kurtLargestAtom_mem_Ioo hκ
  have hq : 0 < kurtLargestAtom κ := by linarith
  refine Real.log_lt_log (by positivity) ?_
  rw [div_lt_iff₀ hq]
  linarith

end Incognita.StochasticBandits
