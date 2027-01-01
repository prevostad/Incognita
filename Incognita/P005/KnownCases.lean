/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.KinfInftyBounds
public import Incognita.P005.LargestAtom
public import Incognita.P005.OptimalWeights
public import Incognita.StochasticBandits.RelationsKurtosis

/-! # P005: the verified statements on known cases

Checks of [INC-P005] on cases with a known answer: the frozen statements of the paper, used through
their proofs `Incognita.P005.<name>`, are instantiated on cases whose answer is computed directly.

* **The far atom** (the paragraph "Interpretation" after [INC-P005, Proposition `prop:kinfty`],
  corrected by version 3). `tendsto_kurtosis_far_atom`: the kurtosis of `(1 - p) P + p δ_x` tends to
  `1 / (p (1 - p)) - 3` as `x → ∞`. `inv_sub_three_lt_iff`: this limit is below `κ` if and only if
  `1 - q_κ < p < q_κ`. So these laws are in `𝓗_κ` for large `x` when `1 - q_κ < p < q_κ`
  (`eventually_far_atom_mem_kurtosisLaws`), and not when `p > q_κ`
  (`eventually_far_atom_notMem_kurtosisLaws`), in agreement with the largest atom (`largest_atom`).
* **Bernoulli laws** [INC-P005, Section `sec:examples`]. `bernoulliMeasure_mem_kurtosisLaws_iff`:
  `Ber(θ) ∈ 𝓗_κ` if and only if `1 - q_κ ≤ θ ≤ q_κ`.
* **Gaussian laws** [INC-P005, Section `sec:examples`]. `dInf_kurtosisLaws_gaussianReal_le_min`:
  `𝒦(𝒩(m, v), m + Δ) ≤ min (½ log (1 + Δ² / v), 𝒦_∞(κ))` for `κ ≥ 3`, `Δ ≥ 0`.
* **The parameter `κ`** [INC-P005, Section `sec:examples`]. `tendsto_kurtLargestAtom_one`,
  `tendsto_kurtKinfInfty_one`: `q_κ → 1/2` and `𝒦_∞(κ) → log 2` as `κ` decreases to `1`;
  `tendsto_mul_kurtKinfInfty_atTop`: `κ 𝒦_∞(κ) → 1` as `κ → ∞`.
* **The weights of the optimal laws at `δ_0`** (`optimal_law_weights`, `finite_duality`). The dual
  function of `λ⋆ = (0, 1 / (κ (κ - 1)))` is `(y² - κ)² / (κ (κ - 1))`, with the zeros `±√κ`, and
  `λ⋆` is a maximiser (`isMaxOn_dirac_zero`). So `𝒦_𝒢(δ_0) = log (κ / (κ - 1))`
  (`normalisedKinf_dirac_zero`), and every optimal law has the mass `1 - 1 / κ` at `0` and the rest
  at `±√κ` (`optimal_law_dirac_zero`). This is what a direct computation gives: a law of `𝒢` with
  the mass `w` at `0` has `w κ - (1 - w) κ (κ - 1) ≤ 0`, that is `w ≤ 1 - 1 / κ`, since the minimum
  of `φ_κ` is `-κ (κ - 1)`, at `±√κ` (`measure_singleton_zero_le`). It agrees with the largest
  atom, `1 - 1 / κ < q_κ` (`one_sub_one_div_lt_kurtLargestAtom`), and with `𝒦(δ_0, 0) = 𝒦_∞(κ)`,
  an infimum over the location and the scale (`kurtKinfInfty_lt_normalisedKinf_dirac_zero`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Bandits

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P005.KnownCases

open Incognita.StochasticBandits

/-! ### The far atom and the Bernoulli laws -/

/-- For `0 < p < 1`, `1 / (p (1 - p)) - 3 ≤ κ` if and only if `1 - q_κ ≤ p ≤ q_κ`:
`q_κ (1 - q_κ) = 1 / (κ + 3)`. -/
lemma inv_sub_three_le_iff {κ : ℝ} (hκ : 1 < κ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 / (p * (1 - p)) - 3 ≤ κ ↔ 1 - kurtLargestAtom κ ≤ p ∧ p ≤ kurtLargestAtom κ := by
  have hv : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.2 hp1)
  obtain ⟨hq, -⟩ := kurtLargestAtom_mem_Ioo hκ
  have hkq := kurtLargestAtom_mul_one_sub hκ
  rw [sub_le_iff_le_add, div_le_comm₀ hv (by linarith), ← hkq]
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- For `0 < p < 1`, `1 / (p (1 - p)) - 3 < κ` if and only if `1 - q_κ < p < q_κ` [INC-P005, the
paragraph "Interpretation" after Proposition `prop:kinfty`]. -/
lemma inv_sub_three_lt_iff {κ : ℝ} (hκ : 1 < κ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 / (p * (1 - p)) - 3 < κ ↔ 1 - kurtLargestAtom κ < p ∧ p < kurtLargestAtom κ := by
  have hv : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.2 hp1)
  obtain ⟨hq, -⟩ := kurtLargestAtom_mem_Ioo hκ
  have hkq := kurtLargestAtom_mul_one_sub hκ
  rw [sub_lt_iff_lt_add, div_lt_comm₀ hv (by linarith), ← hkq]
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]

/-- [INC-P005, the paragraph "Interpretation" after Proposition `prop:kinfty`] Let `P` have a finite
fourth moment and `0 < p < 1`. The kurtosis of `(1 - p) P + p δ_x` tends to `1 / (p (1 - p)) - 3` as
`x → ∞`. -/
lemma tendsto_kurtosis_far_atom {P : Measure ℝ} [IsProbabilityMeasure P]
    (h4 : Integrable (fun x ↦ x ^ 4) P) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun x : ℝ ↦
        kurtosis (ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Measure.dirac x))
      atTop (𝓝 (1 / (p * (1 - p)) - 3)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, id x ∂P := ⟨_, rfl⟩
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  -- with `u = 1 / D`, `D = x - m`, the kurtosis is a rational function of `u`, continuous at `0`
  obtain ⟨s, hs⟩ : ∃ s, s = ∫ y, (y - m) ^ 2 ∂P := ⟨_, rfl⟩
  obtain ⟨M₃, hM₃⟩ : ∃ M, M = ∫ y, (y - m) ^ 3 ∂P := ⟨_, rfl⟩
  obtain ⟨M₄, hM₄⟩ : ∃ M, M = ∫ y, (y - m) ^ 4 ∂P := ⟨_, rfl⟩
  set F : ℝ → ℝ := fun u ↦
    ((1 - p) * (M₄ * u ^ 4 - 4 * p * M₃ * u ^ 3 + 6 * p ^ 2 * s * u ^ 2 + p ^ 4) +
      p * (1 - p) ^ 4) / ((1 - p) * s * u ^ 2 + p * (1 - p)) ^ 2 with hF
  have hF0 : F 0 = 1 / (p * (1 - p)) - 3 := by
    have hp : p ≠ 0 := hp0.ne'
    have hq : 1 - p ≠ 0 := h1p.ne'
    simp only [hF, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      zero_add]
    field_simp
    ring
  have hcont : ContinuousAt F 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    have : 0 < p * (1 - p) := mul_pos hp0 h1p
    simpa using this.ne'
  have hu : Tendsto (fun x : ℝ ↦ (x - m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-m) tendsto_id)
  rw [← hF0]
  refine (hcont.tendsto.comp hu).congr' ?_
  filter_upwards [eventually_gt_atTop m] with x hx
  have hD : x - m ≠ 0 := (sub_pos.2 hx).ne'
  obtain ⟨-, -, -, hvar, hc4⟩ := mixture_dirac_moments h4 hm hp0.le hp1 (x - m)
  rw [add_sub_cancel] at hvar hc4
  rw [kurtosis, hvar, hc4, ← hs, ← hM₃, ← hM₄]
  have hs0 : 0 ≤ s := hs ▸ integral_nonneg fun _ ↦ sq_nonneg _
  have hV : 0 < (1 - p) * s + p * (1 - p) * (x - m) ^ 2 := by positivity
  simp only [Function.comp_apply, hF]
  have hV' : (1 - p) * s * (x - m)⁻¹ ^ 2 + p * (1 - p) =
      ((1 - p) * s + p * (1 - p) * (x - m) ^ 2) / (x - m) ^ 2 := by
    field_simp
  rw [hV']
  field_simp

/-- For `1 - q_κ < p < q_κ`, the laws `(1 - p) P + p δ_x` are in `𝓗_κ` for all large `x`
[INC-P005, the paragraph "Interpretation" after Proposition `prop:kinfty`]. -/
lemma eventually_far_atom_mem_kurtosisLaws {κ : ℝ} (hκ : 1 < κ) {P : Measure ℝ}
    [IsProbabilityMeasure P] (h4 : Integrable (fun x ↦ x ^ 4) P) {p : ℝ}
    (hp : 1 - kurtLargestAtom κ < p) (hpq : p < kurtLargestAtom κ) :
    ∀ᶠ x : ℝ in atTop,
      ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Measure.dirac x ∈ kurtosisLaws κ := by
  obtain ⟨-, hq1⟩ := kurtLargestAtom_mem_Ioo hκ
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  filter_upwards [(tendsto_kurtosis_far_atom h4 hp0 hp1).eventually_lt_const
    ((inv_sub_three_lt_iff hκ hp0 hp1).2 ⟨hp, hpq⟩), eventually_gt_atTop (∫ x, id x ∂P)]
    with x hx hxm
  obtain ⟨hprob, hint, -, hvar, -⟩ :=
    mixture_dirac_moments h4 rfl hp0.le hp1 (x - ∫ x, id x ∂P)
  rw [add_sub_cancel] at hprob hint hvar
  refine ⟨hprob, hint, ?_, hx.le⟩
  have hs : 0 ≤ ∫ y, (y - ∫ x, id x ∂P) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hD : 0 < x - ∫ x, id x ∂P := sub_pos.2 hxm
  rw [hvar]
  positivity

/-- For `p > q_κ`, the laws `(1 - p) P + p δ_x` are not in `𝓗_κ` for large `x`: the condition
`p < q_κ`, missing before version 3, cannot be removed from [INC-P005, the paragraph
"Interpretation" after Proposition `prop:kinfty`]. -/
lemma eventually_far_atom_notMem_kurtosisLaws {κ : ℝ} (hκ : 1 < κ) {P : Measure ℝ}
    [IsProbabilityMeasure P] (h4 : Integrable (fun x ↦ x ^ 4) P) {p : ℝ}
    (hpq : kurtLargestAtom κ < p) (hp1 : p < 1) :
    ∀ᶠ x : ℝ in atTop,
      ENNReal.ofReal (1 - p) • P + ENNReal.ofReal p • Measure.dirac x ∉ kurtosisLaws κ := by
  obtain ⟨hq, -⟩ := kurtLargestAtom_mem_Ioo hκ
  have hp0 : 0 < p := by linarith
  have hlim : κ < 1 / (p * (1 - p)) - 3 :=
    not_le.1 fun h ↦ hpq.not_ge ((inv_sub_three_le_iff hκ hp0 hp1).1 h).2
  filter_upwards [(tendsto_kurtosis_far_atom h4 hp0 hp1).eventually_const_lt hlim] with x hx h
  exact hx.not_ge h.2.2.2

/-- **Bernoulli laws** [INC-P005, Section `sec:examples`]: for `κ > 1` and `0 < θ < 1`, `Ber(θ)` is
in `𝓗_κ` if and only if `1 - q_κ ≤ θ ≤ q_κ`. -/
lemma bernoulliMeasure_mem_kurtosisLaws_iff {κ : ℝ} (hκ : 1 < κ) {θ : I} (h0 : 0 < (θ : ℝ))
    (h1 : (θ : ℝ) < 1) :
    bernoulliMeasure (1 : ℝ) 0 θ ∈ kurtosisLaws κ ↔
      1 - kurtLargestAtom κ ≤ θ ∧ (θ : ℝ) ≤ kurtLargestAtom κ := by
  have hv : 0 < (θ : ℝ) * (1 - θ) := mul_pos h0 (sub_pos.2 h1)
  have hk : kurtosis (bernoulliMeasure (1 : ℝ) 0 θ) = 1 / ((θ : ℝ) * (1 - θ)) - 3 := by
    rw [P007.kurtosis_bernoulliMeasure]
    field_simp
  rw [← inv_sub_three_le_iff hκ h0 h1, ← hk]
  refine ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨inferInstance, integrable_bernoulliMeasure 1 0 θ _, ?_, h⟩⟩
  rwa [TauCeti.Probability.variance_id_bernoulliMeasure]

/-! ### Gaussian laws and the parameter `κ` -/

/-- **Gaussian laws** [INC-P005, Section `sec:examples`]: for `κ ≥ 3` and `Δ ≥ 0`,
`𝒦(𝒩(m, v), m + Δ) ≤ min (½ log (1 + Δ² / v), 𝒦_∞(κ))`. -/
lemma dInf_kurtosisLaws_gaussianReal_le_min {κ : ℝ} (hκ : 3 ≤ κ) (m : ℝ) {v : ℝ≥0} (hv : 0 < v)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    dInf (kurtosisLaws κ) (gaussianReal m v) (m + Δ) ≤
      ENNReal.ofReal (min (1 / 2 * Real.log (1 + Δ ^ 2 / v)) (kurtKinfInfty κ)) := by
  rw [ENNReal.ofReal_min]
  refine le_min ?_ (kinf_le_kinfInfty (by linarith) _ (P007.kurtosis_gaussianReal m hv).1 _)
  simpa using Relations.dInf_kurtosisLaws_gaussianReal_le hκ hv (le_add_of_nonneg_right hΔ)

/-- `q_κ → 1/2` as `κ` decreases to `1` [INC-P005, Section `sec:examples`]. -/
lemma tendsto_kurtLargestAtom_one : Tendsto kurtLargestAtom (𝓝[>] 1) (𝓝 (1 / 2)) := by
  have h : ContinuousAt kurtLargestAtom 1 := by
    unfold kurtLargestAtom
    exact ((continuousAt_const.add ((ContinuousAt.div (by fun_prop) (by fun_prop)
      (by norm_num)).sqrt)).div_const 2)
  have h1 : kurtLargestAtom 1 = 1 / 2 := by simp [kurtLargestAtom]
  exact h1 ▸ h.tendsto.mono_left nhdsWithin_le_nhds

/-- `𝒦_∞(κ) → log 2` as `κ` decreases to `1` [INC-P005, Section `sec:examples`]. -/
lemma tendsto_kurtKinfInfty_one : Tendsto kurtKinfInfty (𝓝[>] 1) (𝓝 (Real.log 2)) := by
  have h := (tendsto_kurtLargestAtom_one.inv₀ (by norm_num)).log (by norm_num)
  simp only [one_div, inv_inv] at h
  exact h.congr fun κ ↦ by rw [kurtKinfInfty, one_div]

/-- `𝒦_∞(κ) ∼ 1 / κ` as `κ → ∞` [INC-P005, Section `sec:examples`], from the bounds
`κ < 1 / 𝒦_∞(κ) < κ + 2` of Proposition `prop:kinfty`(iv). -/
lemma tendsto_mul_kurtKinfInfty_atTop :
    Tendsto (fun κ : ℝ ↦ κ * kurtKinfInfty κ) atTop (𝓝 1) := by
  have hlow : Tendsto (fun κ : ℝ ↦ 1 - 2 / (κ + 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_id))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 1] with κ hκ
  · have hK := kurtKinfInfty_pos hκ
    have h := (kinfInfty_bounds.1 κ hκ).2
    rw [div_lt_iff₀ hK] at h
    have h2 : 1 - 2 / (κ + 2) = κ / (κ + 2) := by
      have : κ + 2 ≠ 0 := by linarith
      field_simp
      ring
    rw [h2, div_le_iff₀ (by linarith)]
    nlinarith
  · have hK := kurtKinfInfty_pos hκ
    have h := (kinfInfty_bounds.1 κ hκ).1
    rw [lt_div_iff₀ hK] at h
    exact h.le

/-! ### The optimal laws at `δ_0` -/

/-- The dual function of `λ⋆ = (0, 1 / (κ (κ - 1)))` is `(y² - κ)² / (κ (κ - 1))`. -/
lemma kurtDualIntegrand_extreme {κ : ℝ} (hκ : 1 < κ) (y : ℝ) :
    kurtDualIntegrand κ (0, 1 / (κ * (κ - 1))) y = (y ^ 2 - κ) ^ 2 / (κ * (κ - 1)) := by
  have h : κ * (κ - 1) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  rw [kurtDualIntegrand, kurtQuartic_eq]
  field_simp
  ring

/-- The dual function of `λ⋆ = (0, 1 / (κ (κ - 1)))` vanishes exactly at `±√κ`. -/
lemma kurtDualIntegrand_extreme_eq_zero_iff {κ : ℝ} (hκ : 1 < κ) (y : ℝ) :
    kurtDualIntegrand κ (0, 1 / (κ * (κ - 1))) y = 0 ↔ y = √κ ∨ y = -√κ := by
  have h : κ * (κ - 1) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  rw [kurtDualIntegrand_extreme hκ, div_eq_zero_iff, or_iff_left h, sq_eq_zero_iff, sub_eq_zero,
    ← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt (by linarith)]

/-- `λ⋆ = (0, 1 / (κ (κ - 1)))` is in `Λ` and maximises `λ ↦ log h_λ(0) = log (1 + κ λ₂)` on `Λ`,
where `λ₂ ≤ 1 / (κ (κ - 1))` [INC-P005, Proposition `prop:dual`(iii)]. -/
lemma isMaxOn_dirac_zero {κ : ℝ} (hκ : 1 < κ) :
    ((0, 1 / (κ * (κ - 1))) : ℝ × ℝ) ∈ kurtDualSet κ ∧
      IsMaxOn (fun lam : ℝ × ℝ ↦ ∑ _i : Fin 1, ((1 : ℝ) : EReal) *
        (if 0 < kurtDualIntegrand κ lam 0 then
          ((Real.log (kurtDualIntegrand κ lam 0) : ℝ) : EReal) else ⊥))
        (kurtDualSet κ) (0, 1 / (κ * (κ - 1))) := by
  have hv : 0 < κ * (κ - 1) := mul_pos (by linarith) (by linarith)
  refine ⟨⟨by positivity, fun y ↦ ?_⟩, isMaxOn_iff.2 fun lam hlam ↦ ?_⟩
  · rw [kurtDualIntegrand_extreme hκ]
    positivity
  have hle : kurtDualIntegrand κ lam 0 ≤ kurtDualIntegrand κ (0, 1 / (κ * (κ - 1))) 0 := by
    have h2 := ((dual_set_structure hκ).1.2.2.1 hlam).2.2
    simp only [kurtDualIntegrand, kurtQuartic]
    nlinarith
  have hpos : 0 < kurtDualIntegrand κ (0, 1 / (κ * (κ - 1))) 0 := by
    rw [kurtDualIntegrand_extreme hκ]
    have : (0 : ℝ) < κ := by linarith
    have : (0 ^ 2 - κ) ^ 2 = κ ^ 2 := by ring
    rw [this]
    positivity
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, EReal.coe_one,
    one_mul, ite_eq_left hpos]
  split_ifs with h
  · exact EReal.coe_le_coe_iff.2 (Real.log_le_log h hle)
  · exact bot_le

/-- `h_{λ⋆}(0) = κ / (κ - 1)` for `λ⋆ = (0, 1 / (κ (κ - 1)))`. -/
lemma kurtDualIntegrand_extreme_zero {κ : ℝ} (hκ : 1 < κ) :
    kurtDualIntegrand κ (0, 1 / (κ * (κ - 1))) 0 = κ / (κ - 1) := by
  have h0 : κ ≠ 0 := by linarith
  have h1 : κ - 1 ≠ 0 := by linarith
  rw [kurtDualIntegrand_extreme hκ]
  field_simp
  ring

/-- **The normalised information function at `δ_0`**: `𝒦_𝒢(δ_0) = log (κ / (κ - 1))`, from
`finite_duality` [INC-P005, Lemma `lem:finite`] at the one-point law. -/
lemma normalisedKinf_dirac_zero {κ : ℝ} (hκ : 1 < κ) :
    normalisedKinf κ (Measure.dirac 0) = ENNReal.ofReal (Real.log (κ / (κ - 1))) := by
  obtain ⟨hmem, hmax⟩ := isMaxOn_dirac_zero hκ
  have h := (finite_duality hκ (fun _ : Fin 1 ↦ (0 : ℝ)) (Function.injective_of_subsingleton _)
    (fun _ ↦ 1) (fun _ ↦ one_pos) (by simp) (Measure.dirac 0) (by simp) _ (fun _ ↦ rfl)).1.unique
    ⟨Set.mem_image_of_mem _ hmem, by rintro _ ⟨lam, hl, rfl⟩; exact hmax hl⟩
  have hk : 1 < κ / (κ - 1) := (one_lt_div (by linarith)).2 (by linarith)
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, EReal.coe_one,
    one_mul, kurtDualIntegrand_extreme_zero hκ, ite_eq_left (zero_lt_one.trans hk)] at h
  rw [← EReal.coe_ennreal_eq_coe_ennreal_iff, h, EReal.coe_ennreal_ofReal,
    max_eq_left (Real.log_nonneg hk.le)]

/-- **The optimal laws at `δ_0`**: every law of `𝒢` that attains `𝒦_𝒢(δ_0)` has the mass `1 - 1 / κ`
at `0` and no mass outside `{0, √κ, -√κ}`, from `optimal_law_weights` [INC-P005, the paragraph
"Structure of the optimal alternatives" after Proposition `prop:dual`]. -/
lemma optimal_law_dirac_zero {κ : ℝ} (hκ : 1 < κ) {Q : Measure ℝ}
    (hQ : Q ∈ normalisedKurtosisLaws κ)
    (hKL : klDiv (Measure.dirac 0) Q = normalisedKinf κ (Measure.dirac 0)) :
    Q {0} = ENNReal.ofReal (1 - 1 / κ) ∧ Q ({0, √κ, -√κ} : Set ℝ)ᶜ = 0 := by
  obtain ⟨hmem, hmax⟩ := isMaxOn_dirac_zero hκ
  obtain ⟨-, h⟩ := optimal_law_weights hκ (fun _ : Fin 1 ↦ (0 : ℝ))
    (Function.injective_of_subsingleton _) (fun _ ↦ 1) (fun _ ↦ one_pos) (by simp)
    (Measure.dirac 0) (by simp) _ (fun _ ↦ rfl) hmem hmax
  obtain ⟨h1, h2⟩ := h Q hQ hKL
  have h0 : κ ≠ 0 := by linarith
  have h0' : κ - 1 ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · rw [h1 0, kurtDualIntegrand_extreme_zero hκ]
    congr 1
    field_simp
  · refine measure_mono_null (Set.compl_subset_compl.2 ?_) h2
    rintro u (⟨-, rfl⟩ | hu)
    · simp
    · rcases (kurtDualIntegrand_extreme_eq_zero_iff hκ u).1 hu with rfl | rfl <;> simp

/-- The bound of a direct computation, without duality: a law of `𝒢` has at most the mass
`1 - 1 / κ` at `0`, since `φ_κ(0) = κ` and `φ_κ ≥ -κ (κ - 1)`. The optimal laws at `δ_0` attain it
(`optimal_law_dirac_zero`). -/
lemma measure_singleton_zero_le {κ : ℝ} (hκ : 1 < κ) {Q : Measure ℝ}
    (hQ : Q ∈ normalisedKurtosisLaws κ) : Q {0} ≤ ENNReal.ofReal (1 - 1 / κ) := by
  obtain ⟨hprob, h4, -, hφ⟩ := hQ
  have hκ0 : 0 < κ := by linarith
  -- `φ_κ ≥ -κ (κ - 1) + κ² 1_{0}`
  have hint : Integrable (fun y ↦ κ ^ 2 * ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) y) Q :=
    ((integrable_const 1).indicator (measurableSet_singleton 0)).const_mul _
  have hφi : Integrable (fun y ↦ kurtQuartic κ y) Q := by
    have h2 : Integrable (fun y : ℝ ↦ y ^ 2) Q := by
      simpa using integrable_sub_pow h4 0 (by norm_num : 2 ≤ 4)
    exact (h4.sub (h2.const_mul (2 * κ))).add (integrable_const κ)
  have hmono : ∫ y, (-(κ * (κ - 1)) + κ ^ 2 * ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) y) ∂Q ≤
      ∫ y, kurtQuartic κ y ∂Q := by
    refine integral_mono ((integrable_const _).add hint) hφi fun y ↦ ?_
    by_cases hy : y = 0
    · subst hy
      simp only [Set.mem_singleton_iff, Set.indicator_of_mem, kurtQuartic]
      nlinarith
    · simp only [Set.mem_singleton_iff, hy, not_false_eq_true, Set.indicator_of_notMem,
        kurtQuartic_eq]
      nlinarith [sq_nonneg (y ^ 2 - κ)]
  rw [integral_add (integrable_const _) hint, integral_const, integral_const_mul,
    integral_indicator_const _ (measurableSet_singleton 0), probReal_univ, one_smul, smul_eq_mul,
    mul_one] at hmono
  have h : Q.real {0} ≤ 1 - 1 / κ := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hκ0]
    nlinarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top Q {0})]
  exact ENNReal.ofReal_le_ofReal h

/-- **The bound on an atom at the mean against the largest atom**: `1 - 1 / κ < q_κ`, so the mass at
`0` of the optimal laws at `δ_0` respects Proposition `prop:kinfty`(i) of [INC-P005]. From
`1 - q_κ ≤ -log q_κ = 𝒦_∞(κ) < 1 / κ`. -/
lemma one_sub_one_div_lt_kurtLargestAtom {κ : ℝ} (hκ : 1 < κ) :
    1 - 1 / κ < kurtLargestAtom κ := by
  obtain ⟨hq, -⟩ := kurtLargestAtom_mem_Ioo hκ
  have hK := kurtKinfInfty_pos hκ
  have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < kurtLargestAtom κ)
  have h2 : kurtKinfInfty κ = -Real.log (kurtLargestAtom κ) := by
    rw [kurtKinfInfty, one_div, Real.log_inv]
  have h3 : kurtKinfInfty κ < 1 / κ :=
    (lt_one_div (by linarith) hK).1 (kinfInfty_bounds.1 κ hκ).1
  linarith

/-- **`prop:kinfty`(iii) against `lem:finite`**: `𝒦_∞(κ) < 𝒦_𝒢(δ_0) = log (κ / (κ - 1))`. By
[INC-P005, Proposition `prop:dual`(i)], `𝒦(δ_0, 0) = 𝒦_∞(κ)` is the infimum of
`𝒦_𝒢(τ_{c,s} δ_0)` over `c ≥ 0` and `s > 0`, so it is at most the value at `c = 0`; the location
`c = 0` is not optimal. -/
lemma kurtKinfInfty_lt_normalisedKinf_dirac_zero {κ : ℝ} (hκ : 1 < κ) :
    ENNReal.ofReal (kurtKinfInfty κ) < normalisedKinf κ (Measure.dirac 0) := by
  have hk : 1 < κ / (κ - 1) := (one_lt_div (by linarith)).2 (by linarith)
  rw [normalisedKinf_dirac_zero hκ, ENNReal.ofReal_lt_ofReal_iff (Real.log_pos hk), kurtKinfInfty]
  have h := one_sub_one_div_lt_kurtLargestAtom hκ
  obtain ⟨hq, -⟩ := kurtLargestAtom_mem_Ioo hκ
  have h0 : 0 < 1 - 1 / κ := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hκ
  have e : κ / (κ - 1) = 1 / (1 - 1 / κ) := by
    have h1 : κ ≠ 0 := by linarith
    field_simp
  rw [e]
  exact Real.log_lt_log (by positivity) (one_div_lt_one_div_of_lt h0 h)

end Incognita.P005.KnownCases
