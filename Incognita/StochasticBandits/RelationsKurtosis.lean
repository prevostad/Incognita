/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P005.Exact
public import Incognita.P005.ExactUpper
public import Incognita.P005.LargestAtom
public import Incognita.P007.Gaussian
public import Incognita.P007.Kurtosis
public import Incognita.StochasticBandits.ExpFamilyClasses
public import TauCeti.Probability.Distributions.Gaussian.Continuity

/-! # P005 and P009 on Gaussian arms, P005 and P007 on the largest atom

P005 (KL-UCB for the laws of kurtosis at most `κ`) and P009 (index policies in one-parameter
exponential families) have in common, for `κ ≥ 3`, the Gaussian instances with unit variance. P005
measures the difficulty of an arm by `𝒦_inf` over all the laws of kurtosis at most `κ`, P009 by
`𝒦_inf` over the laws `𝒩(θ, 1)`. This file compares the two numbers with the classical value for
Gaussian laws of unknown variance, `½ log (1 + Δ² / v)`, and draws the consequences for the
learners.

## Main statements

* `Relations.dInf_kurtosisLaws_gaussianReal_le` (known case of [INC-P005, Definition `def:kinf`]):
  for `κ ≥ 3`, `𝒦(𝒩(m, v), μ) ≤ ½ log (1 + (μ - m)² / v)`.
* `Relations.dInf_kurtosisLaws_lt_expFamilyKinf`: on a Gaussian instance with unit variance, the
  `𝒦_inf` of P005 is strictly below that of P009 at every sub-optimal arm.
* `Relations.exists_klucbKurt_tendsto_regret_gaussian` (known case of [INC-P005, Corollary
  `cor:exact`(ii)]): on Gaussian arms the limit of `E R_T / log T` for KL-UCB-Kurt is at least the
  constant `∑ 2 Δ_a / log (1 + Δ_a² / v_a)` of the Gaussian laws of unknown variance.
* `Relations.not_isConsistent_of_satisfiesPointwiseBoundAnytime`: a learner with the first-order
  bound of P009 at one sub-optimal arm of one Gaussian instance is not consistent over `𝓗_κ^K`. So
  the upper bounds of P009 do not contradict the lower bound of P005: they hold for other learners
  (`Relations.not_isConsistent_of_mem_uniformClassAnytime`, for the whole class `𝒰_c^any`).

One section compares P005 with the setting paper P007.

* `Relations.kurtosisLaws_exclusions_of_largest_atom`: the bound on the largest atom of a law of
  `𝓗_κ` [INC-P005, Proposition `prop:kinfty`(i)] implies that the Dirac masses and the Bernoulli
  laws with `p (1 - p) < 1 / (κ + 3)` are not in `𝓗_κ` [INC-P007, Lemma `lem:kurt`(iv)].

Two sections are about P005 alone. The first one shows, with Gaussian laws, that the lower
semicontinuity of `𝒦` fails at the Dirac masses.

* `Relations.liminf_dInf_kurtosisLaws_lt_dirac`: for `κ ≥ 3`, `𝒩(0, (n + 1)⁻²) → δ_0` weakly and
  `𝒦(𝒩(0, (n + 1)⁻²), 0) = 0`, while `𝒦(δ_0, 0) = 𝒦_∞(κ) > 0` (the paragraph after [INC-P005,
  Proposition `prop:regularity`]).

The last section is about all the laws of `𝓗_κ`: consequences of [INC-P005, Corollary `cor:exact`]
for a learner that is not given the bound `κ` on the kurtosis.

* `Relations.eventually_mul_sum_gap_mul_log_le_regret`: a learner consistent over `𝓗_{κ'}^K` pays
  at least `κ' ∑_a Δ_a log T` on every instance of `𝓗_κ^K` with a sub-optimal arm, for `κ ≤ κ'`.
* `Relations.tendsto_regret_div_log_atTop_of_forall_isConsistent`: a learner consistent over
  `𝓗_{κ'}^K` for every `κ' > 1` has `E R_T / log T → ∞` on these instances.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits LMLExplore.Bandits

open scoped ENNReal NNReal Topology

namespace Incognita.StochasticBandits.Relations

/-- For `κ ≥ 3`, every Gaussian law with a positive variance is in `𝓗_κ`: its kurtosis is `3`
[INC-P007, Lemma `lem:kurt`(iii)]. -/
lemma gaussianLaws_subset_kurtosisLaws {κ : ℝ} (hκ : 3 ≤ κ) : gaussianLaws ⊆ kurtosisLaws κ := by
  rintro _ ⟨m, v, hv, rfl⟩
  exact ((P007.kurtosisLaws_witnesses (by linarith)).2 m v hv).2 hκ

/-- **Known case** of [INC-P005, Definition `def:kinf`], stated without a proof in [INC-P005,
Section `sec:examples`]: for `κ ≥ 3` and `m ≤ μ`, `𝒦(𝒩(m, v), μ) ≤ ½ log (1 + (μ - m)² / v)`, the
value over the Gaussian laws of unknown variance [INC-P007, Lemma `lem:kinf-gauss`]. -/
lemma dInf_kurtosisLaws_gaussianReal_le {κ : ℝ} (hκ : 3 ≤ κ) {m μ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hμ : m ≤ μ) :
    dInf (kurtosisLaws κ) (gaussianReal m v) μ ≤
      ENNReal.ofReal (1 / 2 * Real.log (1 + (μ - m) ^ 2 / v)) :=
  (dInf_anti (gaussianLaws_subset_kurtosisLaws hκ)).trans_eq (P007.kinf_gaussian hv hμ)

/-! ### The largest atom and the laws excluded from `𝓗_κ` -/

/-- **P005 implies P007**: the bound `Q({y}) ≤ q_κ` on the atoms of the laws of `𝓗_κ` [INC-P005,
Proposition `prop:kinfty`(i), first claim of the frozen statement `largest_atom`], taken as a
hypothesis, implies the exclusions of [INC-P007, Lemma `lem:kurt`(iv)] (`kurtosisLaws_exclusions`),
with the same constant: `δ_x` has an atom of mass `1 > q_κ`, and if `Ber(p) ∈ 𝓗_κ`, its two atoms
give `p ≤ q_κ` and `1 - p ≤ q_κ`, so `p (1 - p) ≥ q_κ (1 - q_κ) = 1 / (κ + 3)`. -/
lemma kurtosisLaws_exclusions_of_largest_atom {κ : ℝ} (hκ : 1 < κ)
    (hatom : ∀ Q ∈ kurtosisLaws κ, ∀ y : ℝ, Q {y} ≤ ENNReal.ofReal (kurtLargestAtom κ)) :
    (∀ x : ℝ, Measure.dirac x ∉ kurtosisLaws κ) ∧
      ∀ p : unitInterval, 0 < (p : ℝ) → (p : ℝ) < 1 → (p : ℝ) * (1 - (p : ℝ)) < 1 / (κ + 3) →
        bernoulliMeasure (1 : ℝ) 0 p ∉ kurtosisLaws κ := by
  obtain ⟨hq, hq1⟩ := kurtLargestAtom_mem_Ioo hκ
  have hq0 : 0 ≤ kurtLargestAtom κ := by linarith
  refine ⟨fun x h ↦ ?_, fun p hp0 hp1 hp h ↦ ?_⟩
  · have h1 := hatom _ h x
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton x), ENNReal.one_le_ofReal] at h1
    exact hq1.not_ge h1
  · rw [← P005.twoPoint_eq_bernoulliMeasure (q := (p : ℝ)) hp0.le hp1.le] at h
    have h1 := hatom _ h 1
    have h2 := hatom _ h 0
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply, Set.indicator, Set.mem_singleton_iff, zero_ne_one, one_ne_zero,
      ite_true, ite_false, Pi.one_apply, mul_one, mul_zero, add_zero, zero_add,
      ENNReal.ofReal_le_ofReal_iff hq0] at h1 h2
    rw [← kurtLargestAtom_mul_one_sub hκ] at hp
    nlinarith

/-! ### No lower semicontinuity at a Dirac mass -/

/-- **Failure at Dirac masses** [INC-P005, the paragraph after Proposition `prop:regularity`]: the
hypothesis that the limit law is not a Dirac mass cannot be removed from the lower semicontinuity
(i) of the proposition. For `κ ≥ 3`, the laws `P_n = 𝒩(0, (n + 1)⁻²)` are in `𝓗_κ`, have mean `0`
and `𝒦(P_n, 0) = 0`, and converge weakly to `δ_0`, where `𝒦(δ_0, 0) = 𝒦_∞(κ) > 0`. -/
lemma liminf_dInf_kurtosisLaws_lt_dirac {κ : ℝ} (hκ : 3 ≤ κ) {P : ℕ → ProbabilityMeasure ℝ}
    (hP : ∀ n : ℕ, (P n : Measure ℝ) = gaussianReal 0 (((n : ℝ≥0) + 1) ^ 2)⁻¹) :
    (∀ n, (P n : Measure ℝ) ∈ kurtosisLaws κ ∧ ∫ x, id x ∂(P n : Measure ℝ) = 0 ∧
      dInf (kurtosisLaws κ) (P n : Measure ℝ) 0 = 0) ∧
    Tendsto P atTop (𝓝 (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ)) ∧
    dInf (kurtosisLaws κ) (Measure.dirac 0) 0 = ENNReal.ofReal (kurtKinfInfty κ) ∧
    liminf (fun n ↦ dInf (kurtosisLaws κ) (P n : Measure ℝ) 0) atTop <
      dInf (kurtosisLaws κ) (Measure.dirac 0) 0 := by
  have hv (n : ℕ) : 0 < (((n : ℝ≥0) + 1) ^ 2)⁻¹ := by positivity
  have hzero (n : ℕ) : dInf (kurtosisLaws κ) (P n : Measure ℝ) 0 = 0 := by
    have h := dInf_kurtosisLaws_gaussianReal_le hκ (hv n) (le_refl (0 : ℝ))
    rw [hP n]
    simpa using h
  have hdirac := P005.kinf_dirac (κ := κ) (by linarith) 0 0
  refine ⟨fun n ↦ ⟨?_, ?_, hzero n⟩, ?_, hdirac, ?_⟩
  · rw [hP n]
    exact gaussianLaws_subset_kurtosisLaws hκ ⟨0, _, hv n, rfl⟩
  · rw [hP n]
    exact integral_id_gaussianReal
  · have hvar : Tendsto (fun n : ℕ ↦ (((n : ℝ≥0) + 1) ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_atTop_mono (fun _ ↦ le_self_add) tendsto_natCast_atTop_atTop))
    have h := (TauCeti.Probability.continuous_gaussianReal.tendsto (0, 0)).comp
      ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds hvar)
    have h0 : (gaussianReal 0 0).toProbabilityMeasure =
        (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ) :=
      Subtype.ext (gaussianReal_zero_var 0)
    rw [← h0]
    exact h.congr fun n ↦ Subtype.ext (hP n).symm
  · simp only [hzero, liminf_const, hdirac]
    exact ENNReal.ofReal_pos.2 (kurtKinfInfty_pos (by linarith))

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **P005 against P009**: for `κ ≥ 3`, at a sub-optimal arm of a Gaussian instance with unit
variance, the `𝒦_inf` of [INC-P005, Definition `def:kinf`] (over the laws of kurtosis at most `κ`)
is strictly below the `𝒦_inf` of [INC-P009, Definition `def:model`] (over the laws `𝒩(θ, 1)`):
`½ log (1 + Δ²) < Δ² / 2`. -/
lemma dInf_kurtosisLaws_lt_expFamilyKinf [Finite α] {κ : ℝ} (hκ : 3 ≤ κ) {θ : α → ℝ} {a : α}
    (ha : θ a < ⨆ k, θ k) :
    dInf (kurtosisLaws κ) (expFamilyBandit (gaussianReal 0 1) θ a)
        (⨆ k, ∫ x, id x ∂(expFamilyBandit (gaussianReal 0 1) θ k)) <
      expFamilyKinf (gaussianReal 0 1) θ a := by
  have hΔ : 0 < ((⨆ k, θ k) - θ a) ^ 2 := pow_pos (sub_pos.2 ha) 2
  simp_rw [expFamilyBandit_gaussian, id_eq, integral_id_gaussianReal]
  rw [expFamilyKinf_gaussian]
  refine (dInf_kurtosisLaws_gaussianReal_le hκ one_pos ha.le).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
  have := Real.log_lt_sub_one_of_pos (x := 1 + ((⨆ k, θ k) - θ a) ^ 2) (by positivity)
    (by linarith)
  rw [NNReal.coe_one, div_one]
  linarith

/-- **Known case** of [INC-P005, Corollary `cor:exact`(ii)]: let `κ ≥ 3` and let `ν` be a bandit
with the Gaussian arms `𝒩(m_a, v_a)`, `v_a > 0`, and at least one sub-optimal arm. The regret of
KL-UCB-Kurt divided by `log T` has a limit, at least
`∑_{a : Δ_a > 0} 2 Δ_a / log (1 + Δ_a² / v_a)`, the constant of the Gaussian laws with unknown
variances: the learner does not know that the arms are Gaussian. -/
lemma exists_klucbKurt_tendsto_regret_gaussian [Fintype α] [Nontrivial α] [DecidableEq α] {κ : ℝ}
    (hκ : 3 ≤ κ) {ν : Kernel α ℝ} [IsMarkovKernel ν] {m : α → ℝ} {v : α → ℝ≥0}
    (hv : ∀ a, 0 < v a) (hν : ∀ a, ν a = gaussianReal (m a) (v a)) (hsub : ∃ a, 0 < gap ν a)
    {alg : Algorithm Unit α ℝ} (halg : IsKLUCBKurt κ alg) :
    ∃ C : ℝ, ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a),
        2 * gap ν a / Real.log (1 + gap ν a ^ 2 / v a) ≤ C ∧
      Tendsto (fun T : ℕ ↦ (∫ ω, regret ν IT.action T ω
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log T) atTop (𝓝 C) := by
  have hκ1 : 1 < κ := by linarith
  have hmem : ν ∈ productClass fun _ : α ↦ kurtosisLaws κ := fun a ↦ by
    rw [hν a]
    exact gaussianLaws_subset_kurtosisLaws hκ (gaussianReal_mem_gaussianLaws (m a) (hv a))
  refine ⟨_, ?_, (P005.klucbKurt_tendsto_regret hκ1 hmem hsub halg).2⟩
  have hK := fun a ha ↦ P005.kinf_best_mean_pos_lt_top hκ1 hmem (a := a) ha
  rw [ENNReal.toReal_sum fun a ha ↦
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (hK a (Finset.mem_filter.1 ha).2).1.ne']
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have hgap : 0 < gap ν a := (Finset.mem_filter.1 ha).2
  have hva : (0 : ℝ) < v a := hv a
  have hm : ∫ x, id x ∂(ν a) = m a := by
    rw [hν a]
    simp
  have hlog : 0 < Real.log (1 + gap ν a ^ 2 / v a) :=
    Real.log_pos (by linarith [div_pos (pow_pos hgap 2) hva])
  have hle : (dInf (kurtosisLaws κ) (ν a) (⨆ b, ∫ x, id x ∂(ν b))).toReal ≤
      1 / 2 * Real.log (1 + gap ν a ^ 2 / v a) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    have h := dInf_kurtosisLaws_gaussianReal_le hκ (m := m a) (μ := ⨆ b, ∫ x, id x ∂(ν b))
      (hv a) (by rw [← hm]; exact (sub_pos.1 hgap).le)
    rwa [← hν a, ← hm] at h
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hgap.le]
  calc 2 * gap ν a / Real.log (1 + gap ν a ^ 2 / v a)
      = gap ν a / (1 / 2 * Real.log (1 + gap ν a ^ 2 / v a)) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left hgap.le
        (ENNReal.toReal_pos (hK a hgap).1.ne' (hK a hgap).2.ne) hle

/-- **P005 and P009 do not contradict each other**: let `κ ≥ 3`. A learner that satisfies the
anytime bound `(log t + c log log t + C) / 𝒦_inf + 1` of [INC-P009, Definition `def:sc`] for one
sub-optimal arm of one Gaussian instance with unit variance is not consistent over `𝓗_κ^K`: a
consistent learner pulls this arm at least `log t / 𝒦` times to first order, with the `𝒦` of
[INC-P005, Corollary `cor:exact`(i)], strictly smaller (`dInf_kurtosisLaws_lt_expFamilyKinf`). -/
lemma not_isConsistent_of_satisfiesPointwiseBoundAnytime [Finite α] [DecidableEq α] {κ : ℝ}
    (hκ : 3 ≤ κ) {c : ℝ} {alg : Algorithm Unit α ℝ} {θ : α → ℝ} {a : α} (ha : θ a < ⨆ k, θ k)
    (h : SatisfiesPointwiseBoundAnytime (gaussianReal 0 1) c alg θ a) :
    ¬ IsConsistent alg (productClass fun _ : α ↦ kurtosisLaws κ) := by
  intro halg
  obtain ⟨C, T', -, hT'⟩ := h
  set ν := expFamilyBandit (gaussianReal 0 1) θ with hνdef
  set K := (expFamilyKinf (gaussianReal 0 1) θ a).toReal with hKdef
  have hKeq : expFamilyKinf (gaussianReal 0 1) θ a = ENNReal.ofReal K := by
    rw [hKdef, ENNReal.ofReal_toReal]
    rw [expFamilyKinf_gaussian]
    exact ENNReal.ofReal_ne_top
  have hKpos : 0 < K := by
    rw [hKdef, expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity)]
    have := pow_pos (sub_pos.2 ha) 2
    positivity
  -- a level `c'` strictly between the two first-order terms
  have hlt : ENNReal.ofReal (1 / K) <
      (dInf (kurtosisLaws κ) (ν a) (⨆ b, ∫ x, id x ∂(ν b)))⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hKpos, ENNReal.inv_lt_inv, ← hKeq]
    exact dInf_kurtosisLaws_lt_expFamilyKinf hκ ha
  obtain ⟨r, hr₁, hr₂⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
  have hr : 1 / K < r := by
    rw [ENNReal.ofReal_lt_coe_iff (by positivity)] at hr₁
    exact hr₁
  have hν : ∀ b, ν b ∈ kurtosisLaws κ := fun b ↦ by
    rw [hνdef, expFamilyBandit_gaussian]
    exact gaussianLaws_subset_kurtosisLaws hκ (gaussianReal_mem_gaussianLaws (θ b) one_pos)
  have hlow := eventually_mul_log_le_integral_pullCount_of_isConsistent (a := a)
    (M := fun _ ↦ kurtosisLaws κ) (fun _ hQ ↦ hQ.1) halg (fun b _ ↦ hν b) (c := r)
    (by rwa [ENNReal.ofReal_coe_nnreal])
  -- the upper bound is `log t / K + o(log t)`
  have hlog : Tendsto (fun t : ℕ ↦ Real.log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ho : (fun x : ℝ ↦ (c * Real.log x + C) / K + 1) =o[atTop] fun x ↦ x := by
    have h1 : (fun x : ℝ ↦ c * Real.log x + C) =o[atTop] fun x ↦ x :=
      (Real.isLittleO_log_id_atTop.const_mul_left c).add (Asymptotics.isLittleO_const_id_atTop C)
    simpa only [div_eq_inv_mul] using
      (h1.const_mul_left K⁻¹).add (Asymptotics.isLittleO_const_id_atTop (1 : ℝ))
  have hsmall := hlog.eventually (ho.bound (half_pos (sub_pos.2 hr)))
  obtain ⟨t, ht₁, ht₂, ht₃, ht₄⟩ := (hlow.and (hsmall.and
    ((eventually_ge_atTop T').and (hlog.eventually_gt_atTop 0)))).exists
  have hup := hT' t ht₃
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht₄] at ht₂
  have h2 := (le_abs_self _).trans ht₂
  have h3 : (Real.log t + c * Real.log (Real.log t) + C) / K + 1 =
      1 / K * Real.log t + ((c * Real.log (Real.log t) + C) / K + 1) := by ring
  have h4 : 0 < (r - 1 / K) * Real.log t := mul_pos (sub_pos.2 hr) ht₄
  rw [h3] at hup
  linarith [ht₁.trans hup]

/-- For `κ ≥ 3`, no learner of the anytime class `𝒰_c^any` of [INC-P009, Definition `def:values`],
for the Gaussian family and a set `A` with at least two parameters, is consistent over `𝓗_κ^K`. In
particular KL-UCB-Kurt, which is consistent [INC-P005, Corollary `cor:exact`(ii)], is in no such
class. -/
lemma not_isConsistent_of_mem_uniformClassAnytime [Finite α] [Nontrivial α] [DecidableEq α] {κ : ℝ}
    (hκ : 3 ≤ κ) {A : Set ℝ} (hA : A.Nontrivial) {c : ℝ} {alg : Algorithm Unit α ℝ}
    (h : alg ∈ uniformClassAnytime (gaussianReal 0 1) A c) :
    ¬ IsConsistent alg (productClass fun _ : α ↦ kurtosisLaws κ) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hA.exists_lt
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  obtain ⟨C, T₀, hT₀, h⟩ := h
  set θ : α → ℝ := fun k ↦ if k = a then x else y with hθ
  have ha : θ a < ⨆ k, θ k :=
    lt_of_lt_of_le (by simp [hθ, hab.symm, hxy]) (le_ciSup (Set.finite_range θ).bddAbove b)
  refine not_isConsistent_of_satisfiesPointwiseBoundAnytime hκ ha
    ⟨C, T₀, hT₀, fun t ht ↦ h t ht θ (fun k ↦ ?_) a ha⟩
  simp only [hθ]
  split_ifs <;> assumption

/-! ### Learners that are not given the bound on the kurtosis -/

/-- **Consequence** of [INC-P005, Corollary `cor:exact`(i) and (iii)], stated in the paragraph "Why
`κ` must be known" of [INC-P005, Section `sec:upper`]: let `1 < κ'`, `κ ≤ κ'`, and let `ν ∈ 𝓗_κ^K`
have a sub-optimal arm. A learner consistent over `𝓗_{κ'}^K` has
`liminf_T E R_T / log T ≥ κ' ∑_a Δ_a` on `ν`, in the form `κ' (∑_a Δ_a) log T ≤ E R_T` for all large
`T`: `𝓗_κ ⊆ 𝓗_{κ'}`, and every term of the constant of `𝓗_{κ'}` is more than `κ' Δ_a`. -/
lemma eventually_mul_sum_gap_mul_log_le_regret [Fintype α] [Nontrivial α] {κ κ' : ℝ}
    (hκ' : 1 < κ') (hκκ' : κ ≤ κ') {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hν : ν ∈ productClass fun _ : α ↦ kurtosisLaws κ) (hsub : ∃ a, 0 < gap ν a)
    {alg : Algorithm Unit α ℝ}
    (halg : IsConsistent alg (productClass fun _ : α ↦ kurtosisLaws κ')) :
    ∀ᶠ T : ℕ in atTop, κ' * (∑ a, gap ν a) * Real.log T ≤
      ∫ ω, regret ν IT.action T ω ∂(trajMeasure alg (Environment.bandit ν)) := by
  have hν' : ν ∈ productClass fun _ : α ↦ kurtosisLaws κ' := fun a ↦
    ⟨(hν a).1, (hν a).2.1, (hν a).2.2.1, (hν a).2.2.2.trans hκκ'⟩
  have hK := kurtKinfInfty_pos hκ'
  refine (P005.cstar_lower_bound hκ' hν' hsub).2.2 alg halg _ ?_
  have hsum : ∑ a, gap ν a = ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a), gap ν a :=
    (Finset.sum_filter_of_ne fun _ _ h ↦ lt_of_le_of_ne gap_nonneg (Ne.symm h)).symm
  have hlt : κ' * ∑ a, gap ν a <
      ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a), gap ν a / kurtKinfInfty κ' := by
    rw [hsum, Finset.mul_sum]
    obtain ⟨a, ha⟩ := hsub
    exact Finset.sum_lt_sum_of_nonempty ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩⟩
      fun b hb ↦ (P005.cstar_term_ge hκ' hν' (Finset.mem_filter.1 hb).2).2
  have hpos : 0 < ∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a), gap ν a / kurtKinfInfty κ' :=
    lt_of_le_of_lt (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ gap_nonneg)) hlt
  refine ((ENNReal.ofReal_lt_ofReal_iff hpos).2 hlt).trans_le ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ div_nonneg gap_nonneg hK.le]
  exact Finset.sum_le_sum fun b hb ↦ (P005.cstar_term_ge hκ' hν' (Finset.mem_filter.1 hb).2).1

/-- **Consequence** of [INC-P005, Corollary `cor:exact`(i) and (iii)], stated in the paragraph "Why
`κ` must be known" of [INC-P005, Section `sec:upper`]: a learner consistent over `𝓗_{κ'}^K` for
every `κ' > 1` has `E R_T / log T → ∞` on every instance of every `𝓗_κ^K` with a sub-optimal arm. So
no learner has a logarithmic regret without a known bound on the kurtosis. -/
lemma tendsto_regret_div_log_atTop_of_forall_isConsistent [Finite α] [Nontrivial α] {κ : ℝ}
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ productClass fun _ : α ↦ kurtosisLaws κ)
    (hsub : ∃ a, 0 < gap ν a) {alg : Algorithm Unit α ℝ}
    (halg : ∀ κ' : ℝ, 1 < κ' → IsConsistent alg (productClass fun _ : α ↦ kurtosisLaws κ')) :
    Tendsto (fun T : ℕ ↦ (∫ ω, regret ν IT.action T ω
      ∂(trajMeasure alg (Environment.bandit ν))) / Real.log T) atTop atTop := by
  cases nonempty_fintype α
  have hS : 0 < ∑ a, gap ν a := by
    obtain ⟨a, ha⟩ := hsub
    exact Finset.sum_pos' (fun _ _ ↦ gap_nonneg) ⟨a, Finset.mem_univ a, ha⟩
  have hlog : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun b ↦ ?_
  have hκ' : 1 < max (max κ 2) (b / ∑ a, gap ν a) :=
    one_lt_two.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  filter_upwards [eventually_mul_sum_gap_mul_log_le_regret hκ'
    ((le_max_left _ _).trans (le_max_left _ _)) hν hsub (halg _ hκ'),
    hlog.eventually_gt_atTop 0] with T h1 h2
  rw [le_div_iff₀ h2]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ h2.le) h1
  exact (div_le_iff₀ hS).1 (le_max_right _ _)

end Incognita.StochasticBandits.Relations
