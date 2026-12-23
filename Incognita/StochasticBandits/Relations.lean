/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.KInf
public import Incognita.P004.Optimal
public import Incognita.P005.ExactUpper
public import Incognita.P007.GravesLai
public import Incognita.P007.Kurtosis
public import Incognita.P007.UCB
public import Incognita.P007.Witnesses

/-! # Relations between the asymptotic results of P004, P005 and P007

P007 computes the Graves–Lai constant `C(ν; E)` of an unstructured class and gives general facts on
`𝒦_inf` (LMLExplore's `dInf`); P004 (IMED on semi-bounded laws) and P005 (KL-UCB on laws of bounded
kurtosis) are two models in which the constant is attained. Implications are stated with the
implying results as hypotheses, in the form of their frozen statements.

## Main statements

* `Relations.kinf_affine_of_kurtosis_affine`: [INC-P007, Lemma `lem:kurt`] implies the affine
  invariance of `𝒦_inf` on `𝓗_κ` of P005.
* `Relations.kinf_eq_zero_or_top_of_kinf_semiBounded`: [INC-P007, Lemmas `lem:semi` and
  `lem:kinf-basic`] imply the degenerate values of `𝒦_inf` on `𝒮` of P004.
* `Relations.kinf_semiBounded_mono_of_kinf_mono`: [INC-P007, Lemma `lem:kinf-basic`] implies the
  monotonicity of `𝒦_inf` on `𝒮` of P004.
* `Relations.kinf_semiBounded_le_unit_of_kinf_anti`: within P007, `lem:kinf-basic` implies the
  comparison of the models `𝒮` and `𝒫[0, 1]`.
* `Relations.gravesLai_le_of_tendsto_regret`: a learner consistent on `D^K` whose regret on `ν` is
  at most `L log n + o(log n)` forces `C(ν; D^K) ≤ L` [INC-P007, Corollary `cor:lower`].
* `Relations.gravesLai_unitLaws_le_sum`: with `UCB` as the learner, `C(ν; 𝒫[0, 1]^K) ≤ ∑ 8 / Δ_a`
  for an instance `ν` with a unique optimal arm.
* `Relations.imed_tendsto_gravesLai`, `Relations.klucbKurt_tendsto_gravesLai`: the regret of IMED on
  `(𝒮_r ∖ {δ_1})^K`, `r ≥ 2`, and of KL-UCB on `𝓗_κ^K`, divided by `log T`, tends to the Graves–Lai
  constant of the model. The upper bounds of P004 and P005 meet the lower bound of P007: the
  results are compatible, and the constants are the same.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits LMLExplore.Bandits

open scoped ENNReal Topology

namespace Incognita.StochasticBandits.Relations

/-- Every law of `𝒮` is a probability measure with a finite mean. -/
lemma semiBoundedLaws_subset_finiteMean :
    ∀ Q ∈ semiBoundedLaws, IsProbabilityMeasure Q ∧ Integrable id Q :=
  fun _ hQ ↦ ⟨hQ.1, hQ.2.2⟩

/-- Every law of `𝓗_κ` is a probability measure with a finite mean. -/
lemma kurtosisLaws_subset_finiteMean (κ : ℝ) :
    ∀ Q ∈ kurtosisLaws κ, IsProbabilityMeasure Q ∧ Integrable id Q :=
  fun _ hQ ↦ ⟨hQ.1, have := hQ.1; P007.integrable_id_of_integrable_pow_four hQ.2.1⟩

/-! ### Values of `𝒦_inf` -/

/-- **Implication**: [INC-P007, Lemma `lem:kurt`], `Incognita.P007.kurtosis_affine` (hypothesis
`h`), implies `Incognita.P005.kinf_affine`, with the same hypotheses. -/
lemma kinf_affine_of_kurtosis_affine {κ : ℝ}
    (h : ∀ (c : ℝ) {b : ℝ}, 0 < b → ∀ {P : Measure ℝ} [IsProbabilityMeasure P],
      let φ : ℝ → ℝ := fun x ↦ c + b * x
      (Integrable (fun x ↦ x ^ 4) P → 0 < variance id P → kurtosis (P.map φ) = kurtosis P) ∧
        (P.map φ ∈ kurtosisLaws κ ↔ P ∈ kurtosisLaws κ) ∧
        ∀ μ : ℝ, dInf (kurtosisLaws κ) (P.map φ) (φ μ) = dInf (kurtosisLaws κ) P μ)
    (P : Measure ℝ) [IsProbabilityMeasure P] (c s : ℝ) (hs : 0 < s) (μ : ℝ) :
    dInf (kurtosisLaws κ) (P.map fun x ↦ c + s * x) (c + s * μ) = dInf (kurtosisLaws κ) P μ :=
  (h c hs).2.2 μ

/-- **Implication**: [INC-P007, Lemma `lem:semi`], `Incognita.P007.kinf_semiBounded` (`h`), and
[INC-P007, Lemma `lem:kinf-basic`], `Incognita.P007.kinf_eq_zero` (`h0`), imply
`Incognita.P004.kinf_eq_zero_or_top`, with the same hypotheses. At `μ = m(P) < 1` the bound
`log ((1 - m(P)) / (1 - μ))` of P007 is `0`. -/
lemma kinf_eq_zero_or_top_of_kinf_semiBounded
    (h : ∀ {P : Measure ℝ}, P ∈ semiBoundedLaws → ∀ μ : ℝ,
      (dInf semiBoundedLaws P μ = ⊤ ↔ 1 ≤ μ) ∧
        (∫ x, id x ∂P ≤ μ → μ < 1 → dInf semiBoundedLaws P μ ≤
          ENNReal.ofReal (Real.log ((1 - ∫ x, id x ∂P) / (1 - μ)))))
    (h0 : ∀ {D : Set (Measure ℝ)}, (∀ Q ∈ D, IsProbabilityMeasure Q ∧ Integrable id Q) →
      ∀ {P : Measure ℝ} [IsProbabilityMeasure P], P ∈ D → ∀ {μ : ℝ}, μ < ∫ x, id x ∂P →
        dInf D P μ = 0)
    {P : Measure ℝ} (hP : P ∈ semiBoundedLaws) {μ : ℝ} :
    ((μ < ∫ x, id x ∂P ∨ (∫ x, id x ∂P = μ ∧ μ < 1)) → dInf semiBoundedLaws P μ = 0) ∧
      (1 ≤ μ → dInf semiBoundedLaws P μ = ⊤) := by
  have := hP.1
  refine ⟨?_, (h hP μ).1.2⟩
  rintro (hlt | ⟨heq, h1⟩)
  · exact h0 semiBoundedLaws_subset_finiteMean hP hlt
  · have hle := (h hP μ).2 heq.le h1
    rw [heq, div_self (sub_pos.2 h1).ne', Real.log_one, ENNReal.ofReal_zero] at hle
    exact nonpos_iff_eq_zero.1 hle

/-- **Implication**: [INC-P007, Lemma `lem:kinf-basic`], `Incognita.P007.kinf_mono` (`h`), implies
`Incognita.P004.kinf_mono`, its case `D = 𝒮`. -/
lemma kinf_semiBounded_mono_of_kinf_mono
    (h : ∀ {D : Set (Measure ℝ)}, (∀ Q ∈ D, IsProbabilityMeasure Q ∧ Integrable id Q) →
      ∀ {P : Measure ℝ} [IsProbabilityMeasure P] {μ μ' : ℝ}, μ ≤ μ' → dInf D P μ ≤ dInf D P μ')
    {P : Measure ℝ} (hP : P ∈ semiBoundedLaws) {μ' μ : ℝ} (hμ : μ' ≤ μ) :
    dInf semiBoundedLaws P μ' ≤ dInf semiBoundedLaws P μ :=
  have := hP.1
  h semiBoundedLaws_subset_finiteMean hμ

/-- **Implication**: [INC-P007, Lemma `lem:kinf-basic`], `Incognita.P007.kinf_anti` (`h`), implies
`Incognita.P007.kinf_semiBounded_le_unit`, since `𝒫[0, 1] ⊆ 𝒮`. -/
lemma kinf_semiBounded_le_unit_of_kinf_anti
    (h : ∀ {D D' : Set (Measure ℝ)}, (∀ Q ∈ D, IsProbabilityMeasure Q ∧ Integrable id Q) →
      (∀ Q ∈ D', IsProbabilityMeasure Q ∧ Integrable id Q) → D ⊆ D' →
      ∀ {P : Measure ℝ} [IsProbabilityMeasure P] (μ : ℝ), dInf D' P μ ≤ dInf D P μ)
    {P : Measure ℝ} (hP : P ∈ BatchedBandits.unitLaws) (μ : ℝ) :
    dInf semiBoundedLaws P μ ≤ dInf BatchedBandits.unitLaws P μ :=
  have := hP.1
  h P007.unitLaws_subset_finiteMean semiBoundedLaws_subset_finiteMean
    unitLaws_subset_semiBoundedLaws μ

/-! ### The Graves–Lai constant and the regret of learners -/

variable {α : Type*} [Fintype α] [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {ν : Kernel α ℝ} [IsMarkovKernel ν] {aStar : α}

/-- **Upper bounds on the Graves–Lai constant from learners** [INC-P007, Corollary `cor:lower`,
read backwards]: if a learner is consistent on `D^K` and its regret on `ν` is eventually at most
`u n` with `u n / log n → L`, then `C(ν; D^K) ≤ L`. -/
lemma gravesLai_le_of_tendsto_regret {D : Set (Measure ℝ)}
    (hD : ∀ Q ∈ D, IsProbabilityMeasure Q ∧ Integrable id Q) {alg : Algorithm Unit α ℝ}
    (halg : IsConsistent alg (productClass fun _ : α ↦ D)) (hν : ν ∈ productClass fun _ : α ↦ D)
    (haStar : ∀ a ≠ aStar, 0 < gap ν a) {u : ℕ → ℝ} {L : ℝ}
    (hu : ∀ᶠ n : ℕ in atTop,
      ∫ ω, regret ν IT.action n ω ∂(trajMeasure alg (Environment.bandit ν)) ≤ u n)
    (hL : Tendsto (fun n : ℕ ↦ u n / Real.log n) atTop (𝓝 L)) :
    gravesLai (productClass fun _ : α ↦ D) ν ≤ ENNReal.ofReal L := by
  refine le_of_forall_lt fun x hx ↦ ?_
  by_contra hLx
  rw [not_lt] at hLx
  -- a real `c > L` with `ofReal c` below the constant
  obtain ⟨y, hxy, hy⟩ := exists_between hx
  have hytop : y ≠ ⊤ := (hy.trans_le le_top).ne
  have hLy : L < y.toReal := by
    have h1 : ENNReal.ofReal L < y := hLx.trans_lt hxy
    by_contra hle
    refine absurd h1 (not_lt.2 ?_)
    rw [← ENNReal.ofReal_toReal hytop]
    exact ENNReal.ofReal_le_ofReal (not_lt.1 hle)
  have hlow := P007.lower_bound_gravesLai hD halg hν haStar (c := y.toReal)
    (by rwa [ENNReal.ofReal_toReal hytop])
  have hge : ∀ᶠ n : ℕ in atTop, y.toReal ≤ u n / Real.log n := by
    filter_upwards [hlow, hu, eventually_ge_atTop 2] with n h1 h2 hn
    rw [le_div_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))]
    exact h1.trans h2
  exact absurd (ge_of_tendsto hL hge) (not_le.2 hLy)

/-- **The constant of the bounded model is at most `∑ 8 / Δ_a`**: `UCB` is consistent on
`𝒫[0, 1]^K` and has `E[N_a(T)] ≤ 8 log T / Δ_a² + O(1)` [INC-P007, Proposition `prop:ucb`], so
[INC-P007, Corollary `cor:lower`] bounds the constant at an instance with a unique optimal arm. The
two results are compatible: Pinsker's inequality gives the smaller bound `∑ 1 / (2 Δ_a)`. -/
lemma gravesLai_unitLaws_le_sum (hν : ν ∈ productClass fun _ : α ↦ BatchedBandits.unitLaws)
    (haStar : ∀ a ≠ aStar, 0 < gap ν a) :
    gravesLai (productClass fun _ : α ↦ BatchedBandits.unitLaws) ν ≤
      ENNReal.ofReal (∑ a ∈ Finset.univ.filter (fun a ↦ 0 < gap ν a), 8 / gap ν a) := by
  classical
  have halg : IsHoeffdingUCB (hoeffdingUCB : Algorithm Unit α ℝ) := isHoeffdingUCB_hoeffdingUCB
  set S := Finset.univ.filter (fun a ↦ 0 < gap ν a)
  set B := ∑ a ∈ S, (2 / gap ν a + 5 / 4 * gap ν a)
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine gravesLai_le_of_tendsto_regret (u := fun n ↦ (∑ a ∈ S, 8 / gap ν a) * Real.log n + B)
    P007.unitLaws_subset_finiteMean
    (P007.ucb_isConsistent halg).1 hν haStar ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [integral_regret_eq_sum_gap_mul_integral_pullCount
      (IT.isAlgEnvSeq_trajMeasure hoeffdingUCB (Environment.bandit ν)).measurable_action,
      ← Finset.sum_subset (Finset.filter_subset (fun a ↦ 0 < gap ν a) _) fun a _ ha ↦ by
        rw [le_antisymm (not_lt.1 (by simpa using ha)) gap_nonneg, zero_mul],
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have hpos : 0 < gap ν a := (Finset.mem_filter.1 ha).2
    refine (mul_le_mul_of_nonneg_left (P007.ucb_pullCount_le halg hν hpos hn) hpos.le).trans_eq ?_
    field_simp
    ring
  · have h : Tendsto (fun n : ℕ ↦ (∑ a ∈ S, 8 / gap ν a) + B / Real.log n) atTop
        (𝓝 ((∑ a ∈ S, 8 / gap ν a) + 0)) := tendsto_const_nhds.add (hlog.const_div_atTop B)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    field_simp

/-- **P004 meets P007**: for `r ≥ 2` and an instance `ν` of `(𝒮_r ∖ {δ_1})^K` with a unique optimal
arm, the regret of IMED divided by `log T` tends to the Graves–Lai constant of the model. The limit
of [INC-P004, Corollary `cor:optimal`] is the constant of [INC-P007, Corollary `cor:lower`]. -/
lemma imed_tendsto_gravesLai [DecidableEq α] {r : ℝ} (hr : 2 ≤ r)
    (hν : ν ∈ productClass fun _ : α ↦ semiBoundedMomentLaws r \ {Measure.dirac 1})
    (haStar : ∀ a ≠ aStar, 0 < gap ν a) {alg : Algorithm Unit α ℝ} (halg : IsIMED alg) :
    Tendsto (fun T : ℕ ↦ (∫ ω, regret ν IT.action T ω
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log T) atTop
      (𝓝 (gravesLai (productClass fun _ : α ↦ semiBoundedMomentLaws r \ {Measure.dirac 1})
        ν).toReal) := by
  have hm : (⨆ a, ∫ x, id x ∂(ν a)) < 1 := P004.best_mean_lt_one hr hν
  have hνS : ν ∈ productClass fun _ : α ↦ semiBoundedLaws := fun a ↦ (hν a).1.1
  have hpos : ∀ a, 0 < gap ν a → dInf semiBoundedLaws (ν a) (⨆ b, ∫ x, id x ∂(ν b)) ≠ 0 :=
    fun a ha ↦ (P004.main_constants hνS hm (gap_eq_zero_of_unique haStar)
      ⟨(hν aStar).1.1, (P004.semiBoundedMomentLaws_anti (by norm_num) hr (hν aStar).1).2⟩
      ha).1.ne'
  have hD : ∀ Q ∈ semiBoundedMomentLaws r \ {Measure.dirac 1},
      IsProbabilityMeasure Q ∧ Integrable id Q :=
    fun Q hQ ↦ semiBoundedLaws_subset_finiteMean Q hQ.1.1
  rw [P007.gravesLai_productClass (fun _ ↦ hD) hν haStar,
    ENNReal.toReal_sum fun a ha ↦ ?_]
  · convert P004.imed_tendsto_regret hr hν halg using 3 with a ha
    rw [P004.kinf_moment_class (by linarith) (hν a) hm, ENNReal.toReal_div,
      ENNReal.toReal_ofReal gap_nonneg]
  · rw [P004.kinf_moment_class (by linarith) (hν a) hm]
    exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (hpos a (Finset.mem_filter.1 ha).2)

/-- **P005 meets P007**: for `κ > 1` and an instance `ν` of `𝓗_κ^K` with a unique optimal arm, the
regret of KL-UCB for `𝓗_κ` divided by `log T` tends to the Graves–Lai constant of the model. The
limit of `Incognita.P005.klucbKurt_tendsto_regret` is the constant of
[INC-P007, Corollary `cor:lower`]. -/
lemma klucbKurt_tendsto_gravesLai [DecidableEq α] {κ : ℝ} (hκ : 1 < κ)
    (hν : ν ∈ productClass fun _ : α ↦ kurtosisLaws κ) (haStar : ∀ a ≠ aStar, 0 < gap ν a)
    {alg : Algorithm Unit α ℝ} (halg : IsKLUCBKurt κ alg) :
    Tendsto (fun T : ℕ ↦ (∫ ω, regret ν IT.action T ω
        ∂(trajMeasure alg (Environment.bandit ν))) / Real.log T) atTop
      (𝓝 (gravesLai (productClass fun _ : α ↦ kurtosisLaws κ) ν).toReal) := by
  obtain ⟨a, ha⟩ := exists_ne aStar
  rw [P007.gravesLai_productClass (fun _ ↦ kurtosisLaws_subset_finiteMean κ) hν haStar]
  exact (P005.klucbKurt_tendsto_regret hκ hν ⟨a, haStar a ha⟩ halg).2

end Incognita.StochasticBandits.Relations
