/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.DriftSets
public import Incognita.TransferBandits.LawDriftChecks
public import Incognita.TransferBandits.LawDriftMeasure
public import Incognita.TransferBandits.SourceClasses
public import Incognita.TransferBandits.UnitDriftChecks
public import Incognita.TransferBandits.UnitGridConstant
public import LMLExplore.EValues.MultipleTesting.Rounding.Scheme
public import LMLExplore.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-! # The objects of [INC-P013, sec:setting] and the existing notions of the library

Known cases (AGENTS.md §6.4) that relate the definitions of `Incognita.TransferBandits.UnitDrift`
and `Incognita.TransferBandits.UnitRounding` to the closest declarations of the library and of its
dependencies.

* `unitIpm_unitTvClass_eq_tvDist_div_two`: on laws of `[0, 1]`, `d_𝓕` for the total variation is
  half of Mathlib's `tvDist`, which takes values in `[0, 2]`.
* `unitIpm_unitW1Class_eq_toReal_wassersteinEDist`: on laws of `[0, 1]`, `d_𝓕` for `W₁` is Tau
  Ceti's `wassersteinEDist 1` (by Kantorovich–Rubinstein duality).
* `unitIpm_eq_ipm_lawVec`: on laws carried by a finite set `S`, `d_𝓕` is the metric `ipm` of
  [INC-P002] between their vectors, for the restrictions to `S` of the test functions.
* `unitDriftClass_unitMeanClass`: for the mean gap, `Θ` is `strictMeanBand L` of [INC-P008].
* `isConsistentAgainst_iff_isConsistentOnSizes` and `IsConsistentOn.isConsistentOnSizes`:
  `IsConsistentOnSizes` against the consistency classes of [INC-P010] and [INC-P008].
* `unitProgramme_le_programme`, `driftConstant_le_unitDriftConstant`: for two laws carried by a
  finite `S ⊆ [0, 1]`, the programme `J_a(x, c)` is at most that of [INC-P002] on `S`, and the
  constant `D_a(c)` at least that of [INC-P002].
* `unitProgramme_zero_right`: `J_a(x, 0) = x 𝒦_inf(ν_a, μ⋆)` for `x > 0`, with LMLExplore's
  `kInfUpper` for `𝒦_inf`.
* `roundLaw_compl_unitGrid` (`P ρ_M` is carried by `S_M`), `unitGridProgramme_eq_iInf` and
  `unitGridKs_eq_iInf`: the grid programme and the grid divergence, defined with the objects of
  [INC-P002] on `S_M`, are the infima of [INC-P013, def:constant-M] over laws carried by `S_M`.
* `ofReal_roundPoint_eq_stochasticRound`: `r_M(x, w)` is LMLExplore's `stochasticRound` between the
  two neighbours of `x` on the grid, except at `w = M x - j`, where one uses `<` and the other `≤`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter InformationTheory LMLExplore.Identification

open scoped ENNReal Topology

namespace Incognita.TransferBandits

/-! ### Integral probability metrics -/

section Ipm

variable {P Q : Measure ℝ}

/-- The integral of a test function of the total variation against a law on `[0, 1]` is in
`[0, 1]`. -/
lemma integral_mem_Icc_of_mem_unitTvClass [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : f ∈ unitTvClass) :
    ∫ x, f x ∂P ∈ Set.Icc (0 : ℝ) 1 := by
  have h : ∀ᵐ x ∂P, f x ∈ Set.Icc (0 : ℝ) 1 := hP.mono hf.2
  exact (convex_Icc 0 1).integral_mem isClosed_Icc h
    (Integrable.of_mem_Icc 0 1 hf.1.aemeasurable h)

/-- For a set of test functions with values in `[0, 1]` on `[0, 1]`, the supremum `d_𝓕(P, Q)` of
two laws on `[0, 1]` is that of a set bounded by `1`. -/
lemma bddAbove_range_abs_integral_sub [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hQ : ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1)
    {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ⊆ unitTvClass) :
    BddAbove (Set.range fun f : 𝓕 ↦ |∫ x, (f : ℝ → ℝ) x ∂P - ∫ x, (f : ℝ → ℝ) x ∂Q|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨f, rfl⟩
  have h1 := integral_mem_Icc_of_mem_unitTvClass hP (h𝓕 f.property)
  have h2 := integral_mem_Icc_of_mem_unitTvClass hQ (h𝓕 f.property)
  exact abs_sub_le_iff.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩

/-- Known case: for two laws on `[0, 1]`, `d_𝓕` with the test functions of the total variation is
`sup_A |P(A) - Q(A)|`, half of Mathlib's `tvDist` (which takes values in `[0, 2]`). -/
lemma unitIpm_unitTvClass_eq_tvDist_div_two [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) (hQ : ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1) :
    unitIpm unitTvClass P Q = tvDist P Q / 2 := by
  have huniv : P Set.univ = Q Set.univ := by simp
  refine le_antisymm (Real.iSup_le (fun f ↦ ?_) (div_nonneg tvDist_nonneg zero_le_two)) ?_
  · have h := abs_integral_sub_integral_le_mul_tvDist_of_mem_Icc huniv
      f.property.1.aestronglyMeasurable f.property.1.aestronglyMeasurable
      (hP.mono f.property.2) (hQ.mono f.property.2)
    linarith
  · -- the indicator of a measurable event is a test function
    have h := tvDist_le_two_mul_of_forall_measureReal_le_add huniv
      (c := unitIpm unitTvClass P Q) fun s hs ↦ ?_
    · linarith
    have hmem : s.indicator (1 : ℝ → ℝ) ∈ unitTvClass :=
      ⟨measurable_one.indicator hs, fun x _ ↦
        ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x,
          Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x⟩⟩
    have hle := le_ciSup (bddAbove_range_abs_integral_sub hP hQ subset_rfl) ⟨_, hmem⟩
    simp only [integral_indicator_one hs] at hle
    have := (le_abs_self _).trans hle
    unfold unitIpm
    linarith

/-- Known case: for two laws on `[0, 1]`, `d_𝓕` with the test functions of `W₁` is Tau Ceti's
`1`-Wasserstein distance on `ℝ`. By Kantorovich–Rubinstein duality, the latter is a supremum over
the `1`-Lipschitz functions on `ℝ`: such a function minus its minimum on `[0, 1]` is a test
function, and a test function composed with the projection onto `[0, 1]` is `1`-Lipschitz on `ℝ`. -/
lemma unitIpm_unitW1Class_eq_toReal_wassersteinEDist [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1)
    (hQ : ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1) :
    unitIpm unitW1Class P Q = (TauCeti.wassersteinEDist 1 P Q).toReal := by
  have hbdd := bddAbove_range_abs_integral_sub hP hQ (𝓕 := unitW1Class) fun f hf ↦ ⟨hf.1, hf.2.1⟩
  have hmP : TauCeti.HasFiniteMoment 1 P :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (Metric.isBounded_Icc 0 1) hP
  have hmQ : TauCeti.HasFiniteMoment 1 Q :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (Metric.isBounded_Icc 0 1) hQ
  -- `W₁ ≤ d_𝓕`
  have hle : TauCeti.wassersteinEDist 1 P Q ≤ ENNReal.ofReal (unitIpm unitW1Class P Q) := by
    rw [TauCeti.wassersteinEDist_one_eq_iSup hmP hmQ]
    refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one)
      (hf.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
    have hmem : (fun x ↦ f x - f x₀) ∈ unitW1Class := by
      refine ⟨hf.continuous.measurable.sub_const _, fun x hx ↦ ⟨sub_nonneg.2 (hmin hx), ?_⟩,
        LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
      · have h1 := hf.dist_le_mul x x₀
        rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h1
        exact (le_abs_self _).trans (h1.trans
          (abs_sub_le_iff.2 ⟨by linarith [hx.2, hx₀.1], by linarith [hx.1, hx₀.2]⟩))
      · simpa [Real.dist_eq] using hf.dist_le_mul x y
    have h := (le_abs_self _).trans (le_ciSup hbdd ⟨_, hmem⟩)
    simp only [integral_sub (hmP.integrable_of_lipschitzWith hf) (integrable_const _),
      integral_sub (hmQ.integrable_of_lipschitzWith hf) (integrable_const _), integral_const,
      probReal_univ, sub_sub_sub_cancel_right] at h
    exact h
  have htop : TauCeti.wassersteinEDist 1 P Q ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine le_antisymm (Real.iSup_le (fun f ↦ ?_) ENNReal.toReal_nonneg)
    (ENNReal.toReal_le_of_le_ofReal (Real.iSup_nonneg fun _ ↦ abs_nonneg _) hle)
  -- `d_𝓕 ≤ W₁`
  obtain ⟨f, hf⟩ := f
  set g : ℝ → ℝ := fun x ↦ f (Set.projIcc 0 1 zero_le_one x) with hg_def
  have hg : LipschitzWith 1 g := by
    have h := (lipschitzOnWith_iff_restrict.1 hf.2.2).comp (LipschitzWith.projIcc zero_le_one)
    rwa [one_mul] at h
  have hint (R : Measure ℝ) (hR : ∀ᵐ x ∂R, x ∈ Set.Icc (0 : ℝ) 1) :
      ∫ x, f x ∂R = ∫ x, g x ∂R :=
    integral_congr_ae (hR.mono fun x hx ↦ by simp [hg_def, Set.projIcc_of_mem zero_le_one hx])
  have key (h : ℝ → ℝ) (hh : LipschitzWith 1 h) :
      ∫ x, h x ∂P - ∫ x, h x ∂Q ≤ (TauCeti.wassersteinEDist 1 P Q).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal htop).1
      (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hh
        (hmP.integrable_of_lipschitzWith hh) (hmQ.integrable_of_lipschitzWith hh))
  have h1 := key g hg
  have h2 := key (fun x ↦ -g x) hg.neg
  simp only [integral_neg] at h2
  simp only [hint P hP, hint Q hQ]
  exact abs_sub_le_iff.2 ⟨h1, by linarith⟩

/-- The integral of any function against a finite measure carried by a finite set `S` is the sum
of its values weighted by the vector `lawVec S P` of [INC-P002]. -/
lemma integral_eq_sum_mul_lawVec {S : Finset ℝ} [IsFiniteMeasure P] (hP : P (↑S : Set ℝ)ᶜ = 0)
    (f : ℝ → ℝ) : ∫ x, f x ∂P = ∑ y : S, f y * lawVec S P y := by
  have hrestr : P.restrict (↑S : Set ℝ) = P :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hP)
  have hint : IntegrableOn f (↑S : Set ℝ) P := by
    rw [← Set.biUnion_of_singleton (↑S : Set ℝ)]
    exact (integrableOn_finset_iUnion (s := S)).mpr fun y _ ↦ integrableOn_singleton
  conv_lhs => rw [← hrestr]
  rw [setIntegral_finset S hint, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _

/-- Known case: for two laws carried by a finite set `S`, `d_𝓕` is the integral probability metric
`ipm` of [INC-P002, def:ipm] between their vectors, for the restrictions to `S` of the test
functions of `𝓕`. -/
lemma unitIpm_eq_ipm_lawVec {S : Finset ℝ} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : P (↑S : Set ℝ)ᶜ = 0) (hQ : Q (↑S : Set ℝ)ᶜ = 0) (𝓕 : Set (ℝ → ℝ)) :
    unitIpm 𝓕 P Q = ipm ((fun f (y : S) ↦ f y) '' 𝓕) (lawVec S P) (lawVec S Q) := by
  unfold unitIpm ipm
  rw [← (Set.imageFactorization_surjective (f := fun (f : ℝ → ℝ) (y : S) ↦ f y)
    (s := 𝓕)).iSup_comp]
  refine iSup_congr fun f ↦ ?_
  rw [integral_eq_sum_mul_lawVec hP, integral_eq_sum_mul_lawVec hQ, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, Set.imageFactorization]

end Ipm

/-! ### The class `Θ` and consistency -/

section Consistency

variable {α : Type*} [MeasurableSpace α]

/-- Known case: for the mean gap, the class `Θ` is the two-sided strict drift set `𝒫^<_L` of
[INC-P008, def:drift]. -/
lemma unitDriftClass_unitMeanClass (L : α → ℝ) :
    unitDriftClass unitMeanClass L = strictMeanBand L := by
  ext p
  simp [unitDriftClass, strictMeanBand, unitIpm_unitMeanClass, TwoSidedDriftBound]

/-- An arm is suboptimal (`μ_a < μ⋆`) exactly when some arm has a larger mean. -/
lemma lt_bestMean_iff [Finite α] (ν : Kernel α ℝ) (a : α) :
    (ν a)[id] < bestMean ν ↔ ∃ b, (ν a)[id] < (ν b)[id] :=
  have : Nonempty α := ⟨a⟩
  lt_ciSup_iff (Set.finite_range _).bddAbove

/-- Known case: on the band `𝒫_L` of [INC-P003], `IsConsistentOnSizes` is the consistency of
[INC-P010, def:classes] against the single source strategy with the deterministic sizes `N'`. -/
lemma isConsistentAgainst_iff_isConsistentOnSizes [Finite α] (L : α → ℝ) (N' : ℕ → α → ℕ)
    (π : TransferAlgorithm α) :
    IsConsistentAgainst L {fun T ↦ constSize (N' T)} π ↔
      IsConsistentOnSizes (meanBand L) N' π := by
  simp only [IsConsistentAgainst, IsConsistentOnSizes, Set.mem_singleton_iff, forall_eq,
    lt_bestMean_iff]

/-- Known case: a learner of the class `𝒞(ℐ)` of [INC-P008, def:class], consistent on `ℐ` against
every source strategy, is consistent on `ℐ` for every sequence of deterministic sizes. -/
lemma IsConsistentOn.isConsistentOnSizes {I : Set (Kernel α ℝ × Kernel α ℝ)}
    {π : TransferAlgorithm α} (h : IsConsistentOn I π) (N' : ℕ → α → ℕ) :
    IsConsistentOnSizes I N' π :=
  fun ν ν' hνν' a ha ↦
    have : Nonempty α := ⟨a⟩
    h ν ν' hνν' _ (fun T ↦ isSizeRule_constSize (N' T)) a (exists_lt_of_lt_ciSup ha)

end Consistency

/-! ### The programme and the constant -/

section Programme

/-- A law carried by a finite set `S ⊆ [0, 1]` is a law of `𝒫`. -/
lemma mem_unitIntervalLaws_of_compl_eq_zero {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1)
    {Q : ProbabilityMeasure ℝ} (hQ : (Q : Measure ℝ) (↑S : Set ℝ)ᶜ = 0) :
    Q ∈ unitIntervalLaws := by
  have h : ∀ᵐ x ∂(Q : Measure ℝ), x ∈ (↑S : Set ℝ) := by rw [ae_iff]; exact hQ
  exact mem_unitIntervalLaws_iff.2 (h.mono fun x hx ↦ hS x hx)

/-- Every probability vector on `S` is the vector of a probability measure carried by `S`. -/
lemma exists_probabilityMeasure_lawVec_eq {S : Finset ℝ} {q : S → ℝ} (hq : q ∈ probVecs S) :
    ∃ Q : ProbabilityMeasure ℝ, (Q : Measure ℝ) (↑S : Set ℝ)ᶜ = 0 ∧ lawVec S Q = q :=
  ⟨⟨_, isProbabilityMeasure_sum_smul_dirac hq⟩, sum_smul_dirac_compl q,
    lawVec_sum_smul_dirac hq.1⟩

variable {P P' : Measure ℝ}

/-- Relation with [INC-P002, def:constant]: for two laws carried by a finite set `S ⊆ [0, 1]`, the
programme `J_a(x, c)` is at most the programme of [INC-P002] on `S` between their vectors, for the
restrictions to `S` of the test functions. It is an inequality because the alternatives on `[0, 1]`
include those on `S`. -/
lemma unitProgramme_le_programme {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (hP : P (↑S : Set ℝ)ᶜ = 0)
    (hP' : P' (↑S : Set ℝ)ᶜ = 0) (𝓕 : Set (ℝ → ℝ)) (l μ x c : ℝ) :
    unitProgramme 𝓕 l P P' μ x c ≤
      programme ((fun f (y : S) ↦ f y) '' 𝓕) l (lawVec S P) (lawVec S P') μ x c := by
  refine le_iInf₂ fun ⟨q, q'⟩ ⟨hq, hq', hm, hd⟩ ↦ ?_
  obtain ⟨Q, hQ, rfl⟩ := exists_probabilityMeasure_lawVec_eq hq
  obtain ⟨Q', hQ', rfl⟩ := exists_probabilityMeasure_lawVec_eq hq'
  have hmem : (Q, Q') ∈ unitAltPairs 𝓕 l μ :=
    ⟨mem_unitIntervalLaws_of_compl_eq_zero hS hQ, mem_unitIntervalLaws_of_compl_eq_zero hS hQ',
      by rw [integral_id_eq_vecMean hQ]; exact hm, by rw [unitIpm_eq_ipm_lawVec hQ hQ']; exact hd⟩
  refine (iInf₂_le (Q, Q') hmem).trans_eq ?_
  rw [klDiv_eq_vecKL hP, klDiv_eq_vecKL hP']

/-- Relation with [INC-P002, def:constant]: for two laws carried by a finite set `S ⊆ [0, 1]`, the
constant `D_a(c)` is at least that of [INC-P002] on `S`, when the set of its infimum is nonempty
(as for a suboptimal arm). With `P = ν a`, `P' = ν' a`, `l = L a` and `μ = bestMean ν`, this is by
definition the inequality between `armConstant` and `unitArmConstant`. -/
lemma driftConstant_le_unitDriftConstant {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (hP : P (↑S : Set ℝ)ᶜ = 0)
    (hP' : P' (↑S : Set ℝ)ᶜ = 0) (𝓕 : Set (ℝ → ℝ)) (l μ c : ℝ)
    (hne : {x : ℝ | 0 < x ∧ 1 ≤ unitProgramme 𝓕 l P P' μ x c}.Nonempty) :
    driftConstant ((fun f (y : S) ↦ f y) '' 𝓕) l (lawVec S P) (lawVec S P') μ c ≤
      unitDriftConstant 𝓕 l P P' μ c :=
  csInf_le_csInf ⟨0, fun _ hx ↦ hx.1.le⟩ hne fun x hx ↦
    ⟨hx.1, hx.2.trans (unitProgramme_le_programme hS hP hP' 𝓕 l μ x c)⟩

/-- Known case [INC-P013, remark after def:constant]: without source data, `J_a(x, 0)` is
`x 𝒦_inf(ν_a, μ⋆)` for `x > 0`, where `𝒦_inf(P, μ)`, the infimum of `KL(P, Q)` over the laws `Q` on
`[0, 1]` of mean at least `μ`, is LMLExplore's `kInfUpper` over `unitIntervalLaws`. (At `x = 0` and
`μ > 1` the left side is `∞` and the right side `0 · ∞ = 0`.) -/
lemma unitProgramme_zero_right (𝓕 : Set (ℝ → ℝ)) {l x : ℝ} (hl : 0 ≤ l) (hx : 0 < x)
    (P : ProbabilityMeasure ℝ) (P' : Measure ℝ) (μ : ℝ) :
    unitProgramme 𝓕 l P P' μ x 0 =
      ENNReal.ofReal x * kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) P μ := by
  have hx0 : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.2 hx).ne'
  simp only [unitProgramme, kInfUpper_def, ENNReal.ofReal_zero, zero_mul, add_zero,
    ENNReal.mul_iInf_of_ne hx0 ENNReal.ofReal_ne_top]
  refine le_antisymm (le_iInf₂ fun Q hQ ↦ ?_) (le_iInf₂ fun p hp ↦ ?_)
  · -- the pair `(Q, Q)` is an alternative pair
    exact iInf₂_le (Q, Q) ⟨hQ.1, hQ.1, hQ.2, (unitIpm_self 𝓕 _).trans_le hl⟩
  · exact iInf₂_le p.1 ⟨hp.1, hp.2.2.1⟩

end Programme

/-! ### The constants on the grid -/

section Grid

variable (M : ℕ) (P P' : Measure ℝ)

/-- The rounded law `P ρ_M` is carried by the grid `S_M`. -/
lemma roundLaw_compl_unitGrid : roundLaw M P (↑(unitGrid M) : Set ℝ)ᶜ = 0 := by
  rw [roundLaw, Measure.map_apply (measurable_roundPoint M) (unitGrid M).measurableSet.compl]
  convert measure_empty (μ := P.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
  exact Set.eq_empty_of_forall_notMem fun p hp ↦ hp (roundPoint_mem_unitGrid M p.1 p.2)

/-- The points of the grid `S_M` are in `[0, 1]`. -/
lemma mem_Icc_of_mem_unitGrid {y : ℝ} (hy : y ∈ unitGrid M) : y ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
  have hi' : (i : ℝ) ≤ M := Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  exact ⟨by positivity, div_le_one_of_le₀ hi' (Nat.cast_nonneg M)⟩

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- Known case: `J^(M)_a(x, c)` as written in [INC-P013, def:constant-M], an infimum over the
alternative pairs of laws on `[0, 1]` that are carried by `S_M`. -/
lemma unitGridProgramme_eq_iInf (𝓕 : Set (ℝ → ℝ)) (l μ x c : ℝ) :
    unitGridProgramme M 𝓕 l P P' μ x c =
      ⨅ p ∈ {p ∈ unitAltPairs 𝓕 l μ | (p.1 : Measure ℝ) (↑(unitGrid M) : Set ℝ)ᶜ = 0 ∧
        (p.2 : Measure ℝ) (↑(unitGrid M) : Set ℝ)ᶜ = 0},
        ENNReal.ofReal x * klDiv (roundLaw M P) p.1 +
          ENNReal.ofReal c * klDiv (roundLaw M P') p.2 := by
  have := isProbabilityMeasure_roundLaw M P
  have := isProbabilityMeasure_roundLaw M P'
  have hcost (Q Q' : ProbabilityMeasure ℝ) := congrArg₂ (· + ·)
    (congrArg (ENNReal.ofReal x * ·) (klDiv_eq_vecKL (Q := Q) (roundLaw_compl_unitGrid M P)))
    (congrArg (ENNReal.ofReal c * ·) (klDiv_eq_vecKL (Q := Q') (roundLaw_compl_unitGrid M P')))
  refine le_antisymm (le_iInf₂ fun ⟨Q, Q'⟩ ⟨⟨_, _, hm, hd⟩, hQ, hQ'⟩ ↦ ?_)
    (le_iInf₂ fun ⟨q, q'⟩ ⟨hq, hq', hm, hd⟩ ↦ ?_)
  · refine (iInf₂_le (lawVec _ Q, lawVec _ Q') ⟨lawVec_mem_probVecs hQ, lawVec_mem_probVecs hQ',
      ?_, ?_⟩).trans_eq (hcost Q Q').symm
    · rwa [← integral_id_eq_vecMean hQ]
    · rwa [← unitIpm_eq_ipm_lawVec hQ hQ']
  · obtain ⟨Q, hQ, rfl⟩ := exists_probabilityMeasure_lawVec_eq hq
    obtain ⟨Q', hQ', rfl⟩ := exists_probabilityMeasure_lawVec_eq hq'
    have hS := fun y ↦ mem_Icc_of_mem_unitGrid M (y := y)
    exact (iInf₂_le (Q, Q') ⟨⟨mem_unitIntervalLaws_of_compl_eq_zero hS hQ,
      mem_unitIntervalLaws_of_compl_eq_zero hS hQ', by rwa [integral_id_eq_vecMean hQ],
      by rwa [unitIpm_eq_ipm_lawVec hQ hQ']⟩, hQ, hQ'⟩).trans_eq (hcost Q Q')

/-- Known case: `𝒦^(M)_a` as written in [INC-P013, def:constant-M], an infimum over the laws carried
by `S_M` of mean at least `μ`. -/
lemma unitGridKs_eq_iInf (μ : ℝ) :
    unitGridKs M P μ =
      ⨅ Q ∈ {Q : ProbabilityMeasure ℝ | (Q : Measure ℝ) (↑(unitGrid M) : Set ℝ)ᶜ = 0 ∧
        μ ≤ (Q : Measure ℝ)[id]}, klDiv (roundLaw M P) Q := by
  have := isProbabilityMeasure_roundLaw M P
  refine le_antisymm (le_iInf₂ fun Q ⟨hQ, hm⟩ ↦ ?_) (le_iInf₂ fun q ⟨hq, hm⟩ ↦ ?_)
  · rw [klDiv_eq_vecKL (roundLaw_compl_unitGrid M P)]
    exact iInf₂_le (lawVec _ Q) ⟨lawVec_mem_probVecs hQ, by rwa [← integral_id_eq_vecMean hQ]⟩
  · obtain ⟨Q, hQ, rfl⟩ := exists_probabilityMeasure_lawVec_eq hq
    rw [← klDiv_eq_vecKL (roundLaw_compl_unitGrid M P)]
    exact iInf₂_le Q ⟨hQ, by rwa [integral_id_eq_vecMean hQ]⟩

end Grid

/-! ### The rounding -/

/-- Known case: for `x ≥ 0`, with `j = min(⌊M x⌋, M - 1)`, the rounding `r_M(x, w)` is LMLExplore's
stochastic rounding of `x` between the grid points `j / M` and `(j + 1) / M` with the same `w`,
except at `w = M x - j`: the paper rounds up when `w < M x - j`, `stochasticRound` when
`w ≤ M x - j`. -/
lemma ofReal_roundPoint_eq_stochasticRound {M : ℕ} {x w : ℝ} (hx : 0 ≤ x)
    (hne : w ≠ (M : ℝ) * x - (min ⌊(M : ℝ) * x⌋₊ (M - 1) : ℕ)) :
    ENNReal.ofReal (roundPoint M x w) =
      stochasticRound
        (ENNReal.ofReal ((min ⌊(M : ℝ) * x⌋₊ (M - 1) : ℕ) / M))
        (ENNReal.ofReal (((min ⌊(M : ℝ) * x⌋₊ (M - 1) : ℕ) + 1) / M)) (ENNReal.ofReal x) w := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [roundPoint, stochasticRound_def]
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  unfold roundPoint
  set j : ℕ := min ⌊(M : ℝ) * x⌋₊ (M - 1) with hj_def
  have hj : (j : ℝ) ≤ M * x :=
    (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (by positivity))
  have ha : (0 : ℝ) ≤ j / M := by positivity
  have hxa : 0 ≤ x - j / M := sub_nonneg.2 ((div_le_iff₀' hM').2 hj)
  -- the two conditions agree when `w ≠ M x - j`
  have hiff : ENNReal.ofReal w * (ENNReal.ofReal ((j + 1) / M) - ENNReal.ofReal (j / M)) ≤
      ENNReal.ofReal x - ENNReal.ofReal (j / M) ↔ w < M * x - j := by
    rw [← ENNReal.ofReal_sub _ ha, ← ENNReal.ofReal_sub _ ha, ← sub_div, add_sub_cancel_left,
      ← ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_le_ofReal_iff hxa,
      ← lt_iff_le_and_ne.trans (and_iff_left hne) |>.symm]
    rw [mul_one_div, div_le_iff₀ hM', sub_mul, div_mul_cancel₀ _ hM'.ne', mul_comm x]
  rw [stochasticRound_def]
  simp only [hiff]
  split_ifs <;> simp

end Incognita.TransferBandits
