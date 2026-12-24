/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.EmptyIndex
public import Incognita.P013.Splitting
public import Incognita.TransferBandits.RoundedTransfer
public import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Separable
public import LMLExplore.SequentialLearning.EmpiricalLaw
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-! # The learner Empirical-Transfer

The learner of [INC-P013, def:naive] (paper `P013-transfer-on-unit-interval`): the rule of
KL-UCB-`d`-Transfer with the empirical laws of the raw observations, and an index whose alternative
pairs range over all laws on `[0, 1]`.

## Conventions

* The rule is `indexPolicyMeasure`, as for the rounded learners: at the rounds `n < K` the learner
  pulls the arm `(Fintype.equivFin α).symm n`, at every later round `n` an arm drawn uniformly among
  the maximisers of the index of the history of `n` rounds. In particular, when every index is `-∞`,
  it draws an arm uniformly.
* The index is a supremum in `EReal`, with `sup ∅ = -∞`. The products `n · KL` are in `ℝ≥0∞`, so
  they vanish when `n = 0`, whatever the empirical law of an empty sample.
* The empirical laws are LMLExplore's `empiricalLaw`.
* The index is a supremum over pairs of laws, so its measurability in the data is not obvious. It is
  proved for the four distances of the paper: the index is above `b` when, for some rational
  `q > b`, the programme at the level `q` with the weights `N_k(t)`, `N'_k` is at most `δ_t`
  (`lt_unitLawIndex_iff`), and the programme is lower semicontinuous in the empirical laws. This is
  why `empiricalTransfer` takes the hypothesis that `𝓕` is one of the four classes.

## Main definitions

* `unitLawIndex 𝓕 l n P n' P' δ`: the index for given sizes, empirical laws, bound and rate.
* `empiricalIndex 𝓕 L t x k`: the index `U^emp_k(t)` read on the source data and the history `x`.
* `empiricalTransfer h𝓕 L`: the learner Empirical-Transfer.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory LMLExplore.Identification

open scoped ENNReal

namespace Incognita.TransferBandits

/-- The index of [INC-P013, def:naive]: the supremum, in `EReal`, of the means `m(q)` over the
pairs `(q, q')` of laws on `[0, 1]` with `d_𝓕(q, q') ≤ l` and `n KL(P, q) + n' KL(P', q') ≤ δ`,
where `n = N_k(t)`, `P = ν̂_k(t)`, `n' = N'_k`, `P' = ν̂'_k`, `l = L_k` and `δ = δ_t`;
`sup ∅ = ⊥ = -∞`. It is the index `lawIndex` of [INC-P002], with laws on `[0, 1]` in place of laws
on a finite set: for empirical laws carried by a finite `S ⊆ [0, 1]`, it is at least the index on
`S` (`lawIndex_le_unitLawIndex`). -/
noncomputable def unitLawIndex (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (n : ℕ) (P : Measure ℝ) (n' : ℕ)
    (P' : Measure ℝ) (δ : ℝ) : EReal :=
  sSup ((fun p : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦
      (((p.1 : Measure ℝ)[id] : ℝ) : EReal)) ''
    {p | p.1 ∈ unitIntervalLaws ∧ p.2 ∈ unitIntervalLaws ∧ unitIpm 𝓕 p.1 p.2 ≤ l ∧
      (n : ℝ≥0∞) * klDiv P p.1 + (n' : ℝ≥0∞) * klDiv P' p.2 ≤ ENNReal.ofReal δ})

/-- The total variation is one of the four distances. -/
lemma unitTvClass_mem_unitDistanceClasses : unitTvClass ∈ unitDistanceClasses := .inl rfl

variable {𝓕 : Set (ℝ → ℝ)} {l δ : ℝ} {n n' : ℕ}

/-- The index and the programme: the index is above `b` when some rational level `q > b` has a
programme, with the sample sizes as weights, of at most `δ`. -/
lemma lt_unitLawIndex_iff (h𝓕 : 𝓕 ∈ unitDistanceClasses) {P P' : ProbabilityMeasure ℝ}
    {b : EReal} : b < unitLawIndex 𝓕 l n P n' P' δ ↔
      ∃ q : ℚ, b < ((q : ℝ) : EReal) ∧ unitProgramme 𝓕 l P P' q n n' ≤ ENNReal.ofReal δ := by
  simp only [unitLawIndex, lt_sSup_iff, Set.exists_mem_image]
  constructor
  · rintro ⟨p, ⟨hp1, hp2, hd, hKL⟩, hb⟩
    obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt hb
    refine ⟨q, hq1, (iInf₂_le p ⟨hp1, hp2, (EReal.coe_lt_coe_iff.1 hq2).le, hd⟩).trans ?_⟩
    simpa only [ENNReal.ofReal_natCast] using hKL
  · rintro ⟨q, hq, hJ⟩
    -- the programme is finite, so its constraint set is nonempty, and it is attained
    obtain ⟨p₀, h⟩ := iInf_lt_iff.1 (hJ.trans_lt ENNReal.ofReal_lt_top)
    obtain ⟨hp₀, -⟩ := iInf_lt_iff.1 h
    have hl : 0 ≤ l := (Real.iSup_nonneg fun _ ↦ abs_nonneg _).trans hp₀.2.2.2
    have hq1 : (q : ℝ) ≤ 1 := hp₀.2.2.1.trans
      (integral_mem_Icc_of_mem_unitTvClass (mem_unitIntervalLaws_iff.1 hp₀.1) id_mem_unitTvClass).2
    obtain ⟨p, hp, hpJ⟩ := P013.exists_unitProgramme_eq h𝓕 hl hq1 P P' n n'
    refine ⟨p, ⟨hp.1, hp.2.1, hp.2.2.2, ?_⟩, hq.trans_le (EReal.coe_le_coe_iff.2 hp.2.2.1)⟩
    simpa only [ENNReal.ofReal_natCast] using hpJ.symm.trans_le hJ

/-- The index is a measurable function of the two empirical laws, for each of the four distances. -/
lemma measurable_unitLawIndex (h𝓕 : 𝓕 ∈ unitDistanceClasses) (l δ : ℝ) (n n' : ℕ) :
    Measurable fun z : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦
      unitLawIndex 𝓕 l n z.1 n' z.2 δ := by
  refine measurable_of_Ioi fun b ↦ ?_
  have h : (fun z : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦
      unitLawIndex 𝓕 l n z.1 n' z.2 δ) ⁻¹' Set.Ioi b = ⋃ q : ℚ, ⋃ _ : b < ((q : ℝ) : EReal),
        {z | unitProgramme 𝓕 l z.1 z.2 q n n' ≤ ENNReal.ofReal δ} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioi, lt_unitLawIndex_iff h𝓕, Set.mem_iUnion,
      Set.mem_ofPred_eq, exists_prop]
  rw [h]
  refine .iUnion fun q ↦ .iUnion fun _ ↦ measurableSet_le ?_ measurable_const
  exact ((P013.lowerSemicontinuous_unitProgramme h𝓕 l n).comp
    (g := fun z : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦ (z.1, z.2, (n' : ℝ), (q : ℝ)))
    (by fun_prop)).measurable

/-- Known case [INC-P013, lem:empty]: for the total variation and `l < 1`, the index is `-∞` when
the two empirical laws have disjoint finite supports and the samples are large. -/
lemma unitLawIndex_eq_bot {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws)
    (hP' : P' ∈ unitIntervalLaws) {A A' : Finset ℝ} (hA : (P : Measure ℝ) (↑A : Set ℝ)ᶜ = 0)
    (hA' : (P' : Measure ℝ) (↑A' : Set ℝ)ᶜ = 0) (hAA' : Disjoint A A') (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (hδ : 0 < δ) (hl : l ∈ Set.Ioo (0 : ℝ) 1) (hsmall : δ / n + δ / n' < 1 - l) :
    unitLawIndex unitTvClass l n P n' P' δ = ⊥ := by
  rw [unitLawIndex, sSup_eq_bot]
  rintro _ ⟨p, ⟨h1, h2, h3, h4⟩, -⟩
  exact absurd ⟨p.1, h1, p.2, h2, h4, h3⟩
    (P013.empty_index hP hP' hA hA' hAA' hn hn' hδ hl hsmall)

/-- Known case: when the two empirical laws are the same law, the index is at least its mean. -/
lemma le_unitLawIndex_self {P : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hl : 0 ≤ l) :
    (((P : Measure ℝ)[id] : ℝ) : EReal) ≤ unitLawIndex 𝓕 l n P n' P δ :=
  le_sSup ⟨(P, P), ⟨hP, hP, (unitIpm_self 𝓕 P).trans_le hl, by simp [klDiv_self]⟩, rfl⟩

/-- Relation with [INC-P002, eq:index]: for two laws carried by a finite set `S ⊆ [0, 1]`, the index
`lawIndex` of [INC-P002] on `S` between their vectors, for the restrictions to `S` of the test
functions, is at most the index over the laws on `[0, 1]`. It is an inequality because the
alternatives on `[0, 1]` include those on `S`. -/
lemma lawIndex_le_unitLawIndex {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1)
    {P P' : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hP : P (↑S : Set ℝ)ᶜ = 0) (hP' : P' (↑S : Set ℝ)ᶜ = 0) (𝓕 : Set (ℝ → ℝ)) (l : ℝ)
    (n n' : ℕ) (δ : ℝ) :
    lawIndex ((fun f (y : S) ↦ f y) '' 𝓕) l n (lawVec S P) n' (lawVec S P') δ ≤
      unitLawIndex 𝓕 l n P n' P' δ := by
  refine sSup_le ?_
  rintro _ ⟨⟨q, q'⟩, ⟨hq, hq', hd, hKL⟩, rfl⟩
  obtain ⟨Q, hQ, rfl⟩ := exists_probabilityMeasure_lawVec_eq hq
  obtain ⟨Q', hQ', rfl⟩ := exists_probabilityMeasure_lawVec_eq hq'
  refine le_sSup ⟨(Q, Q'), ⟨mem_unitIntervalLaws_of_compl_eq_zero hS hQ,
    mem_unitIntervalLaws_of_compl_eq_zero hS hQ', ?_, ?_⟩, ?_⟩
  · rwa [unitIpm_eq_ipm_lawVec hQ hQ']
  · rwa [klDiv_eq_vecKL hP, klDiv_eq_vecKL hP']
  · simp only [integral_id_eq_vecMean hQ]

/-! ### The learner -/

variable {α : Type*} [MeasurableSpace α]

open Classical in
/-- The index `U^emp_k(t)` of [INC-P013, def:naive], computed at the end of round `t` from the
source data and the history `x = (s, h)`: `unitLawIndex` for the number of pulls `N_k(t)`, the
empirical law of the rewards of `k`, the source size `N'_k` and the empirical law of the source
values of `k`, with the bound `L_k` and the rate `δ_t`. -/
noncomputable def empiricalIndex (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (t : ℕ)
    (x : Source α × (Fin t → α × ℝ)) (k : α) : EReal :=
  unitLawIndex 𝓕 (L k) (onlineCount k x.2)
    (LMLExplore.empiricalLaw Finset.univ (fun i ↦ (x.2 i).1) (fun i ↦ (x.2 i).2) k)
    (sourceCount k x.1)
    (LMLExplore.empiricalLaw (Finset.range (sourceCount k x.1)) (fun _ ↦ ()) (x.1.2 k) ())
    (explorationRate t)

/-- The index `U^emp_k(t)` is a measurable function of the source data and of the history. -/
lemma measurable_empiricalIndex [MeasurableSingletonClass α]
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ) (t : ℕ) (k : α) :
    Measurable fun x : Source α × (Fin t → α × ℝ) ↦ empiricalIndex 𝓕 L t x k := by
  classical
  -- a measure as a probability law, with a default value
  let G : Measure ℝ → ProbabilityMeasure ℝ := fun m ↦
    if h : IsProbabilityMeasure m then ⟨m, h⟩ else diracProba 0
  have hG : Measurable G := by
    refine Measurable.dite (s := {m : Measure ℝ | IsProbabilityMeasure m})
      (f := fun m ↦ (⟨m.val, m.property⟩ : ProbabilityMeasure ℝ)) (measurable_subtypeVal.subtype_mk)
      measurable_const ?_
    simp only [isProbabilityMeasure_iff]
    exact Measure.measurable_coe .univ (measurableSet_singleton 1)
  have hGeq : ∀ {m : Measure ℝ}, IsProbabilityMeasure m → (G m : Measure ℝ) = m := fun {m} h ↦ by
    have hm : G m = ⟨m, h⟩ := dite_eq_left h
    rw [hm]
    rfl
  have h1 : Measurable fun x : Source α × (Fin t → α × ℝ) ↦ LMLExplore.empiricalLaw Finset.univ
      (fun i ↦ (x.2 i).1) (fun i ↦ (x.2 i).2) k :=
    LMLExplore.measurable_empiricalLaw (X := fun i (x : Source α × (Fin t → α × ℝ)) ↦ (x.2 i).1)
      (Y := fun i x ↦ (x.2 i).2) (fun _ _ ↦ by fun_prop) (fun _ _ ↦ by fun_prop) k
  have h2 : Measurable fun x : Source α × (Fin t → α × ℝ) ↦ LMLExplore.empiricalLaw
      (Finset.range (sourceCount k x.1)) (fun _ ↦ ()) (x.1.2 k) () := by
    have h : Measurable fun q : ℕ × (ℕ → ℝ) ↦
        LMLExplore.empiricalLaw (Finset.range q.1) (fun _ ↦ ()) q.2 () :=
      measurable_from_prod_countable_right fun m ↦
        LMLExplore.measurable_empiricalLaw (u := Finset.range m) (X := fun _ _ ↦ ())
          (Y := fun i (y : ℕ → ℝ) ↦ y i) (fun _ _ ↦ measurable_const) (fun _ _ ↦ by fun_prop) ()
    exact h.comp (g := _) (f := fun x : Source α × (Fin t → α × ℝ) ↦ (x.1.1 k, x.1.2 k))
      (by fun_prop)
  have h3 : Measurable fun q : (ℕ × ℕ) × ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦
      unitLawIndex 𝓕 (L k) q.1.1 q.2.1 q.1.2 q.2.2 (explorationRate t) :=
    measurable_from_prod_countable_right fun m ↦
      measurable_unitLawIndex h𝓕 (L k) (explorationRate t) m.1 m.2
  have h4 := h3.comp ((((measurable_onlineCount k).comp measurable_snd).prodMk
    (((measurable_pi_apply k).comp measurable_fst).comp measurable_fst)).prodMk
      ((hG.comp h1).prodMk (hG.comp h2)))
  convert h4 using 2 with x
  -- the empirical law of an empty sample does not matter
  have key : ∀ {m : ℕ} {R : Measure ℝ} (q : ProbabilityMeasure ℝ),
      (m ≠ 0 → IsProbabilityMeasure R) →
      (m : ℝ≥0∞) * klDiv R q = (m : ℝ≥0∞) * klDiv (G R : Measure ℝ) q := fun {m R} q h ↦ by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [hGeq (h hm)]
  simp only [empiricalIndex, unitLawIndex, Function.comp_apply]
  congr! 6 with p
  rw [key p.1 fun h ↦ LMLExplore.isProbabilityMeasure_empiricalLaw_of_card_ne_zero (by
      simpa only [onlineCount] using h),
    key p.2 fun h ↦ LMLExplore.isProbabilityMeasure_empiricalLaw_of_card_ne_zero (by simpa using h)]
  rfl

/-- The rule of KL-UCB-`d`-Transfer is a measurable function of the index. -/
lemma measurable_indexPolicyMeasure [Fintype α] (n : ℕ) :
    Measurable (indexPolicyMeasure (α := α) n) := by
  -- it reads the index only through the finite table of its comparisons
  let R : (α → EReal) → α → α → Prop := fun U j k ↦ U j ≤ U k
  have hR : Measurable R := measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun k ↦
    measurableSet_setOfPred.1 (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply k))
  let F : (α → α → Prop) → Measure α := fun r ↦
    if h : n < Fintype.card α then Measure.dirac ((Fintype.equivFin α).symm ⟨n, h⟩)
    else uniformOn {k | ∀ j, r j k}
  exact (measurable_of_countable F).comp hR

variable [Fintype α] [Nonempty α] [MeasurableSingletonClass α]

/-- The learner **Empirical-Transfer** [INC-P013, def:naive], for one of the four distances
`d = d_𝓕` and the drift bounds `L`: the rule of KL-UCB-`d`-Transfer with the index
`empiricalIndex 𝓕 L`, computed from the raw observations. The hypothesis on `𝓕` makes the index
measurable. -/
noncomputable def empiricalTransfer (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ) :
    TransferAlgorithm α where
  policy n := ⟨fun x ↦ indexPolicyMeasure n (empiricalIndex 𝓕 L n x),
    (measurable_indexPolicyMeasure n).comp
      (measurable_pi_iff.2 fun k ↦ measurable_empiricalIndex h𝓕 L n k)⟩
  isMarkovKernel_policy n := ⟨fun _ ↦ isProbabilityMeasure_indexPolicyMeasure n _⟩

/-- The law of the arm of round `n`: the rule of KL-UCB-`d`-Transfer for the empirical index. -/
lemma empiricalTransfer_policy (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ) (n : ℕ)
    (x : Source α × (Fin n → α × ℝ)) :
    (empiricalTransfer h𝓕 L).policy n x = indexPolicyMeasure n (empiricalIndex 𝓕 L n x) := rfl

end Incognita.TransferBandits
