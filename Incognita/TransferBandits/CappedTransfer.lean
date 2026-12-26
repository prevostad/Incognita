/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.ExampleLearners
public import Incognita.TransferBandits.CriticalArm
public import Incognita.TransferBandits.EmpiricalTransfer

/-! # The learner Capped-Transfer

The learner of [INC-P016, def:rounded, def:tight and alg:tight] (paper `P016-value-of-source-data`):
the rounded index of [INC-P013] with an enlarged drift bound `L_k + σ_t`, and a rule that drops an
arm for one round when its ceiling, estimated from its source sample, is not clearly above the lower
confidence bound of the leader.

## Conventions

* Those of `Incognita.TransferBandits.RoundedTransfer`: rounds from `0` (the kernel of round `n`
  chooses the paper's `A_{n+1}`), the rounding seed `w` drawn once, the arms enumerated by
  `Fintype.equivFin α` for the first `K` rounds. "The smallest arm" of the leader is for the same
  enumeration.
* The index `U_k(t, L_k + σ_t)` is `gridIndex` for the bounds `L + σ_t`: the same rounding `r_M`,
  the same constraint and `max ∅ = -∞` as in [INC-P013].
* An arm is drawn uniformly among the maximisers of the index over the arms that are **not
  dropped**; when all their indices are `-∞`, uniformly among them.
* The empirical law `ν̂'_k` of the ceiling is that of the raw source values, projected on `[0, 1]`:
  the projection changes nothing for source laws on `[0, 1]`, almost surely, and it makes the rule
  measurable on the whole space (`measurable_sourceCeiling`).

## Main definitions

* `cappedRate ψ M` (`δ⁺_t`), `CappedSchedule` (the schedules).
* `lowerConfidence` (`μ̂_k(t) - w_k(t)`), `leader` (`j_t`), `sourceCeiling` (`β(ν̂'_k, L_k)`),
  `IsDropped` (the dropping rule).
* `keptPolicyMeasure`, `seededCapped`, `cappedTransfer`: the rule of a round, the learner for a
  fixed seed, the learner.

## Main statements

* `keptPolicyMeasure_empty`, `sourceCeiling_eq` (known cases), `not_isDropped_leader` (the leader is
  never dropped).
* `unitCeiling_eq_toReal_unitLawIndex`: the ceiling is an index of [INC-P013, def:naive].
* `lintegral_gameMeasure_cappedTransfer`: the law of the game of the learner.
* A schedule exists for every rate `g`: `exists_cappedSchedule`, in
  `Incognita.TransferBandits.CappedTransferChecks`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Identification

open scoped ENNReal Topology

namespace Incognita.TransferBandits

/-! ### Schedules -/

/-- The exploration rate `δ⁺_t = δ_t + (M_t + 1) ψ(M_t)`, `δ_t = log (t ∨ 3) + 2 log log (t ∨ 3)`
[INC-P016, def:rounded]. The `δ_t` of [INC-P013] has `log log` with the factor `1`
(`cappedRate_eq_bonusRate_add`). -/
noncomputable def cappedRate (ψ : ℕ → ℝ) (M : ℕ → ℕ) (t : ℕ) : ℝ :=
  Real.log (max (t : ℝ) 3) + 2 * Real.log (Real.log (max (t : ℝ) 3)) + ((M t : ℝ) + 1) * ψ (M t)

/-- Relation with the rate `bonusRate` of [INC-P013, def:fast-schedule]. -/
lemma cappedRate_eq_bonusRate_add (ψ : ℕ → ℝ) (M : ℕ → ℕ) (t : ℕ) :
    cappedRate ψ M t = bonusRate ψ M t + Real.log (Real.log (max (t : ℝ) 3)) := by
  unfold cappedRate bonusRate explorationRate
  ring

/-- A **schedule** of Capped-Transfer [INC-P016, def:rounded and def:tight]: the bonus function `ψ`,
the grid sizes `M_t`, the rate `g`, the enlargements `σ_t` and the margins `τ_t`. The sequences
`M_t`, `σ_t` and `τ_t` are indexed by `t ≥ 1`: their values at `0` play no role. -/
structure CappedSchedule where
  /-- The bonus function `ψ`. -/
  bonus : ℕ → ℝ
  /-- The grid sizes `M_t`. -/
  grid : ℕ → ℕ
  /-- The rate `g`: a source is large at round `t` when it has at least `g(t) log t` samples. -/
  rate : ℕ → ℝ
  /-- The enlargements `σ_t` of the drift bounds. -/
  width : ℕ → ℝ
  /-- The margins `τ_t` of the dropping rule. -/
  margin : ℕ → ℝ
  /-- `ψ` is nonnegative, nondecreasing and tends to infinity. -/
  isBonus : IsBonus bonus
  /-- `M_t ≥ 1` is nondecreasing, `M_t → ∞` and `M_t ψ(M_t) = o(log t)`. -/
  isFastGridSchedule : IsFastGridSchedule bonus grid
  /-- `0 < σ_t`. -/
  width_pos : ∀ t, 1 ≤ t → 0 < width t
  /-- `σ_t ≤ 1`. -/
  width_le_one : ∀ t, 1 ≤ t → width t ≤ 1
  /-- `(σ_t)` is nonincreasing. -/
  width_antitoneOn : AntitoneOn width (Set.Ici 1)
  /-- `σ_t → 0`. -/
  tendsto_width : Tendsto width atTop (𝓝 0)
  /-- `sup_t (log (1/σ_t) - ψ(M_t)/8) < ∞`. -/
  bddAbove_width : BddAbove ((fun t ↦ Real.log (1 / width t) - bonus (grid t) / 8) '' Set.Ici 1)
  /-- `M_t` and `σ_t` are constant on the blocks `2^j ≤ t < 2^{j+1}`. -/
  const_block : ∀ j t : ℕ, 2 ^ j ≤ t → t < 2 ^ (j + 1) →
    grid t = grid (2 ^ j) ∧ width t = width (2 ^ j)
  /-- `g` is nondecreasing. -/
  monotone_rate : Monotone rate
  /-- `g ≥ 1`. -/
  one_le_rate : ∀ t, 1 ≤ rate t
  /-- `g(t) → ∞`. -/
  tendsto_rate : Tendsto rate atTop atTop
  /-- `g(t) ≤ log (t ∨ 3)`. -/
  rate_le : ∀ t : ℕ, rate t ≤ Real.log (max (t : ℝ) 3)
  /-- `τ_t > 0`. -/
  margin_pos : ∀ t, 1 ≤ t → 0 < margin t
  /-- `τ_t → 0`. -/
  tendsto_margin : Tendsto margin atTop (𝓝 0)
  /-- `√g(t) τ_t → ∞`. -/
  tendsto_sqrt_rate_mul_margin : Tendsto (fun t ↦ √(rate t) * margin t) atTop atTop

/-! ### The dropping rule -/

section Drop

variable {α : Type*}

open Classical in
/-- The lower confidence bound `μ̂_k(t) - w_k(t)`, `w_k(t) = √(2 log (t ∨ 3) / N_k(t))`
[INC-P016, def:tight], read on the online history `h` of `t` rounds: `μ̂_k(t)` is LML's `empMean'`,
the mean of the (raw) rewards of the arm `k`. It is used after the first `K` rounds, where
`N_k(t) ≥ 1`. -/
noncomputable def lowerConfidence {t : ℕ} (h : Fin t → α × ℝ) (k : α) : ℝ :=
  Learning.empMean' t (pairsHist h) k - √(2 * Real.log (max (t : ℝ) 3) / onlineCount k h)

/-- The **leader** `j_t`, the smallest arm of `argmax_k (μ̂_k(t) - w_k(t))` [INC-P016, alg:tight],
for the enumeration `Fintype.equivFin α` of the arms. -/
noncomputable def leader [Fintype α] [Nonempty α] {t : ℕ} (h : Fin t → α × ℝ) : α :=
  BatchedBandits.firstArgmax (Fintype.equivFin α).symm (lowerConfidence h)

/-- The estimated ceiling `β(ν̂'_k, L_k)` of the arm `k` [INC-P016, alg:tight], where `ν̂'_k` is the
empirical law of its `N'_k` source values, projected on `[0, 1]`: for values in `[0, 1]` the
projection changes nothing (`sourceCeiling_eq`). -/
noncomputable def sourceCeiling (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (s : Source α) (k : α) : ℝ :=
  unitCeiling 𝓕 (L k) (LMLExplore.empiricalLaw (Finset.range (sourceCount k s)) (fun _ ↦ ())
    (fun j ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one (s.2 k j) : ℝ)) ())

/-- The **dropping rule** of Capped-Transfer after `t` rounds [INC-P016, alg:tight]: the arm `k` is
dropped when it is not the leader `j_t`, it has at least `g(t) log (t ∨ 3)` source samples, and
`β(ν̂'_k, L_k) - τ_t ≤ μ̂_{j_t}(t) - w_{j_t}(t)`. -/
def IsDropped [Fintype α] [Nonempty α] (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (g τ : ℕ → ℝ) {t : ℕ}
    (x : Source α × (Fin t → α × ℝ)) (k : α) : Prop :=
  k ≠ leader x.2 ∧ g t * Real.log (max (t : ℝ) 3) ≤ sourceCount k x.1 ∧
    sourceCeiling 𝓕 L x.1 k - τ t ≤ lowerConfidence x.2 (leader x.2)

/-- The leader is never dropped, so some arm is not dropped. -/
lemma not_isDropped_leader [Fintype α] [Nonempty α] (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (g τ : ℕ → ℝ)
    {t : ℕ} (x : Source α × (Fin t → α × ℝ)) : ¬ IsDropped 𝓕 L g τ x (leader x.2) :=
  fun h ↦ h.1 rfl

/-- Known case: for source values in `[0, 1]`, `sourceCeiling` is the ceiling of their empirical
law. -/
lemma sourceCeiling_eq (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) {s : Source α} {k : α}
    (hs : ∀ j, s.2 k j ∈ Set.Icc (0 : ℝ) 1) :
    sourceCeiling 𝓕 L s k = unitCeiling 𝓕 (L k)
      (LMLExplore.empiricalLaw (Finset.range (sourceCount k s)) (fun _ ↦ ()) (s.2 k) ()) := by
  have h : (fun j ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one (s.2 k j) : ℝ)) = s.2 k :=
    funext fun j ↦ by rw [Set.projIcc_of_mem zero_le_one (hs j)]
  rw [sourceCeiling, h]

/-- The ceiling is an index of [INC-P013, def:naive]: that of an arm without target observation,
whose source law is known (rate `0`). -/
lemma unitCeiling_eq_toReal_unitLawIndex (𝓕 : Set (ℝ → ℝ)) (l : ℝ) {P : ProbabilityMeasure ℝ}
    (hP : P ∈ unitIntervalLaws) : unitCeiling 𝓕 l P = (unitLawIndex 𝓕 l 0 P 1 P 0).toReal := by
  have h : (fun p : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ ↦
      (((p.1 : Measure ℝ)[id] : ℝ) : EReal)) ''
      {p | p.1 ∈ unitIntervalLaws ∧ p.2 ∈ unitIntervalLaws ∧ unitIpm 𝓕 p.1 p.2 ≤ l ∧
        ((0 : ℕ) : ℝ≥0∞) * klDiv (P : Measure ℝ) p.1 +
          ((1 : ℕ) : ℝ≥0∞) * klDiv (P : Measure ℝ) p.2 ≤ ENNReal.ofReal 0} =
      Real.toEReal '' ((fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ)[id]) ''
        {Q | Q ∈ unitIntervalLaws ∧ unitIpm 𝓕 Q P ≤ l}) := by
    rw [Set.image_image]
    ext y
    constructor
    · rintro ⟨⟨Q, Q'⟩, ⟨hQ, -, hd, hkl⟩, rfl⟩
      have h0 : klDiv (P : Measure ℝ) Q' = 0 := by simpa using hkl
      rw [klDiv_eq_zero_iff] at h0
      exact ⟨Q, ⟨hQ, by rwa [h0]⟩, rfl⟩
    · rintro ⟨Q, ⟨hQ, hd⟩, rfl⟩
      exact ⟨(Q, P), ⟨hQ, hP, hd, by simp [klDiv_self]⟩, rfl⟩
  rw [unitLawIndex, h, unitCeiling]
  set A := (fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ)[id]) ''
    {Q | Q ∈ unitIntervalLaws ∧ unitIpm 𝓕 Q P ≤ l}
  have hA : BddAbove A := ⟨1, mem_upperBounds_unitCeiling 𝓕 l P⟩
  rcases A.eq_empty_or_nonempty with hA0 | hA0
  · simp [hA0]
  · have hs : sSup (Real.toEReal '' A) = ((sSup A : ℝ) : EReal) := by
      refine le_antisymm (sSup_le ?_) ?_
      · rintro _ ⟨y, hy, rfl⟩
        exact EReal.coe_le_coe_iff.2 (le_csSup hA hy)
      · refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
        obtain ⟨y, hy, hyz⟩ := exists_lt_of_lt_csSup hA0 (EReal.coe_lt_coe_iff.1 hz)
        exact (EReal.coe_le_coe_iff.2 hyz.le).trans (le_sSup ⟨y, hy, rfl⟩)
    rw [hs, EReal.toReal_coe]

end Drop

/-! ### Measurability of the rule -/

section Measurability

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

lemma measurable_lowerConfidence (t : ℕ) (k : α) :
    Measurable fun h : Fin t → α × ℝ ↦ lowerConfidence h k := by
  classical
  unfold lowerConfidence
  exact ((Learning.measurable_empMean' t k).comp (measurable_pairsHist t)).sub
    ((measurable_const.div (measurable_from_nat.comp (measurable_onlineCount k))).sqrt)

lemma measurable_leader [Fintype α] [Nonempty α] (t : ℕ) :
    Measurable fun h : Fin t → α × ℝ ↦ leader h :=
  BatchedBandits.measurable_firstArgmax _ (measurable_lowerConfidence t)

lemma measurable_lowerConfidence_leader [Fintype α] [Nonempty α] (t : ℕ) :
    Measurable fun h : Fin t → α × ℝ ↦ lowerConfidence h (leader h) := by
  have h (h : Fin t → α × ℝ) : lowerConfidence h (leader h) = ⨆ k, lowerConfidence h k :=
    le_antisymm (le_ciSup (Set.finite_range _).bddAbove _)
      (ciSup_le (BatchedBandits.firstArgmax_spec _ _))
  simp only [h]
  exact Measurable.iSup (measurable_lowerConfidence t)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- For the four distances, the estimated ceiling is a measurable function of the source data. -/
lemma measurable_sourceCeiling {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ)
    (k : α) : Measurable fun s : Source α ↦ sourceCeiling 𝓕 L s k := by
  have h : Measurable fun q : ℕ × (ℕ → ℝ) ↦ unitCeiling 𝓕 (L k)
      (LMLExplore.empiricalLaw (Finset.range q.1) (fun _ ↦ ())
        (fun j ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one (q.2 j) : ℝ)) ()) := by
    refine measurable_from_prod_countable_right fun m ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 (y : ℕ → ℝ) : LMLExplore.empiricalLaw (Finset.range 0) (fun _ ↦ ())
          (fun j ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one (y j) : ℝ)) () = uniformOn Set.univ :=
        LMLExplore.empiricalLaw_of_card_eq_zero (by simp)
      simp only [h0]
      exact measurable_const
    have hprob (y : ℕ → ℝ) : IsProbabilityMeasure (LMLExplore.empiricalLaw (Finset.range m)
        (fun _ ↦ ()) (fun j ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one (y j) : ℝ)) ()) :=
      LMLExplore.isProbabilityMeasure_empiricalLaw_of_card_ne_zero (by simpa using hm.ne')
    have hmem (y : ℕ → ℝ) : (⟨_, hprob y⟩ : ProbabilityMeasure ℝ) ∈ unitIntervalLaws := by
      refine mem_unitIntervalLaws_iff.2 (mem_ae_iff.2 ?_)
      change LMLExplore.empiricalLaw _ _ _ _ (Set.Icc (0 : ℝ) 1)ᶜ = 0
      rw [LMLExplore.empiricalLaw_eq_smul_sum (by simpa using hm.ne')]
      simp [Measure.dirac_apply' _ measurableSet_Icc.compl]
    have hm1 : Measurable fun y : ℕ → ℝ ↦ (⟨_, hprob y⟩ : ProbabilityMeasure ℝ) :=
      (LMLExplore.measurable_empiricalLaw (u := Finset.range m) (X := fun _ _ ↦ ())
        (Y := fun i (y : ℕ → ℝ) ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one (y i) : ℝ))
        (fun _ _ ↦ measurable_const) (fun _ _ ↦ by fun_prop) ()).subtype_mk
    have hm2 := ((measurable_unitLawIndex h𝓕 (L k) 0 0 1).comp (hm1.prodMk hm1)).ereal_toReal
    convert hm2 using 2 with y
    exact unitCeiling_eq_toReal_unitLawIndex 𝓕 (L k) (hmem y)
  exact h.comp (f := fun s : Source α ↦ (s.1 k, s.2 k)) (by fun_prop)

lemma measurableSet_isDropped [Fintype α] [Nonempty α] {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ) (g τ : ℕ → ℝ) (t : ℕ) (k : α) :
    MeasurableSet {x : Source α × (Fin t → α × ℝ) | IsDropped 𝓕 L g τ x k} := by
  have hl : Measurable fun x : Source α × (Fin t → α × ℝ) ↦ leader x.2 :=
    (measurable_leader t).comp measurable_snd
  have hlc : Measurable fun x : Source α × (Fin t → α × ℝ) ↦ lowerConfidence x.2 (leader x.2) :=
    (measurable_lowerConfidence_leader t).comp measurable_snd
  have h1 : MeasurableSet {x : Source α × (Fin t → α × ℝ) | k ≠ leader x.2} := by
    simpa only [Set.preimage, Set.mem_singleton_iff, Set.compl_ofPred, ne_comm] using
      (hl (measurableSet_singleton k)).compl
  have h2 : Measurable fun x : Source α × (Fin t → α × ℝ) ↦ (sourceCount k x.1 : ℝ) :=
    measurable_from_nat.comp ((measurable_pi_apply k).comp measurable_fst.fst)
  have h3 : Measurable fun x : Source α × (Fin t → α × ℝ) ↦ sourceCeiling 𝓕 L x.1 k - τ t :=
    ((measurable_sourceCeiling h𝓕 L k).comp measurable_fst).sub_const _
  have h4 := h1.inter ((measurableSet_le (measurable_const (a := g t * Real.log (max (t : ℝ) 3)))
    h2).inter (measurableSet_le h3 hlc))
  simpa only [IsDropped, Set.ofPred_and] using h4

end Measurability

/-! ### The learner -/

section Learner

variable {α : Type*} [MeasurableSpace α]

/-- The rule of a round `n` (0-based) of Capped-Transfer [INC-P016, alg:tight], for the index `U`
and the set `D` of the dropped arms: the arm `(Fintype.equivFin α).symm n` if `n < K`, otherwise the
uniform law on the maximisers of `U` among the arms that are not in `D`. -/
noncomputable def keptPolicyMeasure [Fintype α] (n : ℕ) (D : Set α) (U : α → EReal) : Measure α :=
  if h : n < Fintype.card α then Measure.dirac ((Fintype.equivFin α).symm ⟨n, h⟩)
  else uniformOn {k | k ∉ D ∧ ∀ j, j ∉ D → U j ≤ U k}

/-- Known case: when no arm is dropped, the rule is that of the learners of [INC-P013]. -/
lemma keptPolicyMeasure_empty [Fintype α] (n : ℕ) (U : α → EReal) :
    keptPolicyMeasure n ∅ U = indexPolicyMeasure n U := by
  simp [keptPolicyMeasure, indexPolicyMeasure]

lemma isProbabilityMeasure_keptPolicyMeasure [Fintype α] [MeasurableSingletonClass α] (n : ℕ)
    {D : Set α} (hD : ∃ k, k ∉ D) (U : α → EReal) :
    IsProbabilityMeasure (keptPolicyMeasure n D U) := by
  unfold keptPolicyMeasure
  split_ifs with h
  · infer_instance
  · obtain ⟨k, hk, hmax⟩ := Set.exists_max_image Dᶜ U (Set.toFinite _) hD
    exact isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨k, hk, hmax⟩

variable [Fintype α] [Nonempty α] [MeasurableSingletonClass α] {𝓕 : Set (ℝ → ℝ)}

/-- The kernel of round `n` of Capped-Transfer, from the seed and the data. The hypothesis on `𝓕`
makes the dropping rule measurable. -/
noncomputable def cappedKernel (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ) (S : CappedSchedule)
    (n : ℕ) : Kernel (RoundingSeed α × (Source α × (Fin n → α × ℝ))) α where
  toFun p := keptPolicyMeasure n {k | IsDropped 𝓕 L S.rate S.margin p.2 k}
    (gridIndex 𝓕 (fun k ↦ L k + S.width n) S.grid (cappedRate S.bonus S.grid) p.1 n p.2)
  measurable' := by
    -- the rule reads the finite table of the dropped arms and of the comparisons of the indices
    let F : (α → Prop) × (α → α → Prop) → Measure α := fun r ↦
      if h : n < Fintype.card α then Measure.dirac ((Fintype.equivFin α).symm ⟨n, h⟩)
      else uniformOn {k | ¬ r.1 k ∧ ∀ j, ¬ r.1 j → r.2 j k}
    have hU (k : α) : Measurable fun p : RoundingSeed α × (Source α × (Fin n → α × ℝ)) ↦
        gridIndex 𝓕 (fun k ↦ L k + S.width n) S.grid (cappedRate S.bonus S.grid) p.1 n p.2 k :=
      (measurable_of_countable fun z ↦ rateIndex ((fun f (y : unitGrid (S.grid n)) ↦ f y) '' 𝓕)
        (fun k ↦ L k + S.width n) (cappedRate S.bonus S.grid n) z k).comp
          (measurable_gridStat (S.grid n) n)
    have hT : Measurable fun p : RoundingSeed α × (Source α × (Fin n → α × ℝ)) ↦
        ((fun k ↦ IsDropped 𝓕 L S.rate S.margin p.2 k, fun j k ↦
          gridIndex 𝓕 (fun k ↦ L k + S.width n) S.grid (cappedRate S.bonus S.grid) p.1 n p.2 j ≤
            gridIndex 𝓕 (fun k ↦ L k + S.width n) S.grid (cappedRate S.bonus S.grid) p.1 n p.2 k) :
          (α → Prop) × (α → α → Prop)) :=
      (measurable_pi_iff.2 fun k ↦ measurableSet_setOfPred.1
        ((measurableSet_isDropped h𝓕 L S.rate S.margin n k).preimage measurable_snd)).prodMk
        (measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun k ↦ measurableSet_setOfPred.1
          (measurableSet_le (hU j) (hU k)))
    exact (measurable_of_countable F).comp hT

/-- Capped-Transfer for a fixed rounding seed `w`. -/
noncomputable def seededCapped (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ) (S : CappedSchedule)
    (w : RoundingSeed α) : TransferAlgorithm α where
  policy n := (cappedKernel h𝓕 L S n).comap (Prod.mk w) measurable_prodMk_left
  isMarkovKernel_policy n := ⟨fun x ↦
    isProbabilityMeasure_keptPolicyMeasure n ⟨_, not_isDropped_leader 𝓕 L S.rate S.margin x⟩ _⟩

/-- The law of the arm of round `n`: uniform on the maximisers of `U_k(n, L_k + σ_n)` among the arms
that are not dropped, after the first `K` rounds. -/
lemma seededCapped_policy (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ) (S : CappedSchedule)
    (w : RoundingSeed α) (n : ℕ) (x : Source α × (Fin n → α × ℝ)) :
    (seededCapped h𝓕 L S w).policy n x = keptPolicyMeasure n {k | IsDropped 𝓕 L S.rate S.margin x k}
      (gridIndex 𝓕 (fun k ↦ L k + S.width n) S.grid (cappedRate S.bonus S.grid) w n x) := rfl

lemma measurable_seededCapped (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ) (S : CappedSchedule)
    (n : ℕ) (a : α) : Measurable fun x : RoundingSeed α × (Source α × (Fin n → α × ℝ)) ↦
      (seededCapped h𝓕 L S x.1).policy n x.2 {a} :=
  (cappedKernel h𝓕 L S n).measurable_coe (measurableSet_singleton a)

/-- The learner **Capped-Transfer** [INC-P016, def:tight and alg:tight], for one of the four
distances `d = d_𝓕`, the drift bounds `L` and the schedule `S`: the mixture of the learners
`seededCapped h𝓕 L S w` over the seed `w`, as one transfer learner
(`exists_transferAlgorithm_mixture`). The choice of the mixture is immaterial: its law of the game
is characterised by `lintegral_gameMeasure_cappedTransfer`. It does not use the horizon. -/
noncomputable def cappedTransfer (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ) (S : CappedSchedule) :
    TransferAlgorithm α :=
  (exists_transferAlgorithm_mixture (seedMeasure α) (seededCapped h𝓕 L S)
    (measurable_seededCapped h𝓕 L S)).choose

/-- **The law of the game of Capped-Transfer**: draw the seed `w`, then play
`seededCapped h𝓕 L S w`. -/
lemma lintegral_gameMeasure_cappedTransfer (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ)
    (S : CappedSchedule) (ν' ν : Kernel α ℝ) [IsMarkovKernel ν'] [IsMarkovKernel ν]
    (N : SourceSpace α → α → ℕ) (T : ℕ) {f : Source α × (Fin T → α × ℝ) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂(gameMeasure ν' N ν (cappedTransfer h𝓕 L S) T) =
      ∫⁻ w, ∫⁻ x, f x ∂(gameMeasure ν' N ν (seededCapped h𝓕 L S w) T) ∂(seedMeasure α) :=
  lintegral_gameMeasure_mixture (measurable_seededCapped h𝓕 L S) (fun s f hf ↦
    ((exists_transferAlgorithm_mixture (seedMeasure α) (seededCapped h𝓕 L S)
      (measurable_seededCapped h𝓕 L S)).choose_spec ν T s f hf).2) ν' N hf

end Learner

end Incognita.TransferBandits
