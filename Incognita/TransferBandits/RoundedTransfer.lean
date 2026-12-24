/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferAlgorithm
public import Incognita.TransferBandits.LearnerMixture
public import Incognita.TransferBandits.UnitRounding

/-! # The rounded transfer learners

The learners `Rounded-Transfer` of [INC-P013] (paper `P013-transfer-on-unit-interval`): on a fixed
grid (def:algo), with a grid schedule (def:schedule), and with a fast grid schedule and an
exploration bonus (def:fast-schedule).

## Conventions

* The **rounding seed** `w = (W', W)` gathers the uniform variables `W'_{k,i}` (source) and
  `W_{k,s}` (target) of the paper: `w.1 k i` rounds the `i`-th source value of the arm `k` and
  `w.2 k s` the reward of the pull of `k` that follows `s` earlier pulls of `k` (indices from `0`).
  Its law `seedMeasure α` makes them independent and uniform; it is drawn once, independently of the
  source phase, of the rewards and of the ties, and every round reads the same seed.
* One learner covers the three definitions: `seededTransfer 𝓕 L M δ w` uses at the end of round `t`
  the grid `S_{M t}` and the rate `δ t`. `Rounded-Transfer_M` is the case of the constant sequence
  `M` and of `δ = explorationRate`; def:schedule that of a grid schedule and the same rate;
  def:fast-schedule that of the rate `bonusRate ψ M`.
* For a fixed seed it is a transfer learner of [INC-P003]. The learner of the paper is the mixture
  over the seed, `roundedTransfer 𝓕 L M δ`: one transfer learner with the law of the game of the
  mixture (`lintegral_gameMeasure_roundedTransfer`), by Kuhn's theorem. So it belongs to the class
  of learners of the lower bound and of `IsConsistentOnSizes`. An event on the indices is an event
  on the seed and on the game of `seededTransfer 𝓕 L M δ w`.
* Rounds are indexed as in `klucbLawTransfer`: the kernel of round `n` chooses the paper's
  `A_{n+1}`, and the index `U_k(t)` reads the history of `t` rounds.

## Main definitions

* `RoundingSeed α`, `seedMeasure α`, `roundSource`, `roundHist`.
* `gridIndex` (`U_k(t)`), `seededTransfer`, `roundedTransfer`.
* `IsGridSchedule`, `IsBonus`, `IsFastGridSchedule`, `bonusRate`.
* `lowIndexCount` (`𝒜_T`), `highPullCount` (`𝓑_T`), `gridSubCount` (`𝓑⁰_T`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Identification

open scoped ENNReal unitInterval Topology

namespace Incognita.TransferBandits

/-! ### The seed and the rounded data -/

/-- The rounding seeds `(W', W)` [INC-P013, def:model]: the uniform variables that round the source
values, then those that round the rewards. -/
abbrev RoundingSeed (α : Type*) : Type _ := (α → ℕ → I) × (α → ℕ → I)

/-- The law of the rounding seed [INC-P013, def:model]: all the variables are independent and
uniform on `[0, 1]`. -/
noncomputable def seedMeasure (α : Type*) : Measure (RoundingSeed α) :=
  (Measure.infinitePi fun _ ↦ Measure.infinitePi fun _ ↦ (volume : Measure I)).prod
    (Measure.infinitePi fun _ ↦ Measure.infinitePi fun _ ↦ (volume : Measure I))

instance (α : Type*) : IsProbabilityMeasure (seedMeasure α) := by
  unfold seedMeasure
  infer_instance

variable {α : Type*}

/-- The source data rounded to `S_M`: `R'_{k,i} = r_M(X'_{k,i}, W'_{k,i})` [INC-P013, def:algo]. -/
noncomputable def roundSource (M : ℕ) (W' : α → ℕ → I) (s : Source α) : Source α :=
  (s.1, fun k i ↦ roundPoint M (s.2 k i) (W' k i))

/-- The online history rounded to `S_M`: the reward of a pull of `k` that follows `s` earlier pulls
of `k` is rounded with `W k s`, that is, `R_{k,s} = r_M(X_{k,s}, W_{k,s})` [INC-P013, def:algo]. -/
noncomputable def roundHist (M : ℕ) (W : α → ℕ → I) {n : ℕ} (h : Fin n → α × ℝ) :
    Fin n → α × ℝ :=
  fun i ↦ ((h i).1,
    roundPoint M (h i).2 (W (h i).1 (onlineCount (h i).1 (Fin.take i i.isLt.le h))))

variable [MeasurableSpace α]

omit [MeasurableSpace α] in
lemma measurable_roundPoint_comp {β : Type*} [MeasurableSpace β] (M : ℕ) {f g : β → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun b ↦ roundPoint M (f b) (g b) := by
  have h := (measurable_roundPoint M).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

omit [MeasurableSpace α] in
lemma measurable_roundSource (M : ℕ) :
    Measurable fun p : (α → ℕ → I) × Source α ↦ roundSource M p.1 p.2 := by
  refine Measurable.prodMk (by fun_prop)
    (measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun i ↦ ?_)
  exact measurable_roundPoint_comp M (by fun_prop) (by fun_prop)

lemma measurable_roundHist [Countable α] [MeasurableSingletonClass α] (M n : ℕ) :
    Measurable fun p : (α → ℕ → I) × (Fin n → α × ℝ) ↦ roundHist M p.1 p.2 := by
  have hW : Measurable fun q : (α → ℕ → I) × (α × ℕ) ↦ ((q.1 q.2.1 q.2.2 : I) : ℝ) :=
    measurable_from_prod_countable_left fun q ↦
      measurable_subtypeVal.comp ((measurable_pi_apply q.2).comp (measurable_pi_apply q.1))
  refine measurable_pi_iff.2 fun i ↦ ?_
  have hi : Measurable fun p : (α → ℕ → I) × (Fin n → α × ℝ) ↦ p.2 i :=
    (measurable_pi_apply i).comp measurable_snd
  have hc : Measurable fun q : α × (Fin i → α × ℝ) ↦ onlineCount q.1 q.2 :=
    measurable_from_prod_countable_right fun a ↦ measurable_onlineCount a
  have ht : Measurable fun p : (α → ℕ → I) × (Fin n → α × ℝ) ↦
      (Fin.take i i.isLt.le p.2 : Fin i → α × ℝ) :=
    measurable_pi_iff.2 fun j ↦ (measurable_pi_apply (Fin.castLE i.isLt.le j)).comp measurable_snd
  have hw : Measurable fun p : (α → ℕ → I) × (Fin n → α × ℝ) ↦
      ((p.1 (p.2 i).1 (onlineCount (p.2 i).1 (Fin.take i i.isLt.le p.2)) : I) : ℝ) :=
    hW.comp (measurable_fst.prodMk (hi.fst.prodMk (hc.comp (hi.fst.prodMk ht))))
  exact hi.fst.prodMk (measurable_roundPoint_comp M hi.snd hw)

/-! ### The learner -/

/-- The counts read at round `n` by the learner with the grid `S_M`: those of KL-UCB-`d`-Transfer
(`lawStat`) on the data rounded to `S_M` with the seed `w`. -/
noncomputable def gridStat (M n : ℕ) (w : RoundingSeed α) (x : Source α × (Fin n → α × ℝ)) :
    (α → ℕ) × (α → unitGrid M → ℕ) × (α → ℕ) × (α → unitGrid M → ℕ) :=
  lawStat (unitGrid M) n (roundSource M w.1 x.1, roundHist M w.2 x.2)

lemma measurable_gridStat [Finite α] [MeasurableSingletonClass α] (M n : ℕ) :
    Measurable fun p : RoundingSeed α × (Source α × (Fin n → α × ℝ)) ↦ gridStat M n p.1 p.2 :=
  (measurable_lawStat (unitGrid M) n).comp
    (((measurable_roundSource M).comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
      ((measurable_roundHist M n).comp (measurable_fst.snd.prodMk measurable_snd.snd)))

/-- The index of KL-UCB-`d`-Transfer computed from the counts `z` with the rate `δ` in place of
`δ_t` (`statIndex` is the case `δ = explorationRate t`: `statIndex_eq_rateIndex`). -/
noncomputable def rateIndex {S : Finset ℝ} (𝓖 : Set (S → ℝ)) (L : α → ℝ) (δ : ℝ)
    (z : (α → ℕ) × (α → S → ℕ) × (α → ℕ) × (α → S → ℕ)) (k : α) : EReal :=
  lawIndex 𝓖 (L k) (z.2.2.1 k) (empVec (z.2.2.2 k) (z.2.2.1 k)) (z.1 k)
    (empVec (z.2.1 k) (z.1 k)) δ

/-- The **index** `U_k(t)` of the rounded learner with the grid sequence `M` and the rate `δ`
[INC-P013, def:schedule]: the index (eq:index) on `S := S_{M t}`, with
`𝒢 := {f|_S : f ∈ 𝓕}` and the rate `δ t`, computed from the source data and the history
`x = (s, h)` of `t` rounds, all rounded to `S_{M t}` with the seed `w`. -/
noncomputable def gridIndex (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (M : ℕ → ℕ) (δ : ℕ → ℝ)
    (w : RoundingSeed α) (t : ℕ) (x : Source α × (Fin t → α × ℝ)) (k : α) : EReal :=
  rateIndex ((fun f (y : unitGrid (M t)) ↦ f y) '' 𝓕) L (δ t) (gridStat (M t) t w x) k

/-- The rule of KL-UCB-`d`-Transfer at round `n` (0-based) for the index `U`: the arm
`(Fintype.equivFin α).symm n` if `n < K`, otherwise the uniform law on the maximisers of `U`. -/
noncomputable def indexPolicyMeasure [Fintype α] (n : ℕ) (U : α → EReal) : Measure α :=
  if h : n < Fintype.card α then Measure.dirac ((Fintype.equivFin α).symm ⟨n, h⟩)
  else uniformOn {k | ∀ j, U j ≤ U k}

lemma isProbabilityMeasure_indexPolicyMeasure [Fintype α] [Nonempty α]
    [MeasurableSingletonClass α] (n : ℕ) (U : α → EReal) :
    IsProbabilityMeasure (indexPolicyMeasure n U) := by
  unfold indexPolicyMeasure
  split_ifs with h
  · infer_instance
  · obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ U Finset.univ_nonempty
    exact isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨k, fun j ↦ hk j (Finset.mem_univ j)⟩

/-- The law of the arm of round `n`, as a function of the seed and of the data, is measurable: it
factors through the counts `gridStat`. -/
lemma measurable_indexPolicyMeasure_gridIndex [Fintype α] [MeasurableSingletonClass α]
    (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (M : ℕ → ℕ) (δ : ℕ → ℝ) (n : ℕ) :
    Measurable fun p : RoundingSeed α × (Source α × (Fin n → α × ℝ)) ↦
      indexPolicyMeasure n (gridIndex 𝓕 L M δ p.1 n p.2) := by
  have h := measurable_of_countable fun z ↦ indexPolicyMeasure n
    (rateIndex ((fun f (y : unitGrid (M n)) ↦ f y) '' 𝓕) L (δ n) z)
  exact h.comp (measurable_gridStat (M n) n)

variable [Fintype α] [Nonempty α] [MeasurableSingletonClass α]

/-- The kernel of round `n` of the rounded learner, from the seed and the data. -/
noncomputable def gridKernel (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (M : ℕ → ℕ) (δ : ℕ → ℝ) (n : ℕ) :
    Kernel (RoundingSeed α × (Source α × (Fin n → α × ℝ))) α :=
  ⟨fun p ↦ indexPolicyMeasure n (gridIndex 𝓕 L M δ p.1 n p.2),
    measurable_indexPolicyMeasure_gridIndex 𝓕 L M δ n⟩

/-- The rounded learner for a fixed seed `w`: the rule of KL-UCB-`d`-Transfer with the index
`gridIndex 𝓕 L M δ w`. -/
noncomputable def seededTransfer (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (M : ℕ → ℕ) (δ : ℕ → ℝ)
    (w : RoundingSeed α) : TransferAlgorithm α where
  policy n := (gridKernel 𝓕 L M δ n).comap (Prod.mk w) measurable_prodMk_left
  isMarkovKernel_policy n := ⟨fun _ ↦ isProbabilityMeasure_indexPolicyMeasure n _⟩

/-- The law of the arm of round `n`: the rule of KL-UCB-`d`-Transfer for the index `gridIndex`. -/
lemma seededTransfer_policy (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (M : ℕ → ℕ) (δ : ℕ → ℝ)
    (w : RoundingSeed α) (n : ℕ) (x : Source α × (Fin n → α × ℝ)) :
    (seededTransfer 𝓕 L M δ w).policy n x = indexPolicyMeasure n (gridIndex 𝓕 L M δ w n x) := rfl

lemma measurable_seededTransfer (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (M : ℕ → ℕ) (δ : ℕ → ℝ) (n : ℕ)
    (a : α) : Measurable fun x : RoundingSeed α × (Source α × (Fin n → α × ℝ)) ↦
      (seededTransfer 𝓕 L M δ x.1).policy n x.2 {a} :=
  (gridKernel 𝓕 L M δ n).measurable_coe (measurableSet_singleton a)

/-- The **rounded learner** with the grid sequence `M` and the rate `δ` [INC-P013, def:algo,
def:schedule, def:fast-schedule]: the mixture of the learners `seededTransfer 𝓕 L M δ w` over the
seed `w`, as one transfer learner (Kuhn's theorem, `exists_transferAlgorithm_mixture`).
`Rounded-Transfer_M` is `roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate`, the learner of
def:schedule is `roundedTransfer 𝓕 L M explorationRate`, and that of def:fast-schedule is
`roundedTransfer 𝓕 L M (bonusRate ψ M)`. The choice of the mixture is immaterial: its law of the
game is characterised by `lintegral_gameMeasure_roundedTransfer`. -/
noncomputable def roundedTransfer (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (M : ℕ → ℕ) (δ : ℕ → ℝ) :
    TransferAlgorithm α :=
  (exists_transferAlgorithm_mixture (seedMeasure α) (seededTransfer 𝓕 L M δ)
    (measurable_seededTransfer 𝓕 L M δ)).choose

/-- **The law of the game of the rounded learner**: draw the seed `w`, then play
`seededTransfer 𝓕 L M δ w`. -/
lemma lintegral_gameMeasure_roundedTransfer (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (M : ℕ → ℕ) (δ : ℕ → ℝ)
    (ν' ν : Kernel α ℝ) [IsMarkovKernel ν'] [IsMarkovKernel ν] (N : SourceSpace α → α → ℕ) (T : ℕ)
    {f : Source α × (Fin T → α × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(gameMeasure ν' N ν (roundedTransfer 𝓕 L M δ) T) =
      ∫⁻ w, ∫⁻ x, f x ∂(gameMeasure ν' N ν (seededTransfer 𝓕 L M δ w) T) ∂(seedMeasure α) :=
  lintegral_gameMeasure_mixture (measurable_seededTransfer 𝓕 L M δ) (fun s f hf ↦
    ((exists_transferAlgorithm_mixture (seedMeasure α) (seededTransfer 𝓕 L M δ)
      (measurable_seededTransfer 𝓕 L M δ)).choose_spec ν T s f hf).2) ν' N hf

omit [MeasurableSpace α] [Fintype α] [Nonempty α] [MeasurableSingletonClass α] in
/-- Known case: at the rate `δ_t` the index is that of KL-UCB-`d`-Transfer. -/
lemma statIndex_eq_rateIndex {S : Finset ℝ} (𝓖 : Set (S → ℝ)) (L : α → ℝ) (t : ℕ) :
    statIndex 𝓖 L t = rateIndex 𝓖 L (explorationRate t) := rfl

omit [Nonempty α] [MeasurableSingletonClass α] in
/-- Known case: for the index of KL-UCB-`d`-Transfer, the rule is that of KL-UCB-`d`-Transfer. -/
lemma lawPolicyMeasure_eq_indexPolicyMeasure {S : Finset ℝ} (𝓖 : Set (S → ℝ)) (L : α → ℝ) (n : ℕ)
    (z : (α → ℕ) × (α → S → ℕ) × (α → ℕ) × (α → S → ℕ)) :
    lawPolicyMeasure 𝓖 L n z = indexPolicyMeasure n (statIndex 𝓖 L n z) := rfl

/-- Known case [INC-P013, def:algo]: on the fixed grid `S_M`, with the rate `δ_t`, the rounded
learner plays KL-UCB-`d`-Transfer on `S_M` on the rounded data. -/
lemma seededTransfer_policy_const (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (M : ℕ) (w : RoundingSeed α)
    (n : ℕ) (x : Source α × (Fin n → α × ℝ)) :
    (seededTransfer 𝓕 L (fun _ ↦ M) explorationRate w).policy n x =
      (klucbLawTransfer ((fun f (y : unitGrid M) ↦ f y) '' 𝓕) L).policy n
        (roundSource M w.1 x.1, roundHist M w.2 x.2) := rfl

/-! ### Schedules -/

/-- A **grid schedule** [INC-P013, def:schedule]: `(M_t)_{t ≥ 1}` nondecreasing, `M_t ≥ 1`,
`M_t → ∞` and `M_t / log log t → 0`. The value `M 0` plays no role. -/
structure IsGridSchedule (M : ℕ → ℕ) : Prop where
  /-- The grid sizes `M_t`, `t ≥ 1`, are nondecreasing. -/
  monotoneOn : MonotoneOn M (Set.Ici 1)
  /-- The grid sizes `M_t`, `t ≥ 1`, are positive. -/
  one_le : ∀ t, 1 ≤ t → 1 ≤ M t
  /-- The grid is refined without end. -/
  tendsto_atTop : Tendsto M atTop atTop
  /-- The grid grows more slowly than `log log t`. -/
  tendsto_div : Tendsto (fun t : ℕ ↦ (M t : ℝ) / Real.log (Real.log t)) atTop (𝓝 0)

/-- The functions `ψ : ℕ_{≥ 1} → [0, ∞)` of the exploration bonus [INC-P013, def:fast-schedule]:
nondecreasing, with `ψ(m) → ∞`. The value `ψ 0` plays no role. -/
structure IsBonus (ψ : ℕ → ℝ) : Prop where
  /-- `ψ` is nondecreasing on the integers `m ≥ 1`. -/
  monotoneOn : MonotoneOn ψ (Set.Ici 1)
  /-- `ψ` is nonnegative on the integers `m ≥ 1`. -/
  nonneg : ∀ m, 1 ≤ m → 0 ≤ ψ m
  /-- `ψ` is unbounded. -/
  tendsto_atTop : Tendsto ψ atTop atTop

/-- A **fast grid schedule** for `ψ` [INC-P013, def:fast-schedule]: `(M_t)_{t ≥ 1}` nondecreasing,
`M_t ≥ 1`, `M_t → ∞` and `M_t ψ(M_t) / log t → 0`. -/
structure IsFastGridSchedule (ψ : ℕ → ℝ) (M : ℕ → ℕ) : Prop where
  /-- The grid sizes `M_t`, `t ≥ 1`, are nondecreasing. -/
  monotoneOn : MonotoneOn M (Set.Ici 1)
  /-- The grid sizes `M_t`, `t ≥ 1`, are positive. -/
  one_le : ∀ t, 1 ≤ t → 1 ≤ M t
  /-- The grid is refined without end. -/
  tendsto_atTop : Tendsto M atTop atTop
  /-- The bonus is negligible with respect to `log t`. -/
  tendsto_div : Tendsto (fun t : ℕ ↦ (M t : ℝ) * ψ (M t) / Real.log t) atTop (𝓝 0)

/-- The exploration rate with bonus `δ⁺_t = δ_t + ω(M_t)`, `ω(m) = (m + 1) ψ(m)`
[INC-P013, def:fast-schedule]. -/
noncomputable def bonusRate (ψ : ℕ → ℝ) (M : ℕ → ℕ) (t : ℕ) : ℝ :=
  explorationRate t + ((M t : ℝ) + 1) * ψ (M t)

/-- The pair `(M, δ)` of a grid sequence and a rate is that of one of the two learners of
[INC-P013, sec:refined]: a grid schedule with the rate `δ_t` (def:schedule), or a fast grid schedule
for some `ψ` with the rate `δ⁺_t` (def:fast-schedule). -/
def IsRoundedSchedule (M : ℕ → ℕ) (δ : ℕ → ℝ) : Prop :=
  (IsGridSchedule M ∧ δ = explorationRate) ∨
    ∃ ψ, IsBonus ψ ∧ IsFastGridSchedule ψ M ∧ δ = bonusRate ψ M

/-! ### The counts of the proofs -/

open Classical in
/-- The count `𝒜_T = ∑_{t=K}^{T-1} 𝟙(U_k(t) < m)` [INC-P013, Appendix sec:proof-refined], for the
arm `k` (the paper's `i⋆`) and the level `m` (the paper's `μ⋆ - ε`), read on the seed `w` and on the
game `x` of `T` rounds. -/
noncomputable def lowIndexCount (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (M : ℕ → ℕ) (δ : ℕ → ℝ)
    (w : RoundingSeed α) (k : α) (m : ℝ) {T : ℕ} (x : Source α × (Fin T → α × ℝ)) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧
    gridIndex 𝓕 L M δ w t (x.1, Fin.take t t.isLt.le x.2) k < (m : EReal)).card

open Classical in
/-- The count `𝓑_T = ∑_{t=K}^{T-1} 𝟙(A_{t+1} = a, U_a(t) ≥ m)`
[INC-P013, Appendix sec:proof-refined], for the level `m` (the paper's `μ⋆ - ε`); the paper's
`A_{t+1}` is the arm of the round `t` (0-based). -/
noncomputable def highPullCount (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (M : ℕ → ℕ) (δ : ℕ → ℝ)
    (w : RoundingSeed α) (a : α) (m : ℝ) {T : ℕ} (x : Source α × (Fin T → α × ℝ)) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧ (x.2 t).1 = a ∧
    (m : EReal) ≤ gridIndex 𝓕 L M δ w t (x.1, Fin.take t t.isLt.le x.2) a).card

open Classical in
/-- The count `𝓑⁰_T = ∑_{s=1}^T 𝟙(∃ m ≥ M_s, s 𝒦_inf(ν̂^m_{a,s}, μ) ≤ δ)`
[INC-P013, lem:sub-sched], for the level `μ` (the paper's `μ⋆ - ε`) and `δ` (the paper's `δ̄_T`),
read on the stack `X` of the arm `a` and its uniform variables `W`. The law `P` is the empirical law
`ν̂^m_{a,s}` of the first `s` values rounded to `S_m`, a probability law since `s ≥ 1`. -/
noncomputable def gridSubCount (M : ℕ → ℕ) (δ μ : ℝ) (T : ℕ) (W : ℕ → I) (X : ℕ → ℝ) : ℕ :=
  ((Finset.Icc 1 T).filter fun s ↦ ∃ m ≥ M s, ∃ P : ProbabilityMeasure ℝ,
    (P : Measure ℝ) =
      (s : ℝ≥0∞)⁻¹ • ∑ j ∈ Finset.range s, Measure.dirac (roundPoint m (X j) (W j)) ∧
    (s : ℝ≥0∞) * kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) P μ ≤ ENNReal.ofReal δ).card

/-! ### Checks -/

lemma log_log_max_pos (t : ℕ) : 0 < Real.log (Real.log (max (t : ℝ) 3)) :=
  Real.log_pos ((Real.lt_log_iff_exp_lt (by positivity)).2
    (Real.exp_one_lt_three.trans_le (le_max_right _ _)))

lemma tendsto_log_log_natCast : Tendsto (fun t : ℕ ↦ Real.log (Real.log t)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- Witness: the grid schedule `M_t = ⌈(log log (t ∨ 3))^{1/2}⌉` of [INC-P013, def:schedule]. -/
lemma isGridSchedule_sqrt_log_log :
    IsGridSchedule fun t ↦ ⌈√(Real.log (Real.log (max (t : ℝ) 3)))⌉₊ := by
  have hev : ∀ᶠ t : ℕ in atTop, max (t : ℝ) 3 = t := by
    filter_upwards [eventually_ge_atTop 3] with t ht
    exact max_eq_left (by exact_mod_cast ht)
  have hlim : Tendsto (fun t : ℕ ↦ √(Real.log (Real.log (max (t : ℝ) 3)))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_log_log_natCast.congr' (hev.mono fun t h ↦ by
      simp only [h]))
  refine ⟨fun s _ t _ hst ↦ ?_, fun t _ ↦ Nat.one_le_ceil_iff.2 (Real.sqrt_pos.2
    (log_log_max_pos t)), tendsto_nat_ceil_atTop.comp hlim, ?_⟩
  · have h3 : (1 : ℝ) < Real.log (max (s : ℝ) 3) := (Real.lt_log_iff_exp_lt (by positivity)).2
      (Real.exp_one_lt_three.trans_le (le_max_right _ _))
    have : (s : ℝ) ≤ t := by exact_mod_cast hst
    gcongr
  · have h := ((tendsto_nat_ceil_div_atTop (R := ℝ)).comp hlim).mul
      (tendsto_inv_atTop_zero.comp hlim)
    rw [one_mul] at h
    refine h.congr' (hev.mono fun t ht ↦ ?_)
    simp only [Function.comp_apply]
    rw [← div_eq_mul_inv, div_div, Real.mul_self_sqrt (log_log_max_pos t).le, ht]

/-- Witness: `ψ(m) = m` is a bonus function. -/
lemma isBonus_natCast : IsBonus fun m ↦ (m : ℝ) :=
  ⟨fun _ _ _ _ h ↦ by exact_mod_cast h, fun m _ ↦ m.cast_nonneg, tendsto_natCast_atTop_atTop⟩

/-- Witness: a grid schedule is a fast grid schedule for `ψ(m) = m`. -/
lemma IsGridSchedule.isFastGridSchedule {M : ℕ → ℕ} (hM : IsGridSchedule M) :
    IsFastGridSchedule (fun m ↦ (m : ℝ)) M := by
  refine ⟨hM.monotoneOn, hM.one_le, hM.tendsto_atTop, ?_⟩
  have h1 : Tendsto (fun t : ℕ ↦ Real.log (Real.log t) ^ 2 / Real.log t) atTop (𝓝 0) :=
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h := (hM.tendsto_div.pow 2).mul h1
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_log_log_natCast.eventually_gt_atTop 0] with t ht
  field_simp

/-- Witness: each of the two learners of [INC-P013, sec:refined] exists. -/
lemma IsGridSchedule.isRoundedSchedule {M : ℕ → ℕ} (hM : IsGridSchedule M) :
    IsRoundedSchedule M explorationRate ∧ IsRoundedSchedule M (bonusRate (fun m ↦ (m : ℝ)) M) :=
  ⟨.inl ⟨hM, rfl⟩, .inr ⟨_, isBonus_natCast, hM.isFastGridSchedule, rfl⟩⟩

/-- Exclusion: a fixed grid is not a grid schedule. -/
lemma not_isGridSchedule_const (m : ℕ) : ¬ IsGridSchedule fun _ ↦ m := fun h ↦
  not_tendsto_const_atTop m atTop h.tendsto_atTop

/-- Known case: without bonus, the rate is `δ_t`. -/
lemma bonusRate_zero (M : ℕ → ℕ) : bonusRate (fun _ ↦ 0) M = explorationRate := by
  ext t
  simp [bonusRate]

end Incognita.TransferBandits
