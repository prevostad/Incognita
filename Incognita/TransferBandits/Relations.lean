/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.Relations
public import Incognita.TransferBandits.Consistency
public import Incognita.TransferBandits.Checks
public import Incognita.TransferBandits.DriftSets
public import Incognita.TransferBandits.LawDrift
public import Incognita.TransferBandits.PriorGame
public import Incognita.TransferBandits.Means
public import Incognita.TransferBandits.SourceKL
public import Incognita.TransferBandits.SizeRules
public import Incognita.TransferBandits.LMLHistory
public import Incognita.P003.Wald
public import Incognita.P002.LowerBound
public import Incognita.ForLML.InformationTheory.KullbackLeibler.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # Relations between the consistency notions of TransferBandits and BatchedBandits

Relations between the bandit consistency of
[INC-P003, Definition `def:consistency`] (`IsConsistentOnUnit`), the classical consistency of
LMLExplore (`LMLExplore.Bandits.IsConsistent`, in terms of the expected regret) and the
consistency at the batch ends of [INC-P006, Definition `def:consistent`]
(`Incognita.BatchedBandits.IsConsistentAtBatchEnds`), and between the two classes of instances
`𝒫^K` [INC-P003, Definition `def:instance`] and `𝒫` [INC-P006, Definition `def:instance`].

## Main statements

* `Relations.mem_unitBandits_iff_forall_mem_unitLaws`: `ν ∈ 𝒫^K` iff every law `ν a` is in the set
  `unitLaws` of BatchedBandits.
* `Relations.batchedBandits_unitBandits_eq_inter`: `𝒫 = 𝒫^K ∩ {m⋆ < 1}`; the two classes are not the
  same object (an instance with an arm `δ_1` is in `𝒫^K` and not in `𝒫`).
* `Relations.isConsistentOnUnit_iff_isConsistentAtBatchEnds_sequential`: a learner is consistent
  on `𝒫^K` in the sense of P003 iff it is consistent at the batch ends of `𝖲_s` on `𝒫^K`, for any
  `s`.
* `Relations.isConsistentOnUnit_iff_bandits_isConsistent`: P003's pull-count consistency on
  `𝒫^K` is LMLExplore's regret-based consistency on `𝒫^K` (finitely many arms).
* `LMLExplore.Bandits.IsConsistent.isConsistentOnUnit`: LMLExplore's regret-based consistency on
  the bandits with rewards in `[0, 1]` gives P003's pull-count consistency on `𝒫^K`, from the
  BatchedBandits lemma `LMLExplore.Bandits.IsConsistent.isConsistentAtBatchEnds`
  (`Δ_a E[N_a(T)] ≤ E[R_T]`); the former names
  `Relations.isConsistentOnUnit_of_isConsistent_of_isConsistentAtBatchEnds` and
  `Incognita.P003.isConsistentOnUnit_of_isConsistent` are deprecated aliases of it.
* `Relations.isConsistentOnUnit_klucb`: LMLExplore's KL-UCB is consistent on `𝒫^K` in the sense
  of P003.
* `Relations.isConsistentAtBatchEnds_of_isConsistentOnUnit`: a learner consistent on `𝒫^K` in the
  sense of P003 is consistent at the batch ends of every grid on `𝒫`.

Implications between the nodes of [INC-P003], each from the frozen statement of the stronger node
taken as a hypothesis:

* `Relations.priorCounts_isSizeRule_of_stoppedCounts_isSizeRule`: `prop:stopped-games` (a) gives
  `lem:prior-game` (b).
* `Relations.lookahead_not_isSizeRule_of_lookahead_divergence`: `thm:main` (b) gives
  `lem:lookahead`.
* `Relations.fundamental_inequality_of_divergence_decomposition`: `thm:main` (a) gives
  `cor:fundamental`.
* `Relations.isConsistent_one_of_isConsistent_anti_of_drift_all_pairs`: `prop:drift` (d) and
  `prop:classes` (a) give `prop:classes` (b).
* `Relations.drift_all_pairs_of_drift_meanBand_inclusions`: `prop:drift` (c) gives
  `prop:drift` (d).
* `Relations.exists_isConsistent_of_ofAlgorithm_isConsistent`: `prop:witness` (first claim) gives
  `prop:witness` (last claim).
* `Relations.not_isConsistent_of_fail_constSize`: failure on `(ν, ν)` with deterministic source
  sizes puts a transfer learner outside every `𝒞_L` (links the second conjunct of `prop:exclusion`
  to the first).
* `Relations.drift_of_twoSided_of_drift_of_mem_meanBand`: `prop:drift` (b) gives `prop:drift` (a).
* `Relations.drift_witness_exclusion_self_of_drift_of_twoSided`: `prop:drift` (a) gives the first
  claim of `prop:drift` (e).
* `Relations.not_meanBand_one_subset_driftBound_of_drift_witness_exclusion`: the exclusion of
  `prop:drift` (e) is the boundary case `L = 𝟏` of `prop:drift` (c) (no contradiction).
* `Relations.wald_integral_of_wald_lintegral`: `lem:wald`, nonnegative part, gives its integrable
  real part.
* `Relations.lml_history_map_of_lml_history_condDistrib`: `lem:lml-history`, first paragraph, with
  the conditional laws of the second (the target's first two claims, assumed), gives the law of
  LML's history (not an implication between the nodes under the target's hypotheses).

Implications between the nodes of [INC-P008], each from the frozen statements of the stronger
nodes taken as hypotheses:

* `Relations.source_lower_bound_gt_of_lower_bound_gt`: `thm:main` (ii), with [INC-P003,
  `lem:prior-game` (b)], gives `cor:source` (ii) (Theorem 2(ii) of [PMRM26]).
* `Relations.source_lower_bound_le_of_lower_bound_lt_of_lower_bound_eq`: `thm:main` (i) and (iii),
  with [INC-P003, `lem:prior-game` (b)], give `cor:source` (i) (Theorem 2(i) of [PMRM26]).

Implications between the nodes of [INC-P002], each from the frozen statements of the stronger
nodes taken as hypotheses:

* `Relations.optimal_tendsto_pulls_of_lower_bound_of_upper_bound_transfer`: `prop:lower` and
  `thm:main` (ii), with the consistency claim of `cor:optimal`, give the pull counts of
  `cor:optimal` (the lower and the upper bound of `Θ` meet).
* `Relations.tv_strict_gain_self_of_tv_strict_gain_of_projection`: `prop:tv` (b) and
  `lem:projection` give `prop:tv` (c).
* `Relations.criteria_source_helps_mean_of_criteria_source_helps`: `prop:criteria` (b) for every
  test class, with `lem:projection`, gives its case of the mean gap.
* `Relations.probVecs_eq_simplex` (same object): `𝒫_S` of [INC-P002, `def:laws`] is LMLExplore's
  `simplex S`.

The same lemma in two papers:

* `Relations.kl_ber_lower_bound_of_kl_lower`, `Relations.kl_lower_of_kl_ber_lower_bound`:
  [INC-P002, `lem:kl-lower`] (`kl(p, p̃) ≥ p ln (1 / p̃) - ln 2`) and [INC-P008, `lem:kl`]
  (`kl(p, q) ≥ (1 - p) ln (1 / (1 - q)) - ln 2`) imply each other, through
  `kl(1 - p, 1 - q) = kl(p, q)`.

Same objects:

* `Relations.bestMean_eq_integral_bestArm`, `Relations.gap_eq_bestMean_sub`: the best mean
  `μ⋆ = bestMean ν` of [INC-P008] is the mean of LML's `bestArm ν`, and LML's gap is `μ⋆ - μ_a`.

* `Relations.onlineCount_eq_pullCount'`: the pull counts `N_a(T)` of an online history are LML's
  `pullCount'`.
* `Relations.map_snd_stepKernel_bandit_eq_stepKernel`: for fixed source data `s`,
  `Incognita.TransferBandits.stepKernel` is the `(action, reward)` marginal of LML's
  `Learning.stepKernel` for the section algorithm `π(s)`.
* `Relations.exists_priorStrategy_state_eq_hist`,
  `Relations.exists_priorStrategy_counts_eq_pullCount`: a bandit algorithm played in LML's array
  model is a prior bandit game of [INC-P003, `def:prior-game`] (pointwise, the indices of the
  stacks exchanged); the converse fails pointwise.
* `Relations.isSizeRule_pullCount_arrayModel`: hence the pull counts of LML's array model after `T'`
  rounds form a size rule.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter

open scoped Topology ENNReal unitInterval

namespace Incognita.TransferBandits.Relations

variable {α : Type*} [MeasurableSpace α]

/-- **Same object**: an instance of `𝒫^K` [INC-P003, Definitions `def:laws` and `def:instance`] is a
kernel whose laws are all in the set `𝓜 = unitLaws` of the laws on `[0, 1]` of BatchedBandits
[INC-P006, Definition `def:instance`]. -/
lemma mem_unitBandits_iff_forall_mem_unitLaws {ν : Kernel α ℝ} :
    ν ∈ unitBandits α ↔ ∀ a, ν a ∈ Incognita.BatchedBandits.unitLaws :=
  ⟨fun h a ↦ ⟨h.1.isProbabilityMeasure a, h.2 a⟩, fun h ↦ ⟨⟨fun a ↦ (h a).1⟩, fun a ↦ (h a).2⟩⟩

/-- The class `𝒫` of BatchedBandits [INC-P006, Definition `def:instance`] is the class `𝒫^K` of
TransferBandits [INC-P003, Definitions `def:laws` and `def:instance`] restricted to the instances
whose largest mean is below `1`. -/
lemma batchedBandits_unitBandits_eq_inter :
    Incognita.BatchedBandits.unitBandits α = unitBandits α ∩ {ν | (⨆ a, (ν a)[id]) < 1} := by
  ext ν
  simp only [Incognita.BatchedBandits.unitBandits, Incognita.BatchedBandits.unitLaws, unitBandits,
    Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hm⟩
    exact ⟨⟨⟨fun a ↦ (h a).1⟩, fun a ↦ (h a).2⟩, hm⟩
  · rintro ⟨⟨hM, h⟩, hm⟩
    exact ⟨fun a ↦ ⟨hM.isProbabilityMeasure a, h a⟩, hm⟩

@[deprecated (since := "2026-11-19")]
alias batchedUnitBandits_eq_inter := batchedBandits_unitBandits_eq_inter

/-- `𝒫 ⊆ 𝒫^K`. -/
lemma batchedBandits_unitBandits_subset :
    Incognita.BatchedBandits.unitBandits α ⊆ unitBandits α := by
  rw [batchedBandits_unitBandits_eq_inter]
  exact Set.inter_subset_left

@[deprecated (since := "2026-11-19")]
alias batchedUnitBandits_subset := batchedBandits_unitBandits_subset

/-- With finitely many arms, an arm is suboptimal in the sense of P003 (some arm has a larger mean)
iff its gap is positive, the sense of P006 and of LML. -/
lemma gap_pos_iff_exists_lt [Finite α] {ν : Kernel α ℝ} {a : α} :
    0 < gap ν a ↔ ∃ b, (ν a)[id] < (ν b)[id] := by
  have : Nonempty α := ⟨a⟩
  rw [gap, sub_pos]
  exact lt_ciSup_iff (Finite.bddAbove_range _)

/-- **Same object**: the best mean `μ⋆ = bestMean ν` of [INC-P008] (and [INC-P002]) is the mean of
LML's best arm `bestArm ν` (LMLExplore's `iSup_integral_eq_integral_bestArm`). -/
lemma bestMean_eq_integral_bestArm [Fintype α] [Nonempty α] (ν : Kernel α ℝ) :
    bestMean ν = (ν (bestArm ν))[id] :=
  LMLExplore.Bandits.iSup_integral_eq_integral_bestArm ν

/-- **Same object**: LML's gap of an arm is `μ⋆ - μ_a` with `μ⋆ = bestMean ν`; so an arm is
suboptimal in the sense of [INC-P008] (`μ_a < μ⋆`) iff its gap is positive. -/
lemma gap_eq_bestMean_sub (ν : Kernel α ℝ) (a : α) : gap ν a = bestMean ν - (ν a)[id] :=
  rfl

variable [DecidableEq α]

/-- **Same object** [INC-P003, Definition `def:consistency`; INC-P006, Definition
`def:consistent`]: a learner is consistent on `𝒫^K` in the sense of P003 (pull counts at every
horizon) iff it is consistent at the batch ends of the sequential grid `𝖲_s` on `𝒫^K`. The batch
ends of `𝖲_s` are `s, s + 1, …`, and a limit along every horizon is a limit along the horizons
`≥ s`. -/
lemma isConsistentOnUnit_iff_isConsistentAtBatchEnds_sequential [Finite α] {K s : ℕ}
    (hs : max 2 K ≤ s) {alg : Algorithm Unit α ℝ} :
    IsConsistentOnUnit alg ↔ Incognita.BatchedBandits.IsConsistentAtBatchEnds alg
      (Incognita.BatchedBandits.Grid.sequential s hs) (unitBandits α) := by
  constructor
  · intro h ν hν _ c hc p hp
    exact (h ν hν.2 c (gap_pos_iff_exists_lt.mp hc) p hp).comp
      (Incognita.BatchedBandits.Grid.sequential s hs).strictMono.tendsto_atTop
  · intro h ν _ hν a ha c hc
    have hψ : Tendsto (fun n : ℕ ↦ n - s + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + s, fun n hn ↦ by omega⟩
    refine ((h ν ⟨inferInstance, hν⟩ a (gap_pos_iff_exists_lt.mpr ha) c hc).comp hψ).congr' ?_
    filter_upwards [eventually_ge_atTop s] with n hn
    simp only [Function.comp_apply]
    rw [Incognita.BatchedBandits.Grid.sequential_t (by omega),
      show s + (n - s + 1) - 1 = n by omega]

/-- **Same object** [INC-P003, Definition `def:consistency`; LS, Definition 16.1]: with finitely
many arms, P003's consistency on `𝒫^K` (pull counts) is LMLExplore's consistency on `𝒫^K`
(expected regret). Proved through the sequential grid `𝖲_2` and [INC-P006, Theorem
`thm:main`(iii)] (`Incognita.BatchedBandits.isConsistentAtBatchEnds_sequential_iff`, which does not
assume `E ⊆ 𝒫`). -/
lemma isConsistentOnUnit_iff_bandits_isConsistent [Finite α] [MeasurableSingletonClass α]
    {alg : Algorithm Unit α ℝ} :
    IsConsistentOnUnit alg ↔ LMLExplore.Bandits.IsConsistent alg (unitBandits α) :=
  (isConsistentOnUnit_iff_isConsistentAtBatchEnds_sequential (K := 0) le_rfl).trans
    (Incognita.BatchedBandits.isConsistentAtBatchEnds_sequential_iff _)

@[deprecated (since := "2026-11-19")]
alias isConsistentOnUnit_iff_isConsistent := isConsistentOnUnit_iff_bandits_isConsistent

/-- Pull-count consistency on `𝒫^K` [INC-P003, Definition `def:consistency`] follows from
LMLExplore's regret-based consistency over the bandits with rewards in `[0, 1]`, through the
BatchedBandits lemma `LMLExplore.Bandits.IsConsistent.isConsistentAtBatchEnds`
(`Δ_a E[N_a(T)] ≤ E[R_T]`); on `𝖲_2` the batch ends are every horizon `T ≥ 2`. -/
lemma _root_.LMLExplore.Bandits.IsConsistent.isConsistentOnUnit [Finite α]
    [MeasurableSingletonClass α] {alg : Algorithm Unit α ℝ}
    (h : LMLExplore.Bandits.IsConsistent alg {ν : Kernel α ℝ | ∀ a, ∀ᵐ x ∂(ν a), x ∈ Set.Icc 0 1}) :
    IsConsistentOnUnit alg :=
  (isConsistentOnUnit_iff_isConsistentAtBatchEnds_sequential (K := 0) le_rfl).mpr
    ((h.isConsistentAtBatchEnds _).mono fun _ hν ↦ hν.2)

@[deprecated (since := "2026-11-19")]
alias isConsistentOnUnit_of_isConsistent_of_isConsistentAtBatchEnds :=
  LMLExplore.Bandits.IsConsistent.isConsistentOnUnit

/-- LMLExplore's KL-UCB [CGMMS13] is consistent on `𝒫^K` in the sense of pull counts
[INC-P003, Definition `def:consistency`]. -/
lemma isConsistentOnUnit_klucb [Fintype α] [Nonempty α] [StandardBorelSpace α]
    [MeasurableSingletonClass α] : IsConsistentOnUnit (LMLExplore.Bandits.klucb (α := α)) :=
  LMLExplore.Bandits.KLUCB.isConsistent.isConsistentOnUnit

/-- A learner consistent on `𝒫^K` in the sense of P003 [INC-P003, Definition `def:consistency`] is
consistent at the batch ends of every grid on `𝒫` [INC-P006, Definition `def:consistent`]. -/
lemma isConsistentAtBatchEnds_of_isConsistentOnUnit [Finite α] [MeasurableSingletonClass α]
    {alg : Algorithm Unit α ℝ} (h : IsConsistentOnUnit alg) {K : ℕ}
    (g : Incognita.BatchedBandits.Grid K) :
    Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g
      (Incognita.BatchedBandits.unitBandits α) :=
  ((isConsistentOnUnit_iff_bandits_isConsistent.mp h).isConsistentAtBatchEnds g).mono
    batchedBandits_unitBandits_subset

/-! ### Implications between the nodes of P003

Each lemma takes a frozen statement of [INC-P003] as a hypothesis, in the form of its frozen type
at the arms `α` (the hypothesis `2 ≤ Fintype.card α` included), and derives another node, with the
same hypotheses. -/

/-- **Implication** [INC-P003, Proposition `prop:stopped-games` (a) ⇒ Lemma `lem:prior-game` (b)]:
the stopped counts of a prior game form a size rule with `|N'| ≤ T'` (the frozen statement
`Incognita.Statements.P003.stoppedCounts_isSizeRule`, hypothesis `h`); at the constant stopping
time `τ ≡ T'` they are the counts of the prior game over `T'` rounds, so these form a size rule
with `N'_k ≤ |N'| ≤ T'` (`Incognita.Statements.P003.priorCounts_isSizeRule`). -/
lemma priorCounts_isSizeRule_of_stoppedCounts_isSizeRule [Fintype α]
    (hK : 2 ≤ Fintype.card α)
    (h : 2 ≤ Fintype.card α → ∀ (g : PriorStrategy α) {T' : ℕ} {τ : SourceSpace α → ℕ},
      g.IsStoppingTime T' τ →
        IsSizeRule (g.stoppedCounts τ) ∧ ∀ ω, ∑ a, g.stoppedCounts τ ω a ≤ T')
    (g : PriorStrategy α) (T' : ℕ) :
    IsSizeRule (g.counts T') ∧ ∀ ω a, g.counts T' ω a ≤ T' := by
  have h' := h hK g (PriorStrategy.isStoppingTime_const g T')
  refine ⟨h'.1, fun ω a ↦ ?_⟩
  calc g.counts T' ω a ≤ ∑ b, g.counts T' ω b :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
    _ ≤ T' := h'.2 ω

/-- **Implication** [INC-P003, Theorem `thm:main` (b) ⇒ Lemma `lem:lookahead`]: the frozen
statement `Incognita.Statements.P003.lookahead_divergence` (hypothesis `h`) contains the claim of
`lem:lookahead` (`Incognita.Statements.P003.lookahead_not_isSizeRule`: the look-ahead map is a
measurable, bounded size map and not a size rule) as its first three conjuncts; its hypotheses hold
on every finite type of arms, at `p = 1/4`, `q = 1/2`, the learner that always pulls `a₁`, `T = 0`,
`ν = δ_0` and the Bernoulli sources `ν' = Ber(1/4)^K`, `ν₂'` equal to `ν'` except
`ν₂'_{a₁} = Ber(1/2)`. -/
lemma lookahead_not_isSizeRule_of_lookahead_divergence [Fintype α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) (a₁ : α)
    (h : 2 ≤ Fintype.card α → ∀ (a₁ : α) {p q : I}, (p : ℝ) ∈ Set.Ioo 0 1 →
      (q : ℝ) ∈ Set.Ioo 0 1 → p ≠ q → ∀ (π : TransferAlgorithm α) (T : ℕ) {ν ν' ν₂' : Kernel α ℝ},
      ν ∈ unitBandits α → ν' ∈ unitBandits α → ν' a₁ = Ber((1 : ℝ), 0, p) →
      ν₂' a₁ = Ber((1 : ℝ), 0, q) → (∀ a, a ≠ a₁ → ν₂' a = ν' a) →
      Measurable (lookahead a₁) ∧ (∃ M : ℕ, ∀ ω a, lookahead a₁ ω a ≤ M) ∧
        ¬ IsSizeRule (lookahead a₁) ∧
        klDiv (gameMeasure ν' (lookahead a₁) ν π T) (gameMeasure ν₂' (lookahead a₁) ν π T) =
          2 * klDiv (Ber((1 : ℝ), 0, p)) (Ber((1 : ℝ), 0, q)) ∧
        ∑ a, (∫⁻ x, (sourceCount a x.1 : ℝ≥0∞) ∂(gameMeasure ν' (lookahead a₁) ν π T)) *
            klDiv (ν' a) (ν₂' a) +
          ∑ a, (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (lookahead a₁) ν π T)) *
            klDiv (ν a) (ν a) =
          ENNReal.ofReal (2 - p) * klDiv (Ber((1 : ℝ), 0, p)) (Ber((1 : ℝ), 0, q)) ∧
        ENNReal.ofReal (2 - p) * klDiv (Ber((1 : ℝ), 0, p)) (Ber((1 : ℝ), 0, q)) <
          2 * klDiv (Ber((1 : ℝ), 0, p)) (Ber((1 : ℝ), 0, q))) :
    Measurable (lookahead a₁) ∧ (∃ M : ℕ, ∀ ω a, lookahead a₁ ω a ≤ M) ∧
      ¬ IsSizeRule (lookahead a₁) := by
  let p : I := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hpq : p ≠ q := fun hpq ↦ by
    have := congrArg Subtype.val hpq
    norm_num [p, q] at this
  obtain ⟨h1, h2, h3, -⟩ := h hK a₁ (p := p) (q := q) (by norm_num [p]) (by norm_num [q]) hpq
    (TransferAlgorithm.constArm a₁) 0 (ν := Kernel.const α (Measure.dirac 0))
    (ν' := LMLExplore.Bandits.bernoulliBandit fun _ ↦ p)
    (ν₂' := LMLExplore.Bandits.bernoulliBandit fun a ↦ if a = a₁ then q else p)
    (const_dirac_mem_unitBandits ⟨le_rfl, zero_le_one⟩) (bernoulliBandit_mem_unitBandits _)
    (LMLExplore.Bandits.bernoulliBandit_apply _ _)
    (by simp [LMLExplore.Bandits.bernoulliBandit_apply])
    (fun a ha ↦ by simp [LMLExplore.Bandits.bernoulliBandit_apply, ha])
  exact ⟨h1, h2, h3⟩

omit [DecidableEq α] in
/-- **Implication** [INC-P003, Theorem `thm:main` (a) ⇒ Corollary `cor:fundamental`]: the
divergence decomposition (the frozen statement `Incognita.Statements.P003.divergence_decomposition`,
hypothesis `h`), with the data-processing inequality `kl(E_P[Z], E_{P₂}[Z]) ≤ KL(P, P₂)` for `Z`
with values in `[0, 1]` [GMS19, Lemma 1] and `E_P[N'_k] = E_{ν'}[N'_k]`, gives the fundamental
inequality (`Incognita.Statements.P003.fundamental_inequality`), same hypotheses, same terms. -/
lemma fundamental_inequality_of_divergence_decomposition [Fintype α]
    (hK : 2 ≤ Fintype.card α)
    (h : 2 ≤ Fintype.card α → ∀ {N : SourceSpace α → α → ℕ}, IsSizeRule N →
      ∀ (π : TransferAlgorithm α) (T : ℕ) {ν ν' ν₂ ν₂' : Kernel α ℝ}, ν ∈ unitBandits α →
      ν' ∈ unitBandits α → ν₂ ∈ unitBandits α → ν₂' ∈ unitBandits α →
      (∀ a, ∫⁻ ω, (N ω a : ℝ≥0∞) ∂(sourceMeasure ν') < ∞) →
      klDiv (gameMeasure ν' N ν π T) (gameMeasure ν₂' N ν₂ π T) =
        ∑ a, (∫⁻ x, (sourceCount a x.1 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T)) *
            klDiv (ν' a) (ν₂' a) +
          ∑ a, (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T)) *
            klDiv (ν a) (ν₂ a))
    {N : SourceSpace α → α → ℕ} (hN : IsSizeRule N) (π : TransferAlgorithm α) (T : ℕ)
    {ν ν' ν₂ ν₂' : Kernel α ℝ} (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α)
    (hν₂ : ν₂ ∈ unitBandits α) (hν₂' : ν₂' ∈ unitBandits α)
    (hfin : ∀ a, ∫⁻ ω, (N ω a : ℝ≥0∞) ∂(sourceMeasure ν') < ∞)
    {Z : Source α × (Fin T → α × ℝ) → ℝ} (hZ : Measurable Z) (hZ01 : ∀ x, Z x ∈ Set.Icc 0 1) :
    klDiv (Ber((1 : ℝ), 0, Set.projIcc 0 1 zero_le_one (∫ x, Z x ∂(gameMeasure ν' N ν π T))))
        (Ber((1 : ℝ), 0, Set.projIcc 0 1 zero_le_one (∫ x, Z x ∂(gameMeasure ν₂' N ν₂ π T)))) ≤
      ∑ a, (∫⁻ ω, (N ω a : ℝ≥0∞) ∂(sourceMeasure ν')) * klDiv (ν' a) (ν₂' a) +
      ∑ a, (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T)) * klDiv (ν a) (ν₂ a) := by
  have : IsMarkovKernel ν := hν.1
  have : IsMarkovKernel ν' := hν'.1
  have : IsMarkovKernel ν₂ := hν₂.1
  have : IsMarkovKernel ν₂' := hν₂'.1
  refine (klDiv_bernoulliMeasure_integral_le _ _ hZ hZ01).trans (le_of_eq ?_)
  rw [h hK hN π T hν hν' hν₂ hν₂' hfin]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lintegral_sourceCount_gameMeasure hN.measurable ν' ν π T a]

omit [DecidableEq α] in
/-- **Implication** [INC-P003, Proposition `prop:drift` (d) and Proposition `prop:classes` (a) ⇒
Proposition `prop:classes` (b)]: from `𝒫_L = 𝒫^K × 𝒫^K` for `L ≥ 𝟏` (first claim of the frozen
statement `Incognita.Statements.P003.drift_all_pairs`, hypothesis `hall`), the class `𝒞_L`, which
depends on `L` only through `𝒫_L`, is `𝒞_𝟏` for `L ≥ 𝟏` and is the class over every pair; with
`𝒞_{L'} ⊂ 𝒞_L` for `L ≤ L'` (`Incognita.Statements.P003.isConsistent_anti`, hypothesis `hanti`)
at `L' = max L 𝟏`, `⋂_L 𝒞_L = 𝒞_𝟏` (`Incognita.Statements.P003.isConsistent_one`). -/
lemma isConsistent_one_of_isConsistent_anti_of_drift_all_pairs [Fintype α]
    (hK : 2 ≤ Fintype.card α)
    (hanti : 2 ≤ Fintype.card α → ∀ {L L' : α → ℝ}, (∀ a, 0 < L a) → (∀ a, 0 < L' a) →
      (∀ a, L a ≤ L' a) → {π : TransferAlgorithm α | IsConsistent L' π} ⊆ {π | IsConsistent L π})
    (hall : 2 ≤ Fintype.card α → ∀ {L : α → ℝ}, (∀ a, 0 < L a) →
      (meanBand L = unitBandits α ×ˢ unitBandits α ↔ ∀ a, 1 ≤ L a) ∧
        ((∀ ν ν' : Kernel α ℝ, ν ∈ unitBandits α → ν' ∈ unitBandits α → DriftBound L ν ν') ↔
          ∀ a, 1 < L a))
    (π : TransferAlgorithm α) :
    (∀ L : α → ℝ, (∀ a, 1 ≤ L a) → (IsConsistent L π ↔ IsConsistent (fun _ ↦ 1) π)) ∧
      ((∀ L : α → ℝ, (∀ a, 0 < L a) → IsConsistent L π) ↔ IsConsistent (fun _ ↦ 1) π) ∧
      (IsConsistent (fun _ ↦ 1) π ↔
        ∀ ν ν' : Kernel α ℝ, ν ∈ unitBandits α → ν' ∈ unitBandits α →
          ∀ ρ : ℕ → SourceSpace α → α → ℕ, IsSourceStrategy ρ →
            ∀ a, (∃ b, (ν a)[id] < (ν b)[id]) → ∀ c : ℝ, 0 < c →
              Tendsto (fun T : ℕ ↦
                  (∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν' (ρ T) ν π T)) / (T : ℝ) ^ c)
                atTop (𝓝 0)) := by
  have hband : ∀ L : α → ℝ, (∀ a, 1 ≤ L a) → meanBand L = unitBandits α ×ˢ unitBandits α :=
    fun L hL ↦ ((hall hK fun a ↦ one_pos.trans_le (hL a)).1).mpr hL
  have h1 : ∀ L : α → ℝ, (∀ a, 1 ≤ L a) → (IsConsistent L π ↔ IsConsistent (fun _ ↦ 1) π) :=
    fun L hL ↦ by simp only [IsConsistent, hband L hL, hband (fun _ ↦ 1) fun _ ↦ le_rfl]
  refine ⟨h1, ⟨fun h ↦ h _ fun _ ↦ one_pos, fun h L hL ↦ ?_⟩, ?_⟩
  · exact hanti hK hL (fun a ↦ one_pos.trans_le (le_max_right (L a) 1))
      (fun a ↦ le_max_left (L a) 1) ((h1 (fun a ↦ max (L a) 1) fun a ↦ le_max_right _ _).mpr h)
  · simp only [IsConsistent, hband (fun _ ↦ 1) fun _ ↦ le_rfl, Set.mem_prod, and_imp]

omit [DecidableEq α] in
/-- **Implication** [INC-P003, Proposition `prop:drift` (c) ⇒ Proposition `prop:drift` (d)]: the
inclusions between `{Drift_L}` and `𝒫_L` (the frozen statement
`Incognita.Statements.P003.drift_meanBand_inclusions`, hypothesis `h`) give when each condition
holds for every pair (`Incognita.Statements.P003.drift_all_pairs`), with the same hypotheses and
without constructing counterexample instances. -/
lemma drift_all_pairs_of_drift_meanBand_inclusions [Fintype α] (hK : 2 ≤ Fintype.card α)
    {L : α → ℝ} (hL : ∀ a, 0 < L a)
    (h : 2 ≤ Fintype.card α → ∀ {L : α → ℝ}, (∀ a, 0 < L a) →
      ((∀ ν ν' : Kernel α ℝ, ν ∈ unitBandits α → ν' ∈ unitBandits α →
          DriftBound L ν ν' → (ν, ν') ∈ meanBand L) ↔ ∀ a, 1 ≤ L a) ∧
        ((∀ ν ν' : Kernel α ℝ, (ν, ν') ∈ meanBand L → DriftBound L ν ν') ↔ ∀ a, 1 < L a) ∧
        ((∀ a, L a < 1) →
          (¬ ∀ ν ν' : Kernel α ℝ, ν ∈ unitBandits α → ν' ∈ unitBandits α →
              DriftBound L ν ν' → (ν, ν') ∈ meanBand L) ∧
            ¬ ∀ ν ν' : Kernel α ℝ, (ν, ν') ∈ meanBand L → DriftBound L ν ν')) :
    (meanBand L = unitBandits α ×ˢ unitBandits α ↔ ∀ a, 1 ≤ L a) ∧
      ((∀ ν ν' : Kernel α ℝ, ν ∈ unitBandits α → ν' ∈ unitBandits α → DriftBound L ν ν') ↔
        ∀ a, 1 < L a) := by
  obtain ⟨h1, h2, -⟩ := h hK hL
  refine ⟨⟨fun hEq ↦ h1.mp fun ν ν' hν hν' _ ↦ hEq ▸ ⟨hν, hν'⟩, meanBand_eq_of_one_le⟩,
    ⟨fun hd ↦ h2.mp fun ν ν' hp ↦ hd ν ν' hp.1 hp.2.1, fun h1L ν ν' hν hν' ↦
      h2.mpr h1L ν ν' (meanBand_eq_of_one_le (fun a ↦ (h1L a).le) ▸ ⟨hν, hν'⟩)⟩⟩

omit [DecidableEq α] in
/-- **Implication** [INC-P003, Proposition `prop:witness`, first claim ⇒ last claim]: if every
consistent bandit algorithm gives a source-ignoring learner in every `𝒞_L` (the frozen statement
`Incognita.Statements.P003.ofAlgorithm_isConsistent`, hypothesis `h`), then `𝒞_L` is nonempty for
every `L > 0` (`Incognita.Statements.P003.exists_isConsistent`), witnessed by LMLExplore's KL-UCB.
Same hypotheses, no constants. -/
lemma exists_isConsistent_of_ofAlgorithm_isConsistent [Fintype α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α)
    (h : ∀ [DecidableEq α], 2 ≤ Fintype.card α → ∀ {alg : Algorithm Unit α ℝ},
      IsConsistentOnUnit alg →
        IsConsistent (fun _ ↦ 1) (TransferAlgorithm.ofAlgorithm alg) ∧
          ∀ L : α → ℝ, (∀ a, 0 < L a) → IsConsistent L (TransferAlgorithm.ofAlgorithm alg))
    {L : α → ℝ} (hL : ∀ a, 0 < L a) :
    ∃ π : TransferAlgorithm α, IsConsistent L π := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  exact ⟨TransferAlgorithm.ofAlgorithm LMLExplore.Bandits.klucb,
    (h hK isConsistentOnUnit_klucb).2 L hL⟩

omit [DecidableEq α] in
/-- Failure of a transfer learner `π` on a pair `(ν, ν)` with deterministic source sizes puts `π`
outside `𝒞_L` for every `L ≥ 0` (links the second conjunct of [INC-P003, Proposition
`prop:exclusion`], `followSource_not_isConsistent_v2`, to the first). -/
lemma not_isConsistent_of_fail_constSize {π : TransferAlgorithm α}
    (h : ∃ ν ∈ unitBandits α, ∃ n : α → ℕ, ∃ a, (∃ b, (ν a)[id] < (ν b)[id]) ∧ ∃ c : ℝ, 0 < c ∧
      ¬ Tendsto (fun T : ℕ ↦ (∫ p, (onlineCount a p.2 : ℝ) ∂(gameMeasure ν (constSize n) ν π T)) /
          (T : ℝ) ^ c) atTop (𝓝 0))
    {L : α → ℝ} (hL : ∀ a, 0 ≤ L a) : ¬ IsConsistent L π := by
  obtain ⟨ν, hν, n, a, ha, c, hc, hfail⟩ := h
  intro hcons
  exact hfail (hcons ν ν (mem_meanBand_self hL hν) (fun _ ↦ constSize n)
    (fun _ ↦ isSizeRule_constSize n) a ha c hc)

omit [DecidableEq α] in
/-- **Implication** [INC-P003, Proposition `prop:drift` (b) ⇒ Proposition `prop:drift` (a)]: if
every pair of `𝒫_L` satisfies `Drift_{L'}` for `L' > L` (the frozen statement
`Incognita.Statements.P003.drift_of_mem_meanBand`, hypothesis `h`), then the two-sided strict
condition `|μ_k - μ'_k| < L_k` implies `Drift_L` and `(ν, ν') ∈ 𝒫_L`
(`Incognita.Statements.P003.drift_of_twoSided`), same hypotheses: apply `h` to the intermediate
vector `L⁰_k = (|μ_k - μ'_k| + L_k) / 2`, which is positive, below `L` and above `|μ - μ'|`. -/
lemma drift_of_twoSided_of_drift_of_mem_meanBand [Fintype α] (hK : 2 ≤ Fintype.card α)
    (h : 2 ≤ Fintype.card α → ∀ {L L' : α → ℝ}, (∀ a, 0 < L a) → (∀ a, L a < L' a) →
      ∀ {ν ν' : Kernel α ℝ}, (ν, ν') ∈ meanBand L → DriftBound L' ν ν')
    {L : α → ℝ} (hL : ∀ a, 0 < L a) {ν ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α)
    (hν' : ν' ∈ unitBandits α) (htwo : TwoSidedDriftBound L ν ν') :
    DriftBound L ν ν' ∧ (ν, ν') ∈ meanBand L := by
  refine ⟨h hK (L := fun a ↦ (|(ν a)[id] - (ν' a)[id]| + L a) / 2) (fun a ↦ ?_) (fun a ↦ ?_)
    ⟨hν, hν', fun a ↦ ?_⟩, ⟨hν, hν', fun a ↦ (htwo a).le⟩⟩
  · have := hL a
    have := abs_nonneg ((ν a)[id] - (ν' a)[id])
    linarith
  · have := htwo a
    linarith
  · have := htwo a
    dsimp only
    linarith

omit [DecidableEq α] in
/-- **Implication** [INC-P003, Proposition `prop:drift` (a) ⇒ Proposition `prop:drift` (e), first
claim]: the two-sided strict condition implies `Drift_L` and `𝒫_L` (the frozen statement
`Incognita.Statements.P003.drift_of_twoSided`, hypothesis `h`), and it holds for every pair
`(ν, ν)` since `|μ_k - μ_k| = 0 < L_k`; so every pair `(ν, ν)` of `𝒫^K` satisfies the three
conditions (first conjunct of `Incognita.Statements.P003.drift_witness_exclusion`), same
hypotheses. -/
lemma drift_witness_exclusion_self_of_drift_of_twoSided [Fintype α] (hK : 2 ≤ Fintype.card α)
    (h : 2 ≤ Fintype.card α → ∀ {L : α → ℝ}, (∀ a, 0 < L a) → ∀ {ν ν' : Kernel α ℝ},
      ν ∈ unitBandits α → ν' ∈ unitBandits α → TwoSidedDriftBound L ν ν' →
        DriftBound L ν ν' ∧ (ν, ν') ∈ meanBand L)
    {L : α → ℝ} (hL : ∀ a, 0 < L a) :
    ∀ ν ∈ unitBandits α, DriftBound L ν ν ∧ TwoSidedDriftBound L ν ν ∧ (ν, ν) ∈ meanBand L := by
  intro ν hν
  have htwo : TwoSidedDriftBound L ν ν := fun a ↦ by simpa using hL a
  obtain ⟨h1, h2⟩ := h hK hL hν hν htwo
  exact ⟨h1, htwo, h2⟩

omit [DecidableEq α] in
/-- **No contradiction** [INC-P003, Proposition `prop:drift` (e) and (c)]: the exclusion of (e)
(the frozen statement `Incognita.Statements.P003.drift_witness_exclusion`, hypothesis `h`, at
`L = 𝟏`: the pair `(δ_1, δ_0)` is in `𝒫_𝟏` and not in `{Drift_𝟏}`) shows `𝒫_𝟏 ⊄ {Drift_𝟏}`, which is
what the second claim of (c) (`Incognita.Statements.P003.drift_meanBand_inclusions`: `𝒫_L ⊂
{Drift_L}` iff `L_k > 1` for every `k`) predicts at `L = 𝟏`; the boundary case `L = 𝟏` of (c) is
attained by this pair. -/
lemma not_meanBand_one_subset_driftBound_of_drift_witness_exclusion [Fintype α]
    (hK : 2 ≤ Fintype.card α)
    (h : 2 ≤ Fintype.card α → ∀ {L : α → ℝ}, (∀ a, 0 < L a) →
      (∀ ν ∈ unitBandits α, DriftBound L ν ν ∧ TwoSidedDriftBound L ν ν ∧ (ν, ν) ∈ meanBand L) ∧
        (Kernel.const α (Measure.dirac (1 : ℝ)), Kernel.const α (Measure.dirac (0 : ℝ))) ∈
            meanBand (fun _ ↦ 1) ∧
          ¬ DriftBound (fun _ ↦ 1) (Kernel.const α (Measure.dirac (1 : ℝ)))
            (Kernel.const α (Measure.dirac (0 : ℝ)))) :
    ¬ ∀ ν ν' : Kernel α ℝ, (ν, ν') ∈ meanBand (fun _ ↦ (1 : ℝ)) →
      DriftBound (fun _ ↦ 1) ν ν' := by
  obtain ⟨-, hmem, hnot⟩ := h hK (L := fun _ ↦ (1 : ℝ)) fun _ ↦ one_pos
  exact fun hsub ↦ hnot (hsub _ _ hmem)

omit [DecidableEq α] in
/-- **Implication** [INC-P003, Lemma `lem:wald`, nonnegative part ⇒ integrable real part]: Wald's
identity in `[0, ∞]` for measurable `φ ≥ 0` (the frozen statement
`Incognita.Statements.P003.wald_lintegral`, hypothesis `h`) gives the real identity with finite
terms for `E_{ν'}[N'_k] < ∞` and `φ` integrable (`Incognita.Statements.P003.wald_integral`), same
hypotheses and same terms: replace `φ` by a measurable modification (the random sums agree a.s.,
`Incognita.P003.sum_range_ae_eq_of_ae_eq`), bound `|∑ φ| ≤ ∑ |φ|` with `h` at `|φ|` for the
integrability, and apply `h` to the positive and negative parts of `φ` for the value. The proof
does not use the library's `lintegral_sum_range_sizeRule`. -/
lemma wald_integral_of_wald_lintegral [Fintype α] (hK : 2 ≤ Fintype.card α)
    (h : 2 ≤ Fintype.card α → ∀ {N : SourceSpace α → α → ℕ}, IsSizeRule N →
      ∀ {ν' : Kernel α ℝ}, ν' ∈ unitBandits α → ∀ (k : α) {φ : ℝ → ℝ≥0∞}, Measurable φ →
        ∫⁻ ω, ∑ j ∈ Finset.range (N ω k), φ (ω.2 k j) ∂(sourceMeasure ν') =
          (∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν')) * ∫⁻ x, φ x ∂(ν' k))
    {N : SourceSpace α → α → ℕ} (hN : IsSizeRule N)
    {ν' : Kernel α ℝ} (hν' : ν' ∈ unitBandits α) (k : α)
    (hfin : ∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞)
    {φ : ℝ → ℝ} (hφ : Integrable φ (ν' k)) :
    Integrable (fun ω ↦ ∑ j ∈ Finset.range (N ω k), φ (ω.2 k j)) (sourceMeasure ν') ∧
      ∫ ω, ∑ j ∈ Finset.range (N ω k), φ (ω.2 k j) ∂(sourceMeasure ν') =
        (∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν')).toReal * ∫ x, φ x ∂(ν' k) := by
  have : IsMarkovKernel ν' := hν'.1
  have hW : ∀ {φ : ℝ → ℝ≥0∞}, Measurable φ →
      ∫⁻ ω, ∑ j ∈ Finset.range (N ω k), φ (ω.2 k j) ∂(sourceMeasure ν') =
        (∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν')) * ∫⁻ x, φ x ∂(ν' k) :=
    fun hφ ↦ h hK hN hν' k hφ
  -- Integrability of the random sum for a measurable integrable function.
  have hint : ∀ χ : ℝ → ℝ, Measurable χ → Integrable χ (ν' k) →
      Integrable (fun ω ↦ ∑ j ∈ Finset.range (N ω k), χ (ω.2 k j)) (sourceMeasure ν') :=
    fun χ hχm hχ ↦ ⟨(measurable_sum_range_sizeRule hN.measurable k hχm).aestronglyMeasurable,
      (lintegral_mono fun ω ↦ eNorm_sum_le _ _).trans_lt
        (by rw [hW hχm.eNorm]; exact ENNReal.mul_lt_top hfin hχ.2)⟩
  -- The identity for a measurable, nonnegative, integrable function.
  have hpart : ∀ χ : ℝ → ℝ, Measurable χ → (∀ x, 0 ≤ χ x) →
      ∫ ω, ∑ j ∈ Finset.range (N ω k), χ (ω.2 k j) ∂(sourceMeasure ν') =
        (∫⁻ ω, (N ω k : ℝ≥0∞) ∂(sourceMeasure ν')).toReal * ∫ x, χ x ∂(ν' k) :=
    fun χ hχm hχ0 ↦ by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦
          Finset.sum_nonneg fun j _ ↦ hχ0 _)
          (measurable_sum_range_sizeRule hN.measurable k hχm).aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hχ0) hχm.aestronglyMeasurable,
        ← ENNReal.toReal_mul]
      congr 1
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hχ0 _)]
      exact hW hχm.ennreal_ofReal
  -- A measurable modification `ψ` of `φ`, and its positive and negative parts.
  set ψ := hφ.1.mk φ
  have hψm : Measurable ψ := hφ.1.stronglyMeasurable_mk.measurable
  have hφψ : φ =ᵐ[ν' k] ψ := hφ.1.ae_eq_mk
  have hψ : Integrable ψ (ν' k) := hφ.congr hφψ
  have hsum := Incognita.P003.sum_range_ae_eq_of_ae_eq (N := N) ν' k hφψ
  refine ⟨(hint ψ hψm hψ).congr hsum.symm, ?_⟩
  rw [integral_congr_ae hsum, integral_congr_ae hφψ]
  have hp : Measurable fun x ↦ max (ψ x) 0 := hψm.max measurable_const
  have hn : Measurable fun x ↦ max (-ψ x) 0 := hψm.neg.max measurable_const
  have hsplit : ∀ x, ψ x = max (ψ x) 0 - max (-ψ x) 0 := fun x ↦ by
    rcases le_total (ψ x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  have hsum' : ∀ ω : SourceSpace α, ∑ j ∈ Finset.range (N ω k), ψ (ω.2 k j) =
      ∑ j ∈ Finset.range (N ω k), max (ψ (ω.2 k j)) 0 -
        ∑ j ∈ Finset.range (N ω k), max (-ψ (ω.2 k j)) 0 :=
    fun ω ↦ by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hsplit _
  have hip : Integrable (fun x ↦ max (ψ x) 0) (ν' k) := hψ.pos_part
  have hin : Integrable (fun x ↦ max (-ψ x) 0) (ν' k) := hψ.neg.pos_part
  simp_rw [hsum']
  rw [integral_sub (hint _ hp hip) (hint _ hn hin),
    hpart _ hp (fun x ↦ le_max_right _ _), hpart _ hn (fun x ↦ le_max_right _ _), ← mul_sub,
    ← integral_sub hip hin]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x ↦ (hsplit x).symm)

omit [DecidableEq α] in
/-- **Law of the history** [INC-P003, Lemma `lem:lml-history`, first paragraph and the conditional
laws of the second paragraph]: for an algorithm-environment sequence of LML for `σ = alg` on the
bandit `ν ∈ 𝒫^K`, the conditional laws of the first two claims of
`Incognita.Statements.P003.lml_history_isAlgEnvSeq` (hypotheses `hA`, `hY`) and the first
paragraph of the lemma (the frozen statement `Incognita.Statements.P003.lml_history_condDistrib`
at this sequence, hypothesis `h`) give the third claim of `lml_history_isAlgEnvSeq`: the law of
LML's history is the online law of the source-ignoring learner `π^σ` seen as LML histories.
LML's history with trivial observations is `pairsHist` of the pairs (action, reward).
The hypotheses are stronger than those of `lml_history_isAlgEnvSeq`: `hA` and `hY` are its own
first two claims, not hypotheses of it (it assumes only `IsAlgEnvSeq`), so this is not an
implication between the two nodes and no relation is recorded. -/
lemma lml_history_map_of_lml_history_condDistrib [Fintype α] (hK : 2 ≤ Fintype.card α)
    (alg : Algorithm Unit α ℝ) {ν : Kernel α ℝ} [IsMarkovKernel ν]
    (hν : ∀ a, ∀ᵐ x ∂(ν a), x ∈ Set.Icc 0 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}
    (hseq : IsAlgEnvSeq O A Y alg (Environment.bandit ν) P)
    (hA : ∀ t, HasCondDistrib (A t) (fun ω (i : Fin t) ↦ (A i ω, Y i ω))
      ((alg.policy t).comap (fun h ↦ (pairsHist h, ()))
        ((measurable_pairsHist t).prodMk measurable_const)) P)
    (hY : ∀ t, HasCondDistrib (Y t) (fun ω ↦ (fun (i : Fin t) ↦ (A i ω, Y i ω), A t ω))
      (ν.prodMkLeft (Fin t → α × ℝ)) P)
    (h : 2 ≤ Fintype.card α → ν ∈ unitBandits α →
      (∀ t, HasCondDistrib (A t) (fun ω (i : Fin t) ↦ (A i ω, Y i ω))
        ((alg.policy t).comap (fun h ↦ (pairsHist h, ()))
          ((measurable_pairsHist t).prodMk measurable_const)) P) →
      (∀ t, HasCondDistrib (Y t) (fun ω ↦ (fun (i : Fin t) ↦ (A i ω, Y i ω), A t ω))
        (ν.prodMkLeft (Fin t → α × ℝ)) P) →
      ∀ (T : ℕ) (s : Source α),
        P.map (fun ω (i : Fin T) ↦ (A i ω, Y i ω)) =
          onlineKernel (TransferAlgorithm.ofAlgorithm alg) ν T s)
    (T : ℕ) (s : Source α) :
    P.map (history O A Y T) =
      (onlineKernel (TransferAlgorithm.ofAlgorithm alg) ν T s).map pairsHist := by
  have hhist : history O A Y T = pairsHist ∘ fun ω (i : Fin T) ↦ (A i ω, Y i ω) := rfl
  have := hseq.measurable_action
  have := hseq.measurable_feedback
  rw [hhist, ← Measure.map_map (measurable_pairsHist T) (by fun_prop),
    h hK ⟨inferInstance, hν⟩ hA hY T s]

omit [MeasurableSpace α] in
/-- **Same object**: the number `N_a(T)` of pulls of `a` in an online history
[INC-P003, Definition `def:game`] (`onlineCount`) is LML's `pullCount'` of the history seen as an
LML history with trivial observations. -/
lemma onlineCount_eq_pullCount' {T : ℕ} (a : α) (h : Fin T → α × ℝ) :
    onlineCount a h = pullCount' T (pairsHist h) a := by
  rw [onlineCount_eq_sum, pullCount'_eq_sum]
  rfl

omit [DecidableEq α] in
/-- **Same object**: for fixed source data `s`, `Incognita.TransferBandits.stepKernel`
[INC-P003, Definition `def:game`] is the `(action, reward)` marginal of LML's `Learning.stepKernel`
for any bandit algorithm whose policy at round `n` and history `h` agrees with `π.policy n (s, ·)`
(in particular the section algorithm of `exists_algorithm_section`). -/
lemma map_snd_stepKernel_bandit_eq_stepKernel {π : TransferAlgorithm α} {ν : Kernel α ℝ}
    [IsMarkovKernel ν] {n : ℕ} {s : Source α} {alg : Algorithm Unit α ℝ} {h : Hist Unit α ℝ n}
    (halg : alg.policy n (h, ()) = π.policy n (s, histPairs h)) :
    (Learning.stepKernel alg (Environment.bandit ν) n h).map Prod.snd =
      stepKernel π ν n (s, histPairs h) := by
  rw [map_snd_stepKernel_bandit alg ν n s h, stepKernel, stepKernel,
    Kernel.compProd_apply_eq_compProd_sectR, Kernel.compProd_apply_eq_compProd_sectR,
    TransferAlgorithm.ofAlgorithm_policy, pairsHist_histPairs, halg]

/-! ### Prior games and LML's array model

LML's array model `Bandits.ArrayModel` [LS, Section 4.6] plays a bandit algorithm on stacks of
rewards: at round `n` the action is `algFunction alg n (history) (ω.1 n)`, the image of the
history and of the `n`-th uniform variable, and its reward is the next unread value of the stack
of the action. On the source space of [INC-P003, Definition `def:source-space`], with the indices
of the stacks exchanged (the map of `sourceMeasure_eq_map_arrayMeasure`), this is a prior bandit
game [INC-P003, Definition `def:prior-game`]. The converse fails pointwise: the strategy of a prior
game may read the whole randomisation at every round, LML's array model reads `ω.1 n` at round
`n` only. -/

/-- LML's array model of a bandit algorithm `alg` is a prior bandit game
[INC-P003, Definition `def:prior-game`]: some strategy `g` has, at every point `ω` of the source
space and after every number `r` of rounds, the history of `alg` in the array model at the point
`(ω.1, (j, b) ↦ ω.2 b j)`. -/
lemma exists_priorStrategy_state_eq_hist [Nonempty α] [StandardBorelSpace α]
    (alg : Algorithm Unit α ℝ) :
    ∃ g : PriorStrategy α, ∀ (ω : SourceSpace α) (r : ℕ),
      (g.state ω r).2 = histPairs (Bandits.ArrayModel.hist alg (ω.1, fun j b ↦ ω.2 b j) r) := by
  let g : PriorStrategy α :=
    ⟨fun r p ↦ Bandits.ArrayModel.algFunction alg r (pairsHist p.2) (p.1 r),
      fun r ↦ (Bandits.ArrayModel.measurable_algFunction alg r).comp
        (((measurable_pairsHist r).comp measurable_snd).prodMk
          ((measurable_pi_apply r).comp measurable_fst))⟩
  refine ⟨g, fun ω r ↦ ?_⟩
  induction r with
  | zero => funext i; exact i.elim0
  | succ r ih =>
    have hcount : ∀ a, (g.state ω r).1 a =
        pullCount' r (Bandits.ArrayModel.hist alg (ω.1, fun j b ↦ ω.2 b j) r) a := fun a ↦ by
      rw [PriorStrategy.state_fst_eq_card, ih]
      rfl
    have hact : g.act r (ω.1, (g.state ω r).2) = Bandits.ArrayModel.algFunction alg r
        (Bandits.ArrayModel.hist alg (ω.1, fun j b ↦ ω.2 b j) r) (ω.1 r) := by
      rw [ih]
      rfl
    rw [PriorStrategy.state_succ, Bandits.ArrayModel.hist_add_one]
    simp only [MeasurableEquiv.finSuccProd_symm_apply]
    rw [hact, hcount, ih]
    funext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp [histPairs]

/-- The pull counts of a bandit algorithm in LML's array model are the counts of a prior bandit
game [INC-P003, Definition `def:prior-game`], at every point of the source space (with the indices
of the stacks exchanged) and every horizon `T'`. -/
lemma exists_priorStrategy_counts_eq_pullCount [Nonempty α]
    [StandardBorelSpace α] (alg : Algorithm Unit α ℝ) :
    ∃ g : PriorStrategy α, ∀ (T' : ℕ) (ω : SourceSpace α) (a : α),
      g.counts T' ω a =
        pullCount (Bandits.ArrayModel.action alg) a T' (ω.1, fun j b ↦ ω.2 b j) := by
  obtain ⟨g, hg⟩ := exists_priorStrategy_state_eq_hist alg
  refine ⟨g, fun T' ω a ↦ ?_⟩
  rw [PriorStrategy.counts, PriorStrategy.state_fst_eq_card, hg,
    Bandits.ArrayModel.pullCount_action_eq]
  rfl

/-- The pull counts after `T'` rounds of a bandit algorithm in LML's array model, read on the
source space with the indices of the stacks exchanged, form a size rule
[INC-P003, Definition `def:size-rule`]: by `exists_priorStrategy_counts_eq_pullCount`, they are
the counts of a prior game, which are its stopped counts at `τ ≡ T'` and read only the values of
the box of the counts (the argument of [INC-P003, Lemma `lem:prior-game` (b)]). -/
lemma isSizeRule_pullCount_arrayModel [Finite α] [MeasurableSingletonClass α]
    [Nonempty α] [StandardBorelSpace α] (alg : Algorithm Unit α ℝ) (T' : ℕ) :
    IsSizeRule fun (ω : SourceSpace α) (a : α) ↦
      pullCount (Bandits.ArrayModel.action alg) a T' (ω.1, fun j b ↦ ω.2 b j) := by
  obtain ⟨g, hg⟩ := exists_priorStrategy_counts_eq_pullCount alg
  have heq : (fun (ω : SourceSpace α) (a : α) ↦
      pullCount (Bandits.ArrayModel.action alg) a T' (ω.1, fun j b ↦ ω.2 b j)) =
        g.stoppedCounts fun _ ↦ T' := funext fun ω ↦ funext fun a ↦ (hg T' ω a).symm
  rw [heq]
  exact isSizeRule_of_eqOn_box (g.measurable_stoppedCounts (g.isStoppingTime_const T'))
    fun _ _ _ h1 h2 h ↦ g.stoppedCounts_eq_of_eqOn_box (g.isStoppingTime_const T') h1 h2 h

/-! ### The source theorem of P008 from its main theorem -/

/-- The counts of prior bandit games over `f(T)` rounds form a source strategy with finite
expected sizes, from [INC-P003, Lemma `lem:prior-game`(b)] (its frozen statement
`Incognita.Statements.P003.priorCounts_isSizeRule`, hypothesis `hprior`). -/
private lemma priorCounts_isSourceStrategy_of [Fintype α]
    (hK : 2 ≤ Fintype.card α)
    (hprior : 2 ≤ Fintype.card α → ∀ (g : PriorStrategy α) (T' : ℕ),
      IsSizeRule (g.counts T') ∧ ∀ ω a, g.counts T' ω a ≤ T')
    (ν' : Kernel α ℝ) [IsMarkovKernel ν'] (f : ℕ → ℕ) (g : ℕ → PriorStrategy α) :
    IsSourceStrategy (fun T ↦ (g T).counts (f T)) ∧
      ∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, ((g T).counts (f T) ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞ := by
  refine ⟨fun T ↦ (hprior hK (g T) (f T)).1, fun T _ k ↦ ?_⟩
  refine (lintegral_mono fun ω ↦ Nat.cast_le.2 ((hprior hK (g T) (f T)).2 ω k)).trans_lt ?_
  rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.natCast_lt_top _

/-- **Implication** [INC-P008, Theorem `thm:main`(ii) ⇒ Corollary `cor:source`(ii)]: the lower
bound `liminf_T E[N_a(T)] / ln T ≥ 1 / 𝒦_a` when `μ'_a > μ⋆ - L_a` (the frozen statement
`Incognita.Statements.P008.lower_bound_gt`, hypothesis `hmain`), with
[INC-P003, Lemma `lem:prior-game`(b)] (`Incognita.Statements.P003.priorCounts_isSizeRule`,
hypothesis `hprior`), gives Theorem 2(ii) of [PMRM26]
(`Incognita.Statements.P008.source_lower_bound_gt`): take `ℐ = 𝒫_L` and the counts of the prior
games over `f(T)` rounds, a source strategy with sizes at most `f(T)`; a unique optimal arm
`aStar` gives `μ⋆ = μ_{aStar}`. Same constant `1 / 𝒦_a`; `thm:main`(ii) assumes less (any source
strategy with finite expected sizes, any of the four drift sets, no unique optimal arm). -/
lemma source_lower_bound_gt_of_lower_bound_gt [Fintype α]
    (hK : 2 ≤ Fintype.card α)
    (hprior : 2 ≤ Fintype.card α → ∀ (g : PriorStrategy α) (T' : ℕ),
      IsSizeRule (g.counts T') ∧ ∀ ω a, g.counts T' ω a ≤ T')
    (hmain : 2 ≤ Fintype.card α → ∀ {L : α → ℝ}, (∀ k, 0 < L k) →
      ∀ {J : Set (Kernel α ℝ × Kernel α ℝ)}, (J = meanBand L ∨ J = strictMeanBand L ∨
        J = oneSidedMeanBand L ∨ J = strictOneSidedMeanBand L) →
      ∀ {π : TransferAlgorithm α}, IsConsistentOn J π → ∀ {ν ν' : Kernel α ℝ}, (ν, ν') ∈ J →
      ∀ {ρ : ℕ → SourceSpace α → α → ℕ}, IsSourceStrategy ρ →
      (∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞) →
      ∀ {a : α}, (ν a)[id] < bestMean ν → bestMean ν - L a < (ν' a)[id] →
        0 < LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ∧
        LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) = 0 ∧
        1 / LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ≤
          liminf (fun T : ℕ ↦
            (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (ρ T) ν π T)) /
              ENNReal.ofReal (Real.log T)) atTop)
    {L : α → ℝ} (hL : ∀ k, 0 < L k) {π : TransferAlgorithm α} (hπ : IsConsistent L π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L)
    {aStar : α} (haStar : ∀ k, k ≠ aStar → (ν k)[id] < (ν aStar)[id])
    (f : ℕ → ℕ) (g : ℕ → PriorStrategy α) {a : α} (ha : a ≠ aStar)
    (hμ' : (ν aStar)[id] - L a < (ν' a)[id]) :
    1 / LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ((ν aStar)[id]) ≤
      liminf (fun T : ℕ ↦
        (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' ((g T).counts (f T)) ν π T)) /
          ENNReal.ofReal (Real.log T)) atTop := by
  have : IsMarkovKernel ν' := hνν'.2.1.1
  obtain ⟨hρ, hfin⟩ := priorCounts_isSourceStrategy_of hK hprior ν' f g
  have : Nonempty α := ⟨aStar⟩
  have hbm : bestMean ν = (ν aStar)[id] := by
    rw [bestMean_eq_integral_bestArm, LMLExplore.Bandits.bestArm_eq_of_forall_lt haStar]
  simpa only [hbm] using (hmain hK hL (Or.inl rfl) hπ hνν' hρ hfin
    (by rw [hbm]; exact haStar a ha) (by rwa [hbm])).2.2

/-- **Implication** [INC-P008, Theorem `thm:main`(i) and (iii) ⇒ Corollary `cor:source`(i)]: the
lower bound `liminf_T E[N_a(T)] / ln T ≥ (1 / 𝒦_a) liminf_T (1 - 𝒦'_a x_a(T))_+` when
`μ'_a < μ⋆ - L_a` (the frozen statement `Incognita.Statements.P008.lower_bound_lt`, hypothesis
`hlt`) and the bound `1 / 𝒦_a` at `μ'_a = μ⋆ - L_a` under `limsup_T x_a(T) < ∞`
(`Incognita.Statements.P008.lower_bound_eq`, hypothesis `heq`, where `𝒦'_a = 0`), with
[INC-P003, Lemma `lem:prior-game`(b)] (hypothesis `hprior`), give Theorem 2(i) of [PMRM26]
(`Incognita.Statements.P008.source_lower_bound_le`), in the same way as
`source_lower_bound_gt_of_lower_bound_gt`. Same constants (`𝒦_a`, `𝒦'_a`, the same right-hand
side); `thm:main`(i) does not need the hypothesis `limsup_T x_a(T) < ∞` of [PMRM26] (only (iii)
does, at the boundary). -/
lemma source_lower_bound_le_of_lower_bound_lt_of_lower_bound_eq [Fintype α]
    (hK : 2 ≤ Fintype.card α)
    (hprior : 2 ≤ Fintype.card α → ∀ (g : PriorStrategy α) (T' : ℕ),
      IsSizeRule (g.counts T') ∧ ∀ ω a, g.counts T' ω a ≤ T')
    (hlt : 2 ≤ Fintype.card α → ∀ {L : α → ℝ}, (∀ k, 0 < L k) →
      ∀ {J : Set (Kernel α ℝ × Kernel α ℝ)}, (J = meanBand L ∨ J = strictMeanBand L ∨
        J = oneSidedMeanBand L ∨ J = strictOneSidedMeanBand L) →
      ∀ {π : TransferAlgorithm α}, IsConsistentOn J π → ∀ {ν ν' : Kernel α ℝ}, (ν, ν') ∈ J →
      ∀ {ρ : ℕ → SourceSpace α → α → ℕ}, IsSourceStrategy ρ →
      (∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞) →
      ∀ {a : α}, (ν a)[id] < bestMean ν → (ν' a)[id] < bestMean ν - L a →
        0 < LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ∧
        0 < LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) ∧
        LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) < ∞ ∧
        (liminf (fun T : ℕ ↦
            1 - LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν' a)
                (bestMean ν - L a) *
              ((∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')) /
                ENNReal.ofReal (Real.log T))) atTop) /
          LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ≤
        liminf (fun T : ℕ ↦
          (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (ρ T) ν π T)) /
            ENNReal.ofReal (Real.log T)) atTop)
    (heq : 2 ≤ Fintype.card α → ∀ {L : α → ℝ}, (∀ k, 0 < L k) →
      ∀ {J : Set (Kernel α ℝ × Kernel α ℝ)}, (J = meanBand L ∨ J = strictMeanBand L ∨
        J = oneSidedMeanBand L ∨ J = strictOneSidedMeanBand L) →
      ∀ {π : TransferAlgorithm α}, IsConsistentOn J π → ∀ {ν ν' : Kernel α ℝ}, (ν, ν') ∈ J →
      ∀ {ρ : ℕ → SourceSpace α → α → ℕ}, IsSourceStrategy ρ →
      (∀ T, 1 ≤ T → ∀ k, ∫⁻ ω, (ρ T ω k : ℝ≥0∞) ∂(sourceMeasure ν') < ∞) →
      ∀ {a : α}, (ν a)[id] < bestMean ν → (ν' a)[id] = bestMean ν - L a →
        0 < LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ∧
        LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν' a) (bestMean ν - L a) = 0 ∧
        (limsup (fun T : ℕ ↦
            (∫⁻ ω, (ρ T ω a : ℝ≥0∞) ∂(sourceMeasure ν')) / ENNReal.ofReal (Real.log T)) atTop <
            ∞ →
          1 / LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) (bestMean ν) ≤
            liminf (fun T : ℕ ↦
              (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (ρ T) ν π T)) /
                ENNReal.ofReal (Real.log T)) atTop))
    {L : α → ℝ} (hL : ∀ k, 0 < L k) {π : TransferAlgorithm α} (hπ : IsConsistent L π)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L)
    {aStar : α} (haStar : ∀ k, k ≠ aStar → (ν k)[id] < (ν aStar)[id])
    (f : ℕ → ℕ) (g : ℕ → PriorStrategy α) {a : α} (ha : a ≠ aStar)
    (hμ' : (ν' a)[id] ≤ (ν aStar)[id] - L a)
    (hbd : limsup (fun T : ℕ ↦
      (∫⁻ ω, ((g T).counts (f T) ω a : ℝ≥0∞) ∂(sourceMeasure ν')) /
        ENNReal.ofReal (Real.log T)) atTop < ∞) :
    (liminf (fun T : ℕ ↦
        1 - LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν' a)
            ((ν aStar)[id] - L a) *
          ((∫⁻ ω, ((g T).counts (f T) ω a : ℝ≥0∞) ∂(sourceMeasure ν')) /
            ENNReal.ofReal (Real.log T))) atTop) /
      LMLExplore.Bandits.dInf Incognita.BatchedBandits.unitLaws (ν a) ((ν aStar)[id]) ≤
    liminf (fun T : ℕ ↦
      (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' ((g T).counts (f T)) ν π T)) /
        ENNReal.ofReal (Real.log T)) atTop := by
  have : IsMarkovKernel ν' := hνν'.2.1.1
  obtain ⟨hρ, hfin⟩ := priorCounts_isSourceStrategy_of hK hprior ν' f g
  have : Nonempty α := ⟨aStar⟩
  have hbm : bestMean ν = (ν aStar)[id] := by
    rw [bestMean_eq_integral_bestArm, LMLExplore.Bandits.bestArm_eq_of_forall_lt haStar]
  rcases hμ'.lt_or_eq with hμlt | hμeq
  · simpa only [hbm] using (hlt hK hL (Or.inl rfl) hπ hνν' hρ hfin
      (by rw [hbm]; exact haStar a ha) (by rwa [hbm])).2.2.2
  · obtain ⟨-, hKp0, hmain⟩ := heq hK hL (Or.inl rfl) hπ hνν' hρ hfin
      (by rw [hbm]; exact haStar a ha) (by rwa [hbm])
    rw [hbm] at hKp0 hmain
    simpa only [hKp0, zero_mul, tsub_zero, liminf_const] using hmain hbd

/-! ### The lower bound on the Bernoulli divergence, in P002 and in P008 -/

/-- **Duplicate** [INC-P002, Lemma `lem:kl-lower`] ⇒ [INC-P008, Lemma `lem:kl`]: the folklore bound
`kl(p, p̃) ≥ p ln (1 / p̃) - ln 2` (the frozen statement `Incognita.Statements.P002.kl_lower`,
hypothesis `h`, with its right-hand side `∞` when `p̃ = 0 < p`) gives
`kl(p, q) ≥ (1 - p) ln (1 / (1 - q)) - ln 2` in `EReal`, with `ln (1 / 0) = ∞` and `0 · ∞ = 0`
(`Incognita.Statements.P008.kl_ber_lower_bound`): apply `h` at `(1 - p, 1 - q)` and use
`kl(1 - p, 1 - q) = kl(p, q)` (`LMLExplore.klBer_one_sub_one_sub`). Same hypotheses
(`p, q ∈ [0, 1]`), same constant `ln 2`. -/
lemma kl_ber_lower_bound_of_kl_lower
    (h : ∀ {p p' : ℝ}, p ∈ Set.Icc (0 : ℝ) 1 → p' ∈ Set.Icc (0 : ℝ) 1 →
      (if p' = 0 ∧ 0 < p then ∞ else ENNReal.ofReal (p * Real.log (1 / p') - Real.log 2)) ≤
        LMLExplore.klBer p p')
    {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    ((ENNReal.ofReal (1 - p) : ℝ≥0∞) : EReal) * ENNReal.log (ENNReal.ofReal (1 - q))⁻¹ -
      (Real.log 2 : EReal) ≤ (LMLExplore.klBer p q : EReal) := by
  have hk := h (p := 1 - p) (p' := 1 - q) ⟨by linarith [hp.2], by linarith [hp.1]⟩
    ⟨by linarith [hq.2], by linarith [hq.1]⟩
  rw [LMLExplore.klBer_one_sub_one_sub] at hk
  rcases eq_or_lt_of_le hq.2 with rfl | hq1
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · -- `p = q = 1`: the left-hand side is `0 · ∞ - ln 2 = -ln 2 ≤ 0`.
      simp only [sub_self, ENNReal.ofReal_zero, EReal.coe_ennreal_zero, zero_mul, zero_sub]
      rw [← EReal.coe_neg]
      exact (EReal.coe_nonpos.2 (by linarith [Real.log_nonneg one_le_two])).trans
        (EReal.coe_ennreal_nonneg _)
    · -- `q = 1 > p`: `kl(p, 1) = ∞` by `h`.
      rw [ite_eq_left ⟨sub_self 1, by linarith⟩, top_le_iff] at hk
      rw [hk, EReal.coe_ennreal_top]
      exact le_top
  -- `q < 1`: the left-hand side is the real number `(1 - p) ln (1 / (1 - q)) - ln 2`.
  rw [ite_eq_right fun h' ↦ by linarith [h'.1]] at hk
  rw [ENNReal.log_inv, ENNReal.log_ofReal_of_pos (by linarith), EReal.coe_ennreal_ofReal,
    max_eq_left (by linarith [hp.2]), ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_sub,
    ← Real.log_inv, ← one_div]
  refine (EReal.coe_le_coe_iff.2 (le_max_left _ 0)).trans ?_
  rw [← EReal.coe_ennreal_ofReal]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hk

/-- **Duplicate** [INC-P008, Lemma `lem:kl`] ⇒ [INC-P002, Lemma `lem:kl-lower`], the converse of
`kl_ber_lower_bound_of_kl_lower`: the frozen statement
`Incognita.Statements.P008.kl_ber_lower_bound` (hypothesis `h`) at `(1 - p, 1 - p̃)` gives
`Incognita.Statements.P002.kl_lower`, same hypotheses, same constant `ln 2`; at `p̃ = 0 < p` the
left-hand side of `h` is `p · ∞ - ln 2 = ∞`. -/
lemma kl_lower_of_kl_ber_lower_bound
    (h : ∀ {p q : ℝ}, p ∈ Set.Icc 0 1 → q ∈ Set.Icc 0 1 →
      ((ENNReal.ofReal (1 - p) : ℝ≥0∞) : EReal) * ENNReal.log (ENNReal.ofReal (1 - q))⁻¹ -
        (Real.log 2 : EReal) ≤ (LMLExplore.klBer p q : EReal))
    {p p' : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp' : p' ∈ Set.Icc (0 : ℝ) 1) :
    (if p' = 0 ∧ 0 < p then ∞ else ENNReal.ofReal (p * Real.log (1 / p') - Real.log 2)) ≤
      LMLExplore.klBer p p' := by
  have hk := h (p := 1 - p) (q := 1 - p') ⟨by linarith [hp.2], by linarith [hp.1]⟩
    ⟨by linarith [hp'.2], by linarith [hp'.1]⟩
  rw [LMLExplore.klBer_one_sub_one_sub, sub_sub_cancel, sub_sub_cancel] at hk
  split_ifs with hc
  · -- `p̃ = 0 < p`: the left-hand side of `h` is `p · ∞ - ln 2 = ∞`.
    obtain ⟨rfl, hp0⟩ := hc
    rw [ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.log_top,
      EReal.mul_top_of_pos (EReal.coe_ennreal_pos.2 (ENNReal.ofReal_pos.2 hp0)),
      EReal.top_sub_coe, top_le_iff, EReal.coe_ennreal_eq_top_iff] at hk
    rw [hk]
  rcases le_total (p * Real.log (1 / p') - Real.log 2) 0 with hx | hx
  · rw [ENNReal.ofReal_of_nonpos hx]
    exact zero_le
  -- Otherwise `p̃ > 0` (if `p̃ = 0` then `p = 0` and the bound is `-ln 2 < 0`).
  have hp'0 : 0 < p' := by
    rcases eq_or_lt_of_le hp'.1 with h0 | h0
    · have hp0 : p = 0 := le_antisymm (not_lt.1 fun hp0 ↦ hc ⟨h0.symm, hp0⟩) hp.1
      rw [hp0, zero_mul, zero_sub] at hx
      linarith [Real.log_pos one_lt_two]
    · exact h0
  rw [ENNReal.log_inv, ENNReal.log_ofReal_of_pos hp'0, EReal.coe_ennreal_ofReal,
    max_eq_left hp.1, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_sub, ← Real.log_inv,
    ← one_div] at hk
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hx]
  exact hk

/-! ### Implications between the nodes of P002 -/

/-- **Same object**: the probability vectors `𝒫_S` on a finite support `S` [INC-P002,
Definition `def:laws`] (`probVecs S`) are LMLExplore's simplex on the points of `S`
(`LMLExplore.simplex S`): the same defining formula. -/
lemma probVecs_eq_simplex (S : Finset ℝ) : probVecs S = LMLExplore.simplex S :=
  Set.ext fun _ ↦ LMLExplore.mem_simplex_iff.symm


omit [DecidableEq α] in
/-- **Implication** [INC-P002, Proposition `prop:lower` and Theorem `thm:main`(ii) ⇒ Corollary
`cor:optimal`, pull counts]: on `Θ`, with rates `N'_k(T) / log T → c_k` for the suboptimal arms,
the lower bound `D_a(c̄_a) ≤ liminf_T E[N_a(T)] / log T` of every learner of `Cons(N')` (the frozen
statement `Incognita.Statements.P002.lower_bound` at the given instance, hypothesis `hlower`), the
upper bound `limsup_T E[N_a(T)] / log T ≤ D_a(c)` of KL-UCB-`d`-Transfer when an optimal arm `i`
has `d(ν_i, ν'_i) < L_i` (`Incognita.Statements.P002.upper_bound_transfer`, hypothesis `hupper`)
and the consistency of KL-UCB-`d`-Transfer (`Incognita.Statements.P002.optimal_isLawConsistent`,
hypothesis `hcons`) give `E[N_a(T)] / log T → D_a(c_a)`
(`Incognita.Statements.P002.optimal_tendsto_pulls`): on `Θ` every arm satisfies the drift
condition and `c̄_a = c_a`. Same hypotheses and the same constant `D_a(c_a)` on both sides: the
lower and the upper bound of the same class meet, no contradiction. -/
lemma optimal_tendsto_pulls_of_lower_bound_of_upper_bound_transfer [Fintype α] [Nonempty α]
    [MeasurableSingletonClass α] {S : Finset ℝ} {𝓕 : Set (S → ℝ)} {L : α → ℝ} {ν ν' : Kernel α ℝ}
    {N' : ℕ → α → ℕ}
    (hcons : ∀ N'' : ℕ → α → ℕ, IsLawConsistent 𝓕 L N'' (klucbLawTransfer 𝓕 L))
    (hlower : ∀ {π : TransferAlgorithm α}, IsLawConsistent 𝓕 L N' π →
      ∀ {a : α}, (ν a)[id] < bestMean ν →
      limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop < ∞ →
      ENNReal.ofReal (armConstant 𝓕 L ν ν' a
          (limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop).toReal) ≤
        liminf (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
            ∂(gameMeasure ν' (constSize (N' T)) ν π T)) /
          ENNReal.ofReal (Real.log T)) atTop)
    (hupper : (∃ i, (ν i)[id] = bestMean ν ∧ ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i) →
      ∀ {a : α}, (ν a)[id] < bestMean ν → ∀ {c : ℝ},
      Tendsto (fun T : ℕ ↦ (N' T a : ℝ) / Real.log T) atTop (𝓝 c) →
      limsup (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (constSize (N' T)) ν
            (klucbLawTransfer 𝓕 L) T)) /
          ENNReal.ofReal (Real.log T)) atTop ≤
        ENNReal.ofReal (armConstant 𝓕 L ν ν' a c))
    (hνν' : (ν, ν') ∈ lawDriftClass 𝓕 L) {c : α → ℝ}
    (hc : ∀ k, (ν k)[id] < bestMean ν →
      Tendsto (fun T : ℕ ↦ (N' T k : ℝ) / Real.log T) atTop (𝓝 (c k)))
    {a : α} (ha : (ν a)[id] < bestMean ν) :
    Tendsto (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞) ∂(gameMeasure ν' (constSize (N' T)) ν
          (klucbLawTransfer 𝓕 L) T)) /
        ENNReal.ofReal (Real.log T)) atTop
      (𝓝 (ENNReal.ofReal (armConstant 𝓕 L ν ν' a (c a)))) := by
  -- the lower bound, with `c̄_a = c_a`
  have hlim := Incognita.P002.limsup_div_log_eq_ofReal (hc a ha)
  have hc0 : 0 ≤ c a := ge_of_tendsto' (hc a ha) fun T ↦
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg T)
  have hlow := hlower (hcons N') ha (by rw [hlim]; exact ENNReal.ofReal_lt_top)
  rw [hlim, ENNReal.toReal_ofReal hc0] at hlow
  -- the upper bound, with an optimal arm, which satisfies the drift condition on `Θ`
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ (ν k)[id])
  exact tendsto_of_le_liminf_of_limsup_le hlow (hupper ⟨i, hi, hνν'.2.2 i⟩ ha (hc a ha))

omit [DecidableEq α] in
/-- **Implication** [INC-P002, Proposition `prop:tv`(b) and Lemma `lem:projection` ⇒
Proposition `prop:tv`(c)]: without drift (`ν'_a = ν_a`), if `ν_a` charges two distinct points
inside `(x_min, x_max)` and `K'_0 > 0`, then `D^TV_a(c) < D^mean_a(c)` for `0 < c < 1 / K'_0`
(`Incognita.Statements.P002.tv_strict_gain_self`), from the frozen statements
`Incognita.Statements.P002.tv_strict_gain` at the given instance (hypothesis `htv`),
`Incognita.Statements.P002.projection` (hypothesis `hproj`) and
`Incognita.Statements.P002.projection_of_le` (hypothesis `hle`), without the library's tilt lemma
`exists_mul_eq_of_isKLProj`. `K'_0 > 0` gives `m(ν_a) < μ⋆ - L_a` (`hle`), so both projections
are given by `hproj`: `Q⋆(y) = ν_a(y) / (1 - λ (y - μ⋆))` and `Q'⋆(y) = ν_a(y) / (1 - λ' (y - μ⋆ +
L_a))` at the atoms, with positive denominators inside `(x_min, x_max)` (`λ ≤ 1 / (x_max - ℓ)`).
Equality at the two interior atoms `y ≠ z` would give `λ = λ'` and then `λ' L_a = 0`; so the
projections differ at an interior atom, and `htv` applies. Same hypotheses, same conclusion. -/
lemma tv_strict_gain_self_of_tv_strict_gain_of_projection
    {S : Finset ℝ} (hSne : S.Nonempty) {L : α → ℝ}
    (hL : ∀ k, 0 < L k) {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    {a : α} (ha : (ν a)[id] < bestMean ν) (hmax : bestMean ν < S.max' hSne)
    (hK'0 : 0 < vecKs S (lawVec S (ν' a)) (bestMean ν - L a))
    (hsame : ν' a = ν a)
    (htwo : ∃ y z : ℝ, y ≠ z ∧ S.min' hSne < y ∧ y < S.max' hSne ∧
      S.min' hSne < z ∧ z < S.max' hSne ∧ 0 < ν a {y} ∧ 0 < ν a {z})
    (htv : ∀ Q Q' : S → ℝ, IsKLProj (lawVec S (ν a)) (bestMean ν) Q →
      IsKLProj (lawVec S (ν' a)) (bestMean ν - L a) Q' →
      (S.max' hSne - S.min' hSne < 1 ∨
        ∃ y : S, S.min' hSne < y ∧ (y : ℝ) < S.max' hSne ∧ Q y ≠ Q' y) →
      ∀ c : ℝ, 0 < c → ENNReal.ofReal c * vecKs S (lawVec S (ν' a)) (bestMean ν - L a) < 1 →
        armConstant (tvClass S) L ν ν' a c < armConstant (meanClass S) L ν ν' a c)
    (hproj : ∀ {ρ : S → ℝ}, ρ ∈ probVecs S → ∀ {ℓ : ℝ}, vecMean ρ < ℓ → ℓ < S.max' hSne →
      ∃ (lam : ℝ) (Q : S → ℝ), 0 < lam ∧ lam ≤ 1 / (S.max' hSne - ℓ) ∧ Q ∈ probVecs S ∧
        (∀ y : S, 0 < ρ y → Q y = ρ y / (1 - lam * ((y : ℝ) - ℓ))) ∧
        (∀ y : S, ρ y = 0 → (y : ℝ) ≠ S.max' hSne → Q y = 0) ∧
        (∀ y : S, (y : ℝ) = S.max' hSne → 0 < Q y → ρ y = 0 → lam = 1 / (S.max' hSne - ℓ)) ∧
        vecMean Q = ℓ ∧
        IsKLProj ρ ℓ Q ∧ (∀ Q', IsKLProj ρ ℓ Q' → Q' = Q) ∧
        vecKs S ρ ℓ = vecKL ρ Q ∧ 0 < vecKL ρ Q ∧ vecKL ρ Q < ∞)
    (hle : ∀ {ρ : S → ℝ}, ρ ∈ probVecs S → ∀ {ℓ : ℝ}, ℓ ≤ vecMean ρ →
      IsKLProj ρ ℓ ρ ∧ (∀ Q, IsKLProj ρ ℓ Q → Q = ρ) ∧ vecKs S ρ ℓ = 0) :
    ∀ c : ℝ, 0 < c → ENNReal.ofReal c * vecKs S (lawVec S (ν' a)) (bestMean ν - L a) < 1 →
      armConstant (tvClass S) L ν ν' a c < armConstant (meanClass S) L ν ν' a c := by
  intro c hc hcK
  have := hν.1
  set μ := bestMean ν
  set r := lawVec S (ν a) with hr_def
  have hr : r ∈ probVecs S := lawVec_mem_probVecs (hν.2 a)
  have hr' : lawVec S (ν' a) = r := by rw [hr_def, hsame]
  have hmean : vecMean r < μ := by rwa [← integral_id_eq_vecMean (hν.2 a)]
  have hLa := hL a
  -- `K'_0 > 0` puts `m(ν_a)` below `μ⋆ - L_a`
  have hlt : vecMean r < μ - L a := by
    by_contra hge
    rw [hr'] at hK'0
    exact hK'0.ne' (hle hr (not_lt.1 hge)).2.2
  obtain ⟨t, Q, ht, htle, -, hQt, -, -, -, hQ, -⟩ := hproj hr hmean hmax
  obtain ⟨t', Q', ht', ht'le, -, hQt', -, -, -, hQ', -⟩ := hproj hr hlt (by linarith)
  -- the denominators `1 - λ (y - ℓ)` are positive below `x_max`
  have hden : ∀ (s ℓ : ℝ), 0 < s → ℓ < S.max' hSne → s ≤ 1 / (S.max' hSne - ℓ) →
      ∀ y : ℝ, y < S.max' hSne → 0 < 1 - s * (y - ℓ) := fun s ℓ hs hℓ hsle y hy ↦ by
    have hb : 0 < S.max' hSne - ℓ := sub_pos.2 hℓ
    have h1 : s * (S.max' hSne - ℓ) ≤ 1 := by
      rwa [le_div_iff₀ hb] at hsle
    nlinarith
  -- an atom `y` of `ν_a` is a point of `S` with `r(y) > 0`
  have hatom : ∀ y : ℝ, 0 < ν a {y} → ∃ hy : y ∈ S, 0 < r ⟨y, hy⟩ := fun y hy ↦ by
    have hyS : y ∈ S := by
      by_contra hyS
      have hle' : ν a {y} ≤ ν a (↑S : Set ℝ)ᶜ :=
        measure_mono (Set.singleton_subset_iff.2 (by simpa using hyS))
      rw [hν.2 a] at hle'
      exact hy.ne' (le_antisymm hle' zero_le)
    exact ⟨hyS, ENNReal.toReal_pos hy.ne' (measure_ne_top _ _)⟩
  -- at an interior atom where the two projections agree, the two weights agree
  have hweq : ∀ x : S, (x : ℝ) < S.max' hSne → 0 < r x → Q x = Q' x →
      t * ((x : ℝ) - μ) = t' * ((x : ℝ) - (μ - L a)) := fun x hx hrx hQQ ↦ by
    have hd := hden t μ ht hmax htle x hx
    have hd' := hden t' (μ - L a) ht' (by linarith) ht'le x hx
    rw [hQt x hrx, hQt' x hrx, div_eq_div_iff hd.ne' hd'.ne'] at hQQ
    have := mul_left_cancel₀ hrx.ne' hQQ
    linarith
  obtain ⟨y, z, hyz, hy0, hy1, hz0, hz1, hνy, hνz⟩ := htwo
  obtain ⟨hyS, hry⟩ := hatom y hνy
  obtain ⟨hzS, hrz⟩ := hatom z hνz
  have hdiff : ∃ x : S, S.min' hSne < x ∧ (x : ℝ) < S.max' hSne ∧ Q x ≠ Q' x := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    have h1 := hweq ⟨y, hyS⟩ hy1 hry (hall ⟨y, hyS⟩ hy0 hy1)
    have h2 := hweq ⟨z, hzS⟩ hz1 hrz (hall ⟨z, hzS⟩ hz0 hz1)
    simp only at h1 h2
    have htt : t = t' := by
      have hm : (t - t') * (y - z) = 0 := by linear_combination h1 - h2
      rcases mul_eq_zero.1 hm with h | h
      · linarith
      · exact absurd (sub_eq_zero.1 h) hyz
    subst htt
    have : t * L a = 0 := by linear_combination -h1
    exact (mul_pos ht hLa).ne' this
  exact htv Q Q' hQ (by rw [hr']; exact hQ') (Or.inr hdiff) c hc hcK

omit [DecidableEq α] in
/-- **Implication** [INC-P002, Proposition `prop:criteria`(b), general `d`, and Lemma
`lem:projection` ⇒ Proposition `prop:criteria`(b), mean gap]: the criterion
`D^d_a(c) < 1 / K_0 ⟺ d(Q⋆, ν'_a) > L_a` for every test class (the frozen statement
`Incognita.Statements.P002.criteria_source_helps` at the given instance, hypothesis `hcrit`), at
the test class `{y ↦ y}` of the mean gap, with `m(Q⋆) = μ⋆` (the frozen statement
`Incognita.Statements.P002.projection`, hypothesis `hproj`), gives
`D^mean_a(c) < 1 / K_0 ⟺ |m(ν'_a) - μ⋆| > L_a`, and, when `m(ν'_a) ≤ μ⋆ + L_a`,
`⟺ m(ν'_a) < μ⋆ - L_a` (`Incognita.Statements.P002.criteria_source_helps_mean`). Same
hypotheses, same conclusion; the frozen proof goes through the library lemma
`ofReal_driftConstant_meanClass_lt_iff` instead. -/
lemma criteria_source_helps_mean_of_criteria_source_helps
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hSne : S.Nonempty) {L : α → ℝ}
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hmax : bestMean ν < S.max' hSne) {c : ℝ} (hc : 0 < c)
    (hcrit : ∀ {𝓕 : Set (S → ℝ)}, IsTestClass 𝓕 → ∀ {c : ℝ}, 0 < c →
      ∀ Q : S → ℝ, IsKLProj (lawVec S (ν a)) (bestMean ν) Q →
        (ENNReal.ofReal (armConstant (𝓕) L ν ν' a c) <
            (vecKs S (lawVec S (ν a)) (bestMean ν))⁻¹ ↔
          L a < ipm 𝓕 Q (lawVec S (ν' a))))
    (hproj : ∀ {ρ : S → ℝ}, ρ ∈ probVecs S → ∀ {ℓ : ℝ}, vecMean ρ < ℓ → ℓ < S.max' hSne →
      ∃ (lam : ℝ) (Q : S → ℝ), 0 < lam ∧ lam ≤ 1 / (S.max' hSne - ℓ) ∧ Q ∈ probVecs S ∧
        (∀ y : S, 0 < ρ y → Q y = ρ y / (1 - lam * ((y : ℝ) - ℓ))) ∧
        (∀ y : S, ρ y = 0 → (y : ℝ) ≠ S.max' hSne → Q y = 0) ∧
        (∀ y : S, (y : ℝ) = S.max' hSne → 0 < Q y → ρ y = 0 → lam = 1 / (S.max' hSne - ℓ)) ∧
        vecMean Q = ℓ ∧
        IsKLProj ρ ℓ Q ∧ (∀ Q', IsKLProj ρ ℓ Q' → Q' = Q) ∧
        vecKs S ρ ℓ = vecKL ρ Q ∧ 0 < vecKL ρ Q ∧ vecKL ρ Q < ∞) :
    (ENNReal.ofReal (armConstant (meanClass S) L ν ν' a c) <
        (vecKs S (lawVec S (ν a)) (bestMean ν))⁻¹ ↔ L a < |(ν' a)[id] - bestMean ν|) ∧
      ((ν' a)[id] ≤ bestMean ν + L a →
        (ENNReal.ofReal (armConstant (meanClass S) L ν ν' a c) <
          (vecKs S (lawVec S (ν a)) (bestMean ν))⁻¹ ↔ (ν' a)[id] < bestMean ν - L a)) := by
  have := hν.1
  have := hν'.1
  have hr := lawVec_mem_probVecs (hν.2 a)
  have hmean : vecMean (lawVec S (ν a)) < bestMean ν := by
    rwa [← integral_id_eq_vecMean (hν.2 a)]
  -- the mean gap is the distance of the test class `{y ↦ y}`
  have hmc : IsTestClass (meanClass S) := ⟨Set.singleton_nonempty _, fun f hf y ↦ by
    rw [Set.mem_singleton_iff.mp hf]
    exact hS y y.property⟩
  obtain ⟨-, Q, -, -, -, -, -, -, hQm, hQ, -⟩ := hproj hr hmean hmax
  have h1 := hcrit hmc hc Q hQ
  rw [ipm_meanClass, hQm, ← integral_id_eq_vecMean (hν'.2 a), abs_sub_comm] at h1
  refine ⟨h1, fun h ↦ h1.trans ?_⟩
  rw [lt_abs]
  constructor
  · rintro (h' | h') <;> linarith
  · intro h'
    right
    linarith

end Incognita.TransferBandits.Relations
