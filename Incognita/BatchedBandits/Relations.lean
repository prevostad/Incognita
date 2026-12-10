/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.ExampleLearners
public import Incognita.BatchedBandits.KInf
public import LMLExplore.Identification.Task.RealLaws

/-! # Relations between the information models, the grids and consistency

The basic relations of [INC-P006, Theorem `thm:main`], in the generality of the definitions
(any action and feedback types, any `K`): the information models `𝓜_k` are nested and strictly
nested, `𝓜_⊤` is the set of families of batched learners, refining a grid preserves batching and
coarsening it preserves consistency at the batch ends, and on the sequential grid `𝖲_s` both
notions reduce to their sequential counterparts.

## Main statements

* `InfoModel.mono`: `𝓜_k ⊆ 𝓜_k'` for `k ≤ k'`.
* `exists_infoModel_and_not_infoModel`: `𝓜_k' ⊄ 𝓜_k` for `k < k'` (two distinct actions).
* `infoModel_top_iff`: a family is in `𝓜_⊤` iff each of its learners is batched on its grid.
* `isBatched_iff_exists_infoModel_top`: a learner is batched on `g` iff it is the component at
  `g` of a family in `𝓜_⊤`.
* `IsBatched.of_isFiner`: a learner batched on `g'` is batched on every grid finer than `g'`.
* `IsConsistentAtBatchEnds.of_isFiner`: consistency at the batch ends of `g` passes to every grid
  `g'` coarser than `g`.
* `isBatched_sequential_iff`: batched on `𝖲_s` iff the rewards are ignored in the rounds `< s`.
* `isConsistentAtBatchEnds_sequential_iff`: consistent at the batch ends of `𝖲_s` iff
  (sequentially) consistent.

Further relations, in the namespace `Relations`:

* `Relations.exists_infoModel_zero_of_isBatched`, `Relations.isBatched_iff_exists_infoModel`: a
  learner is batched on `g` iff it is the component at `g` of a family in `𝓜_k`, for every `k`
  (the last claim of [INC-P006, Theorem `thm:main`(i)] is the case `k = ⊤`).
* `Relations.kinf_bounds_of_gap_pos_of_kinf_bounds`: [INC-P006, Proposition `prop:kinf`], (iii)
  implies (v).
* `Relations.dInf_unitLaws_eq_zero_iff_of_kinf`: [INC-P006, Proposition `prop:kinf`], (i)-(iii)
  give `𝒦_inf(P, μ) = 0` iff `μ ≤ m(P)` and `μ < 1`.
* `Relations.unitLaws_eq_image_unitIntervalLaws`: the laws on `[0, 1]` are LMLExplore's
  `unitIntervalLaws`.
* `Relations.klBer_monotone_pinsker_of_kinf`: [INC-P006, Proposition `prop:kinf`], (iii) and (iv)
  give three of the four claims of Lemma `lem:kl` (all but continuity).
* `Relations.isConsistentAtBatchEnds_sequential_iff_of_iff_regret`: [INC-P006, Lemma
  `lem:consist-regret`] implies the second claim of Theorem `thm:main`(iii).
* `Relations.infoModel_strict_of_witnesses_infoModel`: [INC-P006, Proposition `prop:witnesses`(d)]
  and the inclusions of Theorem `thm:main`(i) give its strictness.
* `Relations.isConsistentAtBatchEnds_ucbAlg_of_ucb_sequential`: [INC-P006, Corollary `cor:ucb`]
  and Theorem `thm:main`(ii) make `UCB` consistent at the batch ends of every grid on `𝒫`.
* `Relations.grid_t_ge_of_grid_logEnd`, `Relations.grid_t_ge_of_grid_batchOf`: [INC-P006, Lemma
  `lem:grid`], items (iii) and (ii) each independently imply item (i).
* `Relations.isConsistentAtBatchEnds_iff_regret_of_regret_eq_and_bounds`: [INC-P006, Lemma
  `lem:counts`(ii)] implies Lemma `lem:consist-regret`.
* `Relations.isBatched_of_isFiner_of_seesRewardsUpTo_iff_mask`: [INC-P006, Lemma `lem:mask`]
  implies the first claim of Theorem `thm:main`(ii).
* `Relations.isBatched_sequential_iff_of_grid_batchOf_of_mask`: [INC-P006, Lemmas `lem:grid`(ii)
  and `lem:mask`] imply the first claim of Theorem `thm:main`(iii).

Three former duplicates are deprecated aliases:
`Relations.isBatched_seesRewardsUpTo_zero_of_isBatched_sequential_iff` of
`IsBatched.seesRewardsUpTo_zero`,
`Relations.dInf_range_bernoulliMeasure_of_one_le_of_dInf_unitLaws_eq_top_of_one_le` of LMLExplore's
`LMLExplore.Bandits.dInf_range_bernoulliMeasure_of_one_le`, and
`Relations.klBer_le_dInf_unitLaws_of_klBer_le_kInfUpper` of `klBer_le_dInf_unitLaws`. The bound
`K⁺ ≤ 𝒦_inf` (`Relations.kInfUpper_unitIntervalLaws_le_dInf_unitLaws`) is in
`Incognita.BatchedBandits.KInf`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter

open scoped Topology

namespace Incognita.BatchedBandits

section InfoModel

variable {𝓐 𝓨 : Type*} [MeasurableSpace 𝓐] [MeasurableSpace 𝓨] {K : ℕ}

/-- The information models are nested: `𝓜_k ⊆ 𝓜_k'` for `k ≤ k'` [INC-P006, Theorem
`thm:main`(i)]. Agreement of the grids on `t 1, …, t (ℓ + k')` implies agreement on
`t 1, …, t (ℓ + k)`. -/
lemma InfoModel.mono {k k' : ℕ∞} (hkk' : k ≤ k') {π : Grid K → Algorithm Unit 𝓐 𝓨}
    (h : InfoModel k π) : InfoModel k' π :=
  ⟨h.isBatched, fun g g' ℓ n hg hg' ht ↦ h.policy_eq g g' ℓ n hg hg' fun j hj hjk ↦
    ht j hj (hjk.trans (by gcongr))⟩

/-- `𝓜_⊤` is the set of families of batched learners: condition (b) of `InfoModel ⊤` only compares
a grid with itself. -/
lemma infoModel_top_iff {π : Grid K → Algorithm Unit 𝓐 𝓨} :
    InfoModel ⊤ π ↔ ∀ g, IsBatched (π g) g := by
  refine ⟨fun h ↦ h.isBatched, fun h ↦ ⟨h, fun g g' ℓ n _ _ ht ↦ ?_⟩⟩
  rw [Grid.eq_of_forall_one_le_t_eq fun j hj ↦ ht j hj (by simp)]

/-- A learner is batched on `g` iff it is the component at `g` of a family in `𝓜_⊤`
[INC-P006, Theorem `thm:main`(i)]. For the direct implication, the family plays the learner on `g`
and the constant learner `Const_a` (batched on every grid) on the other grids; this needs an
action `a`. -/
lemma isBatched_iff_exists_infoModel_top [Nonempty 𝓐] {alg : Algorithm Unit 𝓐 𝓨} {g : Grid K} :
    IsBatched alg g ↔ ∃ π : Grid K → Algorithm Unit 𝓐 𝓨, InfoModel ⊤ π ∧ π g = alg := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨π, hπ, hg⟩ ↦ hg ▸ hπ.isBatched g⟩
  obtain ⟨a⟩ := ‹Nonempty 𝓐›
  refine ⟨fun g' ↦ if g' = g then alg else Algorithm.const (Measure.dirac a),
    infoModel_top_iff.mpr fun g' ↦ ?_, by simp⟩
  by_cases hg : g' = g
  · subst hg
    simpa only [ite_true] using h
  · simpa only [hg, ite_false] using isBatched_const (Measure.dirac a) g'

/-- The inclusion `𝓜_k ⊆ 𝓜_k'` is strict for `k < k'` [INC-P006, Theorem `thm:main`(i)]: with
`k = m` finite, the parity learner `Par^{(m)}` is in `𝓜_{m+1} ⊆ 𝓜_k'` and not in `𝓜_m`. -/
lemma exists_infoModel_and_not_infoModel [MeasurableSingletonClass 𝓐] {c₁ c₂ : 𝓐}
    (hc : c₁ ≠ c₂) {k k' : ℕ∞} (hkk' : k < k') :
    ∃ π : Grid K → Algorithm Unit 𝓐 𝓨, InfoModel k' π ∧ ¬ InfoModel k π := by
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hkk'.ne_top
  refine ⟨fun g ↦ parityAlg m c₁ c₂ g, (infoModel_parityAlg m c₁ c₂).mono ?_,
    not_infoModel_parityAlg m hc⟩
  rw [Nat.cast_add, Nat.cast_one]
  exact Order.add_one_le_of_lt hkk'

end InfoModel

section Grids

variable {𝓐 𝓨 : Type*} [MeasurableSpace 𝓐] [MeasurableSpace 𝓨] {K : ℕ}

/-- Refining a grid preserves batching [INC-P006, Theorem `thm:main`(ii)]: a learner batched on
`g'` is batched on every grid `g` finer than `g'`. -/
lemma IsBatched.of_isFiner {g g' : Grid K} (hgg' : g.IsFiner g') {alg : Algorithm Unit 𝓐 𝓨}
    (h : IsBatched alg g') : IsBatched alg g :=
  fun n ↦ (h n).mono (Grid.t_batchOf_sub_one_le_of_isFiner hgg' n)

/-- On the sequential grid `𝖲_s`, a learner is batched iff its policies ignore the rewards in the
rounds `n < s` (the first batch) [INC-P006, Theorem `thm:main`(iii)]: from the round `s` on, the
batch before that of `n` ends at `n`, and every policy sees the rewards of its own history. -/
lemma isBatched_sequential_iff {s : ℕ} (hs : max 2 K ≤ s) {alg : Algorithm Unit 𝓐 𝓨} :
    IsBatched alg (Grid.sequential s hs) ↔ ∀ n < s, SeesRewardsUpTo alg n 0 := by
  constructor
  · intro h n hn
    have := h n
    rwa [Grid.sequential_batchOf_of_lt hn, Nat.sub_self, Grid.t_zero] at this
  · intro h n
    rcases lt_or_ge n s with hn | hn
    · rw [Grid.sequential_batchOf_of_lt hn, Nat.sub_self, Grid.t_zero]
      exact h n hn
    · rw [Grid.sequential_batchOf hn, show n - s + 2 - 1 = n - s + 1 by omega,
        Grid.sequential_t (by omega), show s + (n - s + 1) - 1 = n by omega]
      exact seesRewardsUpTo_self alg n

end Grids

section Consistency

variable {α : Type*} [MeasurableSpace α] [DecidableEq α] {K : ℕ}

/-- Consistency at the batch ends passes from a grid `g` to every grid `g'` coarser than `g`
[INC-P006, Theorem `thm:main`(ii)]: the ends of `g'` form a subsequence `t (φ ℓ)` of the ends of
`g`, with `φ` strictly increasing. -/
lemma IsConsistentAtBatchEnds.of_isFiner {g g' : Grid K} (hgg' : g.IsFiner g')
    {E : Set (Kernel α ℝ)} {alg : Algorithm Unit α ℝ} (h : IsConsistentAtBatchEnds alg g E) :
    IsConsistentAtBatchEnds alg g' E := by
  choose φ hφ using fun ℓ ↦ hgg' (Set.mem_range_self ℓ)
  have hmono : StrictMono φ := fun a b hab ↦
    g.strictMono.lt_iff_lt.mp (by rw [hφ, hφ]; exact g'.strictMono hab)
  intro ν hν _ c hc p hp
  refine ((h ν hν c hc p hp).comp hmono.tendsto_atTop).congr fun ℓ ↦ ?_
  simp only [Function.comp_apply, hφ]

/-- On the sequential grid `𝖲_s`, consistency at the batch ends implies (sequential)
consistency [INC-P006, Theorem `thm:main`(iii)]: every horizon `T ≥ s` is a batch end of `𝖲_s`,
and the expected regret is `∑_c Δ_c E[N_c(T)]`. -/
lemma IsConsistentAtBatchEnds.isConsistent_of_sequential [Finite α]
    [MeasurableSingletonClass α] {s : ℕ} (hs : max 2 K ≤ s) {E : Set (Kernel α ℝ)}
    {alg : Algorithm Unit α ℝ} (h : IsConsistentAtBatchEnds alg (Grid.sequential s hs) E) :
    LMLExplore.Bandits.IsConsistent alg E := by
  have := Fintype.ofFinite α
  refine (LMLExplore.Bandits.isConsistent_def _ _).mpr fun ν hν _ p hp ↦ ?_
  have hψ : Tendsto (fun n : ℕ ↦ n - s + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + s, fun n hn ↦ by omega⟩
  have hc : ∀ c ∈ Finset.univ, Tendsto (fun n : ℕ ↦ gap ν c * ((∫ ω,
      (pullCount IT.action c n ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν))) / (n : ℝ) ^ p))
      atTop (𝓝 0) := by
    intro c _
    rcases (gap_nonneg (ν := ν) (a := c)).eq_or_lt with h0 | hpos
    · simp only [← h0, zero_mul]
      exact tendsto_const_nhds
    · rw [← mul_zero (gap ν c)]
      refine Tendsto.const_mul _ (((h ν hν c hpos p hp).comp hψ).congr' ?_)
      filter_upwards [eventually_ge_atTop s] with n hn
      simp only [Function.comp_apply]
      rw [Grid.sequential_t (by omega), show s + (n - s + 1) - 1 = n by omega]
  have hsum := tendsto_finsetSum _ hc
  rw [Finset.sum_const_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [integral_regret_eq_sum_gap_mul_integral_pullCount (fun n ↦ IT.measurable_action n),
    Finset.sum_div]
  simp_rw [mul_div_assoc]

/-- On the sequential grid `𝖲_s`, a learner is consistent at the batch ends on `E` iff it is
(sequentially) consistent on `E` [INC-P006, Theorem `thm:main`(iii)]. The hypothesis `E ⊆ 𝒫` of
the paper is not needed. -/
lemma isConsistentAtBatchEnds_sequential_iff [Finite α] [MeasurableSingletonClass α] {s : ℕ}
    (hs : max 2 K ≤ s) {E : Set (Kernel α ℝ)} {alg : Algorithm Unit α ℝ} :
    IsConsistentAtBatchEnds alg (Grid.sequential s hs) E ↔ LMLExplore.Bandits.IsConsistent alg E :=
  ⟨fun h ↦ h.isConsistent_of_sequential hs, fun h ↦ h.isConsistentAtBatchEnds _⟩

end Consistency

/-! ### Further relations

Implications between the items of [INC-P006, Theorem `thm:main`] and of
[INC-P006, Proposition `prop:kinf`], and identifications with the objects of LMLExplore. -/

namespace Relations

variable {𝓐 𝓨 : Type*} [MeasurableSpace 𝓐] [MeasurableSpace 𝓨] {K : ℕ}

@[deprecated (since := "2026-11-19")]
alias isBatched_seesRewardsUpTo_zero_of_isBatched_sequential_iff := IsBatched.seesRewardsUpTo_zero

/-- A learner batched on `g` is the component at `g` of a family in `𝓜_0`, the smallest
information model [INC-P006, Definition `def:infomodel`]. On a grid `g'` the family copies the
policy of `alg` at the round `n` when `n` is in the same batch `b` of `g` and of `g'` and the two
grids have the same ends `t 1, …, t (b - 1)`, and samples a fixed arm `a` otherwise. Condition (b)
of `𝓜_0` holds because two grids that agree up to `t ℓ`, with `n` in their batch `ℓ + 1`, satisfy
the copying condition together or not at all. -/
lemma exists_infoModel_zero_of_isBatched [Nonempty 𝓐] {alg : Algorithm Unit 𝓐 𝓨} {g : Grid K}
    (h : IsBatched alg g) :
    ∃ π : Grid K → Algorithm Unit 𝓐 𝓨, InfoModel 0 π ∧ π g = alg := by
  classical
  obtain ⟨a⟩ := ‹Nonempty 𝓐›
  -- `C g' n`: the grid `g'` copies `alg` at the round `n`
  let C : Grid K → ℕ → Prop := fun g' n ↦
    g'.batchOf n = g.batchOf n ∧ ∀ j, 1 ≤ j → j < g.batchOf n → g'.t j = g.t j
  let π : Grid K → Algorithm Unit 𝓐 𝓨 := fun g' ↦
    { policy := fun n ↦
        if C g' n then alg.policy n else (Algorithm.const (Measure.dirac a)).policy n
      isMarkovKernel_policy := fun n ↦ by split <;> infer_instance }
  have hπ : ∀ g' n, (π g').policy n =
      if C g' n then alg.policy n else (Algorithm.const (Measure.dirac a)).policy n :=
    fun _ _ ↦ rfl
  refine ⟨π, ⟨fun g' n ↦ ?_, fun g' g'' ℓ n h' h'' ht ↦ ?_⟩, ?_⟩
  · intro h₁ h₂ ha hy
    rw [hπ]
    split_ifs with hC
    · refine h n h₁ h₂ ha fun i hi ↦ hy i (hi.trans_eq ?_)
      rcases Nat.lt_or_ge (g.batchOf n - 1) 1 with hb | hb
      · rw [show g.batchOf n - 1 = 0 by omega, hC.1, show g.batchOf n - 1 = 0 by omega,
          g.t_zero, g'.t_zero]
      · rw [hC.1, hC.2 _ hb (by have := g.one_le_batchOf n; omega)]
    · rfl
  · have hC : C g' n ↔ C g'' n := by
      have ht' : ∀ j, 1 ≤ j → j ≤ ℓ → g'.t j = g''.t j :=
        fun j hj hjℓ ↦ ht j hj (by simpa using (Nat.cast_le (α := ℕ∞)).2 hjℓ)
      simp only [C, h', h'']
      refine and_congr_right fun hb ↦ forall_congr' fun j ↦ imp_congr_right fun hj ↦
        imp_congr_right fun hjb ↦ ?_
      rw [ht' j hj (by omega)]
    rw [hπ, hπ, if_congr hC rfl rfl]
  · ext n : 2
    simp [hπ, C]

/-- **Implication** [INC-P006, Theorem `thm:main`(i), last claim, and the inclusions of (i)]: a
learner is batched on `g` iff it is the component at `g` of a family in `𝓜_k`, for **every**
`k : ℕ∞`, not only for `k = ⊤`. The information models differ as sets of families (strictly,
`exists_infoModel_and_not_infoModel`), not by the learners they offer on a single grid. -/
lemma isBatched_iff_exists_infoModel [Nonempty 𝓐] {alg : Algorithm Unit 𝓐 𝓨} {g : Grid K}
    (k : ℕ∞) :
    IsBatched alg g ↔ ∃ π : Grid K → Algorithm Unit 𝓐 𝓨, InfoModel k π ∧ π g = alg := by
  refine ⟨fun h ↦ ?_, fun ⟨π, hπ, hg⟩ ↦ hg ▸ hπ.isBatched g⟩
  obtain ⟨π, hπ, hg⟩ := exists_infoModel_zero_of_isBatched h
  exact ⟨π, hπ.mono zero_le, hg⟩

section KInf

open LMLExplore LMLExplore.Identification
open scoped ENNReal unitInterval

/-- **Implication** [INC-P006, Proposition `prop:kinf`, (iii) implies (v)]: the bounds
`2 (μ - p)² ≤ kl(p, μ) ≤ 𝒦_inf(P, μ) ≤ log ((1 - p) / (1 - μ))`, `𝒦_inf(P, μ) < ∞`, for every law
`P` on `[0, 1]` of mean `p ≤ μ < 1` (item (iii), taken here as the hypothesis `h3`, in the form of
the frozen statement `Incognita.Statements.P006.kinf_bounds`) give item (v) at `P = ν_a`,
`μ = m⋆`: `0 < 2 Δ_a² ≤ K_a ≤ log ((1 - m_a) / (1 - m⋆)) < ∞` for `ν ∈ 𝒫` and a suboptimal arm `a`.
Same constants (`2`, the same logarithm), hypotheses no stronger (`m_a ≤ m⋆ < 1` on `𝒫`). The
proof of the frozen (v), `Incognita.P006.kinf_bounds_of_gap_pos`, already goes this way; here the
implication is stated with (iii) as a hypothesis, so it does not depend on how (iii) is proved. -/
lemma kinf_bounds_of_gap_pos_of_kinf_bounds
    (h3 : ∀ {P : Measure ℝ}, P ∈ unitLaws → ∀ {μ : ℝ}, ∫ x, id x ∂P ≤ μ → μ < 1 →
      ENNReal.ofReal (2 * (μ - ∫ x, id x ∂P) ^ 2) ≤ klBer (∫ x, id x ∂P) μ ∧
        klBer (∫ x, id x ∂P) μ ≤ LMLExplore.Bandits.dInf unitLaws P μ ∧
        LMLExplore.Bandits.dInf unitLaws P μ ≤
          ENNReal.ofReal (Real.log ((1 - ∫ x, id x ∂P) / (1 - μ))) ∧
        LMLExplore.Bandits.dInf unitLaws P μ ≠ ⊤)
    {α : Type*} [Finite α] [MeasurableSpace α] {ν : Kernel α ℝ} (hν : ν ∈ unitBandits α) {a : α}
    (ha : 0 < gap ν a) :
    0 < ENNReal.ofReal (2 * gap ν a ^ 2) ∧
      ENNReal.ofReal (2 * gap ν a ^ 2) ≤
        LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ x, id x ∂(ν b)) ∧
      LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ x, id x ∂(ν b)) ≤
        ENNReal.ofReal
          (Real.log ((1 - ∫ x, id x ∂(ν a)) / (1 - ⨆ b, ∫ x, id x ∂(ν b)))) ∧
      LMLExplore.Bandits.dInf unitLaws (ν a) (⨆ b, ∫ x, id x ∂(ν b)) ≠ ⊤ := by
  have hle : ∫ x, id x ∂(ν a) ≤ ⨆ b, ∫ x, id x ∂(ν b) :=
    le_ciSup (Finite.bddAbove_range fun b ↦ ∫ x, id x ∂(ν b)) a
  obtain ⟨h1, h2, h3, h4⟩ := h3 (hν.1 a) hle hν.2
  exact ⟨ENNReal.ofReal_pos.2 (by positivity), h1.trans h2, h3, h4⟩

/-- **Lower against upper bounds** [INC-P006, Proposition `prop:kinf`, (i)-(iii)]: items (i), (ii)
and (iii), taken here as the hypotheses `h1`, `h2` and `h3` in the form of the frozen statements
`Incognita.Statements.P006.kinf_eq_top_of_one_le`, `kinf_eq_zero_of_lt_mean` and `kinf_bounds`,
together locate the zeros of `𝒦_inf`: for a law `P` on `[0, 1]` of mean `p` and `μ ∈ ℝ`,
`𝒦_inf(P, μ) = 0` iff `μ ≤ p` and `μ < 1`. The value `0` at `μ = p < 1` comes from the upper bound
`log ((1 - p) / (1 - p)) = 0` of (iii), and `𝒦_inf(P, μ) > 0` for `p < μ < 1` from its lower bound
`2 (μ - p)² > 0`. This lemma does not show that (i)-(iii) are consistent: that follows from their
proofs `Incognita.P006.kinf_eq_top_of_one_le`, `kinf_eq_zero_of_lt_mean` and `kinf_bounds`, which
instantiate `h1`, `h2` and `h3`. -/
lemma dInf_unitLaws_eq_zero_iff_of_kinf
    (h1 : ∀ {P : Measure ℝ}, P ∈ unitLaws → ∀ {μ : ℝ}, 1 ≤ μ →
      LMLExplore.Bandits.dInf unitLaws P μ = ⊤)
    (h2 : ∀ {P : Measure ℝ}, P ∈ unitLaws → ∀ {μ : ℝ}, μ < ∫ x, id x ∂P →
      LMLExplore.Bandits.dInf unitLaws P μ = 0)
    (h3 : ∀ {P : Measure ℝ}, P ∈ unitLaws → ∀ {μ : ℝ}, ∫ x, id x ∂P ≤ μ → μ < 1 →
      ENNReal.ofReal (2 * (μ - ∫ x, id x ∂P) ^ 2) ≤ klBer (∫ x, id x ∂P) μ ∧
        klBer (∫ x, id x ∂P) μ ≤ LMLExplore.Bandits.dInf unitLaws P μ ∧
        LMLExplore.Bandits.dInf unitLaws P μ ≤
          ENNReal.ofReal (Real.log ((1 - ∫ x, id x ∂P) / (1 - μ))) ∧
        LMLExplore.Bandits.dInf unitLaws P μ ≠ ⊤)
    {P : Measure ℝ} (hP : P ∈ unitLaws) (μ : ℝ) :
    LMLExplore.Bandits.dInf unitLaws P μ = 0 ↔ μ ≤ ∫ x, id x ∂P ∧ μ < 1 := by
  constructor
  · intro h0
    by_contra hμ
    rcases le_or_gt 1 μ with h1μ | h1μ
    · simp [h1 hP h1μ] at h0
    · have hpμ : ∫ x, id x ∂P < μ := lt_of_not_ge fun h ↦ hμ ⟨h, h1μ⟩
      have hb := (h3 hP hpμ.le h1μ).1.trans ((h3 hP hpμ.le h1μ).2.1.trans h0.le)
      rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hb
      nlinarith [sub_pos.2 hpμ]
  · rintro ⟨hpμ, h1μ⟩
    rcases hpμ.lt_or_eq with hlt | rfl
    · exact h2 hP hlt
    · have hb := (h3 hP le_rfl h1μ).2.2.1
      rwa [div_self (sub_pos.2 h1μ).ne', Real.log_one, ENNReal.ofReal_zero,
        nonpos_iff_eq_zero] at hb

@[deprecated (since := "2026-11-19")]
alias dInf_range_bernoulliMeasure_of_one_le_of_dInf_unitLaws_eq_top_of_one_le :=
  LMLExplore.Bandits.dInf_range_bernoulliMeasure_of_one_le

/-- **Same object**: the set `𝓜 = unitLaws` of laws on `[0, 1]` [INC-P006, Definition
`def:instance`] is LMLExplore's `unitIntervalLaws`, a set of `ProbabilityMeasure ℝ`, seen in
`Measure ℝ`. -/
lemma unitLaws_eq_image_unitIntervalLaws :
    unitLaws = ProbabilityMeasure.toMeasure '' unitIntervalLaws := by
  ext Q
  constructor
  · intro hQ
    exact ⟨⟨Q, hQ.1⟩, mem_unitIntervalLaws_iff.2 hQ.2, rfl⟩
  · rintro ⟨Q', hQ', rfl⟩
    exact ⟨inferInstance, mem_unitIntervalLaws_iff.1 hQ'⟩

@[deprecated (since := "2026-11-19")]
alias klBer_le_dInf_unitLaws_of_klBer_le_kInfUpper := klBer_le_dInf_unitLaws

/-- **Implication** [INC-P006, Proposition `prop:kinf`, (iii) and (iv), and Lemma `lem:kl`]:
items (iii) and (iv), taken here as the hypotheses `h3` and `h4` in the form of the frozen
statements `Incognita.Statements.P006.kinf_bounds` and `kinf_bernoulli`, give three of the four
claims of
`lem:kl` (frozen as `Incognita.Statements.P006.klBer_monotone_pinsker`), with the same constant and
the same hypotheses `p ∈ [0, 1)`, `q ∈ [p, 1]`: `q ↦ kl(p, q)` is nondecreasing on `[p, 1]`,
`kl(p, p) = 0` and `kl(p, q) ≥ 2 (q - p)²`. Item (iii) at the law `δ_p` (of mean `p`) gives the
quadratic bound for `q < 1` and, through its upper bound `log ((1 - p) / (1 - p)) = 0`,
`kl(p, p) = 0`; item (iv) writes `kl(p, ·)` on `[p, 1)` as `𝒦_inf(Ber(p), ·)`, nondecreasing as
every `𝒦_inf(P, ·)` (`dInf_mono`); at `q = 1`, `kl(p, 1) = ∞`. The continuity claim does not
follow. The paper and the frozen proofs go the other way (`lem:kl` is used to prove (iii) and
(iv)); here the implication takes (iii) and (iv) as hypotheses, so it does not depend on their
proofs. -/
lemma klBer_monotone_pinsker_of_kinf
    (h3 : ∀ {P : Measure ℝ}, P ∈ unitLaws → ∀ {μ : ℝ}, ∫ x, id x ∂P ≤ μ → μ < 1 →
      ENNReal.ofReal (2 * (μ - ∫ x, id x ∂P) ^ 2) ≤ klBer (∫ x, id x ∂P) μ ∧
        klBer (∫ x, id x ∂P) μ ≤ LMLExplore.Bandits.dInf unitLaws P μ ∧
        LMLExplore.Bandits.dInf unitLaws P μ ≤
          ENNReal.ofReal (Real.log ((1 - ∫ x, id x ∂P) / (1 - μ))) ∧
        LMLExplore.Bandits.dInf unitLaws P μ ≠ ⊤)
    (h4 : ∀ {p : I} {μ : ℝ}, (p : ℝ) ≤ μ → μ < 1 →
      LMLExplore.Bandits.dInf unitLaws (bernoulliMeasure (1 : ℝ) 0 p) μ = klBer p μ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    MonotoneOn (klBer p) (Set.Icc p 1) ∧ klBer p p = 0 ∧
      ∀ q ∈ Set.Icc p 1, ENNReal.ofReal (2 * (q - p) ^ 2) ≤ klBer p q := by
  have hP : Measure.dirac p ∈ unitLaws := dirac_mem_unitLaws ⟨hp0, hp1.le⟩
  have hmean : ∫ x, id x ∂(Measure.dirac p) = p := by simp
  have htop : klBer p 1 = ⊤ :=
    (klBer_eq_top_iff ⟨hp0, hp1.le⟩ ⟨zero_le_one, le_rfl⟩).2 (Or.inr ⟨rfl, hp1.ne⟩)
  have hself : klBer p p = 0 := by
    have h := h3 hP hmean.le hp1
    rw [hmean, div_self (sub_pos.2 hp1).ne', Real.log_one, ENNReal.ofReal_zero] at h
    exact nonpos_iff_eq_zero.1 (h.2.1.trans h.2.2.1)
  refine ⟨fun q₁ hq₁ q₂ hq₂ hq ↦ ?_, hself, fun q hq ↦ ?_⟩
  · rcases hq₂.2.lt_or_eq with hq₂1 | rfl
    · let p' : I := ⟨p, hp0, hp1.le⟩
      have e₁ : klBer p q₁ = LMLExplore.Bandits.dInf unitLaws (bernoulliMeasure (1 : ℝ) 0 p') q₁ :=
        (h4 (p := p') hq₁.1 (hq.trans_lt hq₂1)).symm
      have e₂ : klBer p q₂ = LMLExplore.Bandits.dInf unitLaws (bernoulliMeasure (1 : ℝ) 0 p') q₂ :=
        (h4 (p := p') (hq₁.1.trans hq) hq₂1).symm
      rw [e₁, e₂]
      exact dInf_mono _ _ hq
    · rw [htop]
      exact le_top
  · rcases hq.2.lt_or_eq with hq1 | rfl
    · have h := (h3 hP (hmean.le.trans hq.1) hq1).1
      rwa [hmean] at h
    · rw [htop]
      exact le_top

end KInf

section Consistency

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [MeasurableSingletonClass α] in
/-- **Implication** [INC-P006, Lemma `lem:consist-regret` and Theorem `thm:main`(iii), second
claim]: the lemma, taken here as the hypothesis `hreg` in the form of the frozen statement
`Incognita.Statements.P006.isConsistentAtBatchEnds_iff_regret`, gives the frozen statement
`Incognita.Statements.P006.isConsistentAtBatchEnds_sequential_iff` with the same hypotheses: on
`𝖲_s` the batch ends are `t ℓ = ℓ + (s - 1)` for `ℓ ≥ 1`, so the regret criterion along the batch
ends is LMLExplore's regret criterion `IsConsistent` [LS, Definition 16.1] along a shift of `ℕ`.
The hypothesis `K ≥ 2` is not used. The frozen proof of (iii) goes through the counts directly. -/
@[nolint unusedArguments]
lemma isConsistentAtBatchEnds_sequential_iff_of_iff_regret
    (hreg : ∀ {E : Set (Kernel α ℝ)}, E ⊆ unitBandits α → ∀ (g : Grid (Fintype.card α))
      (alg : Algorithm Unit α ℝ), IsConsistentAtBatchEnds alg g E ↔
        ∀ ν ∈ E, ∀ [IsMarkovKernel ν], ∀ p : ℝ, 0 < p →
          Tendsto (fun ℓ : ℕ ↦ (∫ ω, regret ν IT.action (g.t ℓ) ω
            ∂(trajMeasure alg (Environment.bandit ν))) / (g.t ℓ : ℝ) ^ p) atTop (𝓝 0))
    (_hK : 2 ≤ Fintype.card α) {s : ℕ} (hs : max 2 (Fintype.card α) ≤ s)
    {E : Set (Kernel α ℝ)} (hE : E ⊆ unitBandits α) (alg : Algorithm Unit α ℝ) :
    IsConsistentAtBatchEnds alg (Grid.sequential s hs) E ↔
      LMLExplore.Bandits.IsConsistent alg E := by
  -- along the ends of `𝖲_s`, a sequence tends to `0` iff it does along `ℕ`
  have key : ∀ f : ℕ → ℝ, Tendsto (fun ℓ ↦ f ((Grid.sequential s hs).t ℓ)) atTop (𝓝 0) ↔
      Tendsto f atTop (𝓝 0) := by
    intro f
    rw [← Filter.tendsto_add_atTop_iff_nat (f := f) (s - 1)]
    refine tendsto_congr' ?_
    filter_upwards [eventually_ge_atTop 1] with ℓ hℓ
    rw [Grid.sequential_t hℓ, show s + ℓ - 1 = ℓ + (s - 1) by omega]
  rw [hreg hE, LMLExplore.Bandits.isConsistent_def]
  exact forall₂_congr fun ν _ ↦ forall_congr' fun _ ↦ forall₂_congr fun p _ ↦
    key fun n ↦ (∫ ω, regret ν IT.action n ω ∂(trajMeasure alg (Environment.bandit ν))) /
      (n : ℝ) ^ p

variable [Nonempty α]

/-- **Implication** [INC-P006, Corollary `cor:ucb` and Theorem `thm:main`(ii), second claim]: the
corollary and (ii), taken here as the hypotheses `hucb` and `hfiner` in the form of the frozen
statements `Incognita.Statements.P006.ucb_sequential` and `isConsistentAtBatchEnds_of_isFiner`,
make `UCB` consistent at the batch ends of **every** grid on `𝒫`, since `𝖲_K` is finer than every
grid (`t 1 ≥ K`, `Grid.sequential_isFiner`). `UCB` stays batched on `𝖲_K` only: this does not
answer the question left open after `cor:ucb` (a learner batched on a grid with batches of size
larger than one, consistent at its batch ends on `𝒫`). Same hypotheses as the corollary. -/
lemma isConsistentAtBatchEnds_ucbAlg_of_ucb_sequential
    (hucb : ∀ (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α),
      IsBatched (ucbAlg e) (Grid.sequential (Fintype.card α) (max_le hK le_rfl)) ∧
        IsConsistentAtBatchEnds (ucbAlg e) (Grid.sequential (Fintype.card α) (max_le hK le_rfl))
          (unitBandits α))
    (hfiner : 2 ≤ Fintype.card α → ∀ {g g' : Grid (Fintype.card α)}, g.IsFiner g' →
      ∀ {E : Set (Kernel α ℝ)}, E ⊆ unitBandits α → ∀ {alg : Algorithm Unit α ℝ},
        IsConsistentAtBatchEnds alg g E → IsConsistentAtBatchEnds alg g' E)
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) (g : Grid (Fintype.card α)) :
    IsConsistentAtBatchEnds (ucbAlg e) g (unitBandits α) :=
  hfiner hK (Grid.sequential_isFiner g.card_le_t_one) subset_rfl (hucb hK e).2

end Consistency

section Witnesses

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Implication** [INC-P006, Proposition `prop:witnesses`(d) and Theorem `thm:main`(i)]: the
witnesses of (d), taken here as the hypothesis `hd` in the form of the frozen statement
`Incognita.Statements.P006.witnesses_infoModel`, and the inclusions `𝓜_k ⊆ 𝓜_k'`, the hypothesis
`hmono` in the form of `Incognita.Statements.P006.infoModel_mono`, give the strictness of (i),
the frozen statement `Incognita.Statements.P006.infoModel_strict`, with the same hypotheses: for
`k < k'`, `k = m` is finite, and `Par^{(m)}` is in `𝓜_{m+1} ⊆ 𝓜_k'` and not in `𝓜_m`. The frozen
proof of (i) already uses `Par^{(m)}` (`exists_infoModel_and_not_infoModel`); here the implication
takes (d) as a hypothesis, so it does not depend on how (d) is proved. -/
lemma infoModel_strict_of_witnesses_infoModel
    (hd : ∀ [DecidableEq α] [Nonempty α] (hK : 2 ≤ Fintype.card α)
      (e : Fin (Fintype.card α) ≃ α),
      InfoModel 0 (fun g : Grid (Fintype.card α) ↦ frozenLeaderAlg e g) ∧
        (∀ c : α, InfoModel 0 (fun _ : Grid (Fintype.card α) ↦
          (Algorithm.const (Measure.dirac c) : Algorithm Unit α ℝ))) ∧
        ∀ k : ℕ,
          InfoModel ((k + 1 : ℕ) : ℕ∞) (fun g : Grid (Fintype.card α) ↦
            (parityAlg k (e ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hK⟩)
              (e ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hK⟩) g : Algorithm Unit α ℝ)) ∧
          ¬ InfoModel (k : ℕ∞) (fun g : Grid (Fintype.card α) ↦
            (parityAlg k (e ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hK⟩)
              (e ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hK⟩) g : Algorithm Unit α ℝ)))
    (hmono : 2 ≤ Fintype.card α → ∀ {k k' : ℕ∞}, k ≤ k' →
      ∀ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, InfoModel k π → InfoModel k' π)
    (hK : 2 ≤ Fintype.card α) {k k' : ℕ∞} (hkk' : k < k') :
    ∃ π : Grid (Fintype.card α) → Algorithm Unit α ℝ, InfoModel k' π ∧ ¬ InfoModel k π := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hkk'.ne_top
  obtain ⟨h1, h2⟩ := (hd hK (Fintype.equivFin α).symm).2.2 m
  refine ⟨_, hmono hK ?_ _ h1, h2⟩
  rw [Nat.cast_add, Nat.cast_one]
  exact Order.add_one_le_of_lt hkk'

end Witnesses

section GridAndCounts

/-- A sequence of natural numbers with `t ℓ < t (ℓ + 1)` for every `ℓ ≥ 1` satisfies
`t 1 + ℓ - 1 ≤ t ℓ` for every `ℓ ≥ 1` and tends to `∞`. -/
private lemma nat_ge_add_sub_one_and_tendsto_of_lt_succ {t : ℕ → ℕ}
    (hstep : ∀ ℓ, 1 ≤ ℓ → t ℓ < t (ℓ + 1)) :
    (∀ ℓ, 1 ≤ ℓ → t 1 + ℓ - 1 ≤ t ℓ) ∧ Tendsto t atTop atTop := by
  have hge : ∀ ℓ, 1 ≤ ℓ → t 1 + ℓ - 1 ≤ t ℓ := by
    intro ℓ hℓ
    induction ℓ, hℓ using Nat.le_induction with
    | base => omega
    | succ ℓ hℓ ih => have := hstep ℓ hℓ; omega
  refine ⟨hge, tendsto_atTop_atTop.mpr fun b ↦ ⟨max 1 (b + 1), fun ℓ hℓ ↦ ?_⟩⟩
  have := hge ℓ ((le_max_left _ _).trans hℓ)
  have := (le_max_right _ _).trans hℓ
  omega

/-- **Implication** [INC-P006, Lemma `lem:grid`, (iii) implies (i)]: item (iii), taken here as the
hypothesis `hlog` in the form of the frozen statement `Incognita.Statements.P006.grid_logEnd`, gives
item (i), `Incognita.Statements.P006.grid_t_ge`, with the same hypotheses and without using the
fields of `Grid`: `log (t ℓ) ≥ log 2 > 0` and strict monotonicity of `log (t ℓ)` on `ℓ ≥ 1` force
`t ℓ < t (ℓ + 1)` in `ℕ`. -/
lemma grid_t_ge_of_grid_logEnd {K : ℕ} (g : Grid K)
    (hlog : (∀ ℓ, 1 ≤ ℓ → Real.log 2 ≤ g.logEnd ℓ) ∧ 0 < Real.log 2 ∧
      StrictMonoOn g.logEnd (Set.Ici 1) ∧
      (∀ ℓ, 2 ≤ ℓ → 1 < g.ratio ℓ) ∧
      (∀ ℓ, 2 ≤ ℓ → g.logEnd ℓ = g.logEnd 1 * ∏ k ∈ Finset.Icc 2 ℓ, g.ratio k) ∧
      (∀ ℓ, 2 ≤ ℓ → (g.t ℓ : ℝ) = (g.t (ℓ - 1) : ℝ) ^ g.ratio ℓ)) :
    (∀ ℓ, 1 ≤ ℓ → g.t 1 + ℓ - 1 ≤ g.t ℓ) ∧ Tendsto g.t atTop atTop := by
  refine nat_ge_add_sub_one_and_tendsto_of_lt_succ fun ℓ hℓ ↦ ?_
  have hlt : Real.log (g.t ℓ) < Real.log (g.t (ℓ + 1)) :=
    hlog.2.2.1 hℓ (by omega : 1 ≤ ℓ + 1) (Nat.lt_succ_self ℓ)
  have hpos : ∀ m, 1 ≤ m → (0 : ℝ) < g.t m := fun m hm ↦ by
    by_contra h
    have h0 : g.t m = 0 := by
      have : (g.t m : ℝ) ≤ 0 := not_lt.mp h
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    have hlogpos : 0 < Real.log (g.t m) := hlog.2.1.trans_le (hlog.1 m hm)
    simp [h0] at hlogpos
  exact_mod_cast (Real.log_lt_log_iff (hpos ℓ hℓ) (hpos (ℓ + 1) (by omega))).mp hlt

/-- **Implication** [INC-P006, Lemma `lem:grid`, (ii) implies (i)]: item (ii), taken here as the
hypothesis `hb` in the form of the frozen statement `Incognita.Statements.P006.grid_batchOf`, gives
item (i), `Incognita.Statements.P006.grid_t_ge`, with the same hypotheses and without using the
fields of `Grid`: at `n = t (ℓ + 1) - 1`, `batchOf n = ℓ + 1` gives `t ℓ ≤ n < t (ℓ + 1)`. -/
lemma grid_t_ge_of_grid_batchOf {K : ℕ} (g : Grid K)
    (hb : (∀ n ℓ, 1 ≤ ℓ → (g.t (ℓ - 1) ≤ n ∧ n < g.t ℓ ↔ g.batchOf n = ℓ)) ∧
      (∀ n, 1 ≤ g.batchOf n ∧ g.t (g.batchOf n - 1) ≤ n ∧ n < g.t (g.batchOf n)) ∧
      (∀ ℓ, 1 ≤ ℓ → g.batchOf (g.t ℓ - 1) = ℓ) ∧
      Monotone g.batchOf ∧
      (∀ n, g.batchOf n = 1 ↔ n < g.t 1)) :
    (∀ ℓ, 1 ≤ ℓ → g.t 1 + ℓ - 1 ≤ g.t ℓ) ∧ Tendsto g.t atTop atTop := by
  refine nat_ge_add_sub_one_and_tendsto_of_lt_succ fun ℓ hℓ ↦ ?_
  have h1 := hb.2.2.1 (ℓ + 1) (by omega)
  have h2 := hb.2.1 (g.t (ℓ + 1) - 1)
  rw [h1, Nat.add_sub_cancel] at h2
  omega

/-- **Implication** [INC-P006, Lemma `lem:counts`(ii) and Lemma `lem:consist-regret`]:
`regret_eq_and_bounds`, taken here as the hypothesis `hreg` in the form of its frozen statement
`Incognita.Statements.P006.regret_eq_and_bounds`, gives `isConsistentAtBatchEnds_iff_regret` with
the same hypotheses (`E ⊆ 𝒫` provides `∀ c, ν c ∈ unitLaws`), without calling LML's
`integral_regret_eq_sum_gap_mul_integral_pullCount`. -/
lemma isConsistentAtBatchEnds_iff_regret_of_regret_eq_and_bounds
    {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    (hreg : ∀ (alg : Algorithm Unit α ℝ) (ν : Kernel α ℝ) [IsMarkovKernel ν],
      (∀ c, ν c ∈ unitLaws) → ∀ t : ℕ,
        let P := trajMeasure alg (Environment.bandit ν)
        let R := ∑ c, gap ν c * ∫ ω, (pullCount IT.action c t ω : ℝ) ∂P
        R = ∫ ω, ∑ s ∈ Finset.range t, gap ν (IT.action s ω) ∂P ∧
          R = t * (⨆ c, ∫ x, x ∂(ν c)) -
            ∫ ω, ∑ s ∈ Finset.range t, ∫ x, x ∂(ν (IT.action s ω)) ∂P ∧
          0 ≤ R ∧ R ≤ t * (⨆ c, gap ν c) ∧ (t : ℝ) * (⨆ c, gap ν c) ≤ t)
    {E : Set (Kernel α ℝ)} (hE : E ⊆ unitBandits α)
    (g : Grid (Fintype.card α)) (alg : Algorithm Unit α ℝ) :
    IsConsistentAtBatchEnds alg g E ↔
      ∀ ν ∈ E, ∀ [IsMarkovKernel ν], ∀ p : ℝ, 0 < p →
        Tendsto (fun ℓ : ℕ ↦ (∫ ω, regret ν IT.action (g.t ℓ) ω
          ∂(trajMeasure alg (Environment.bandit ν))) / (g.t ℓ : ℝ) ^ p) atTop (𝓝 0) := by
  have hEq : ∀ ν ∈ E, ∀ [IsMarkovKernel ν], ∀ ℓ : ℕ,
      ∫ ω, regret ν IT.action (g.t ℓ) ω ∂(trajMeasure alg (Environment.bandit ν)) =
        ∑ c, gap ν c * ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) := by
    intro ν hν _ ℓ
    simp_rw [regret_eq_sum_gap]
    exact (hreg alg ν (hE hν).1 (g.t ℓ)).1.symm
  constructor
  · intro h ν hν _ p hp
    have hc : ∀ c ∈ Finset.univ, Tendsto (fun ℓ : ℕ ↦ gap ν c * ((∫ ω,
        (pullCount IT.action c (g.t ℓ) ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν))) /
          (g.t ℓ : ℝ) ^ p)) atTop (𝓝 0) := by
      intro c _
      rcases (gap_nonneg (ν := ν) (a := c)).eq_or_lt with h0 | hpos
      · simp only [← h0, zero_mul]
        exact tendsto_const_nhds
      · rw [← mul_zero (gap ν c)]
        exact (h ν hν c hpos p hp).const_mul _
    have hsum := tendsto_finsetSum _ hc
    rw [Finset.sum_const_zero] at hsum
    refine hsum.congr fun ℓ ↦ ?_
    rw [hEq ν hν ℓ, Finset.sum_div]
    simp_rw [mul_div_assoc]
  · intro h ν hν _ c hc p hp
    have hlim := (h ν hν p hp).div_const (gap ν c)
    rw [zero_div] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun ℓ ↦ ?_)
      (fun ℓ ↦ ?_)
    · exact div_nonneg (integral_nonneg fun ω ↦ Nat.cast_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · rw [div_right_comm]
      gcongr
      rw [le_div_iff₀ hc, mul_comm, hEq ν hν ℓ]
      exact Finset.single_le_sum
        (f := fun a ↦ gap ν a * ∫ ω, (pullCount IT.action a (g.t ℓ) ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)))
        (fun a _ ↦ mul_nonneg gap_nonneg (integral_nonneg fun ω ↦ Nat.cast_nonneg _))
        (Finset.mem_univ c)

end GridAndCounts

section Mask

variable {α : Type*} [Fintype α] [MeasurableSpace α] {alg : Algorithm Unit α ℝ}

/-- **Implication** [INC-P006, Lemma `lem:mask` and Theorem `thm:main`(ii), first claim]:
`lem:mask`, taken here as the hypothesis `hmask` in the form of the frozen statement
`Incognita.Statements.P006.seesRewardsUpTo_iff_mask` (for the learner `alg`), gives
`Incognita.Statements.P006.isBatched_of_isFiner` with hypotheses no stronger (neither `K ≥ 2` nor
`MeasurableSingletonClass α` is used): with `r' = t'_{b'(n)-1} ≤ r = t_{b(n)-1}` (`g` finer than
`g'`), `mask_{r'} ∘ mask_r = mask_{r'}`, so
`π_n(h) = π_n(mask_{r'} h) = π_n(mask_{r'}(mask_r h)) = π_n(mask_r h)`. -/
lemma isBatched_of_isFiner_of_seesRewardsUpTo_iff_mask
    (hmask : (∀ n r : ℕ,
      Measurable (fun (h : Hist Unit α ℝ n) (i : Fin n) ↦
          if (i : ℕ) < r then h i else ((), (h i).action, (0 : ℝ))) ∧
        (SeesRewardsUpTo alg n r ↔
          ∀ h : Hist Unit α ℝ n, alg.policy n (h, ()) =
            alg.policy n
              (fun i : Fin n ↦ if (i : ℕ) < r then h i else ((), (h i).action, 0), ()))) ∧
      ∀ g : Grid (Fintype.card α),
        (IsBatched alg g ↔
          ∀ (n : ℕ) (h : Hist Unit α ℝ n), alg.policy n (h, ()) =
            alg.policy n (fun i : Fin n ↦
              if (i : ℕ) < g.t (g.batchOf n - 1) then h i else ((), (h i).action, 0), ())))
    {g g' : Grid (Fintype.card α)} (hgg' : g.IsFiner g') (halg : IsBatched alg g') :
    IsBatched alg g := by
  rw [hmask.2 g]
  intro n h
  have hr := Grid.t_batchOf_sub_one_le_of_isFiner hgg' n
  have H := (hmask.2 g').1 halg n
  rw [H h, H (fun i : Fin n ↦
    if (i : ℕ) < g.t (g.batchOf n - 1) then h i else ((), (h i).action, 0))]
  congr 2
  funext i
  by_cases hi : (i : ℕ) < g'.t (g'.batchOf n - 1)
  · simp [hi, hi.trans_le hr]
  · simp only [hi, ite_false]
    split_ifs <;> rfl

/-- **Implication** [INC-P006, Lemmas `lem:grid`(ii) and `lem:mask`, and Theorem `thm:main`(iii),
first claim]: `lem:grid`(ii) on `𝖲_s` and `lem:mask`, taken here as the hypotheses `hb` and `hmask`
in the form of the frozen statements `Incognita.Statements.P006.grid_batchOf` (at the grid `𝖲_s`)
and `Incognita.Statements.P006.seesRewardsUpTo_iff_mask` (for the learner `alg`), give
`Incognita.Statements.P006.isBatched_sequential_iff` with hypotheses no stronger (`K ≥ 2` is not
used): by (ii), `b(n) = 1` for `n < t_1 = s` and `b(n) = n - s + 2`, so `t_{b(n)-1} = n`, for
`n ≥ s`; and by `lem:mask` at `r = n` (`mask_n` is the identity on `ℋ_n`), every policy sees the
rewards of its own history. Only the ends `t_ℓ = s + ℓ - 1` of `𝖲_s` are used. -/
lemma isBatched_sequential_iff_of_grid_batchOf_of_mask {s : ℕ}
    (hs : max 2 (Fintype.card α) ≤ s)
    (hb : (∀ n ℓ, 1 ≤ ℓ → ((Grid.sequential s hs).t (ℓ - 1) ≤ n ∧ n < (Grid.sequential s hs).t ℓ ↔
        (Grid.sequential s hs).batchOf n = ℓ)) ∧
      (∀ n, 1 ≤ (Grid.sequential s hs).batchOf n ∧
        (Grid.sequential s hs).t ((Grid.sequential s hs).batchOf n - 1) ≤ n ∧
        n < (Grid.sequential s hs).t ((Grid.sequential s hs).batchOf n)) ∧
      (∀ ℓ, 1 ≤ ℓ → (Grid.sequential s hs).batchOf ((Grid.sequential s hs).t ℓ - 1) = ℓ) ∧
      Monotone (Grid.sequential s hs).batchOf ∧
      (∀ n, (Grid.sequential s hs).batchOf n = 1 ↔ n < (Grid.sequential s hs).t 1))
    (hmask : (∀ n r : ℕ,
      Measurable (fun (h : Hist Unit α ℝ n) (i : Fin n) ↦
          if (i : ℕ) < r then h i else ((), (h i).action, (0 : ℝ))) ∧
        (SeesRewardsUpTo alg n r ↔
          ∀ h : Hist Unit α ℝ n, alg.policy n (h, ()) =
            alg.policy n
              (fun i : Fin n ↦ if (i : ℕ) < r then h i else ((), (h i).action, 0), ()))) ∧
      ∀ g : Grid (Fintype.card α),
        (IsBatched alg g ↔
          ∀ (n : ℕ) (h : Hist Unit α ℝ n), alg.policy n (h, ()) =
            alg.policy n (fun i : Fin n ↦
              if (i : ℕ) < g.t (g.batchOf n - 1) then h i else ((), (h i).action, 0), ()))) :
    IsBatched alg (Grid.sequential s hs) ↔ ∀ n < s, SeesRewardsUpTo alg n 0 := by
  have hself : ∀ n, SeesRewardsUpTo alg n n := fun n ↦ (hmask.1 n n).2.2 fun h ↦ by
    congr 2
    funext i
    simp [i.isLt]
  have ht1 : (Grid.sequential s hs).t 1 = s := by simp
  have hb1 : ∀ n < s, (Grid.sequential s hs).batchOf n = 1 := fun n hn ↦
    (hb.2.2.2.2 n).2 (by rw [ht1]; exact hn)
  have hbn : ∀ n, s ≤ n →
      (Grid.sequential s hs).t ((Grid.sequential s hs).batchOf n - 1) = n := by
    intro n hn
    have h := (hb.1 n (n - s + 2) (by omega)).1
      ⟨by rw [Grid.sequential_t (by omega)]; omega, by rw [Grid.sequential_t (by omega)]; omega⟩
    rw [h, Grid.sequential_t (by omega)]
    omega
  constructor
  · intro h n hn
    have := h n
    rwa [hb1 n hn, Nat.sub_self, Grid.t_zero] at this
  · intro h n
    rcases lt_or_ge n s with hn | hn
    · rw [hb1 n hn, Nat.sub_self, Grid.t_zero]
      exact h n hn
    · rw [hbn n hn]
      exact hself n

end Mask

end Relations

end Incognita.BatchedBandits
