/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.UCB
public import LeanMachineLearning.SequentialLearning.Deterministic

/-! # Classes of learners: `γ`-consistency, the classes of [GMS19] and [SA11], families

The classes of learners of [INC-P007, Definitions `def:consistent`, `def:smarter`, `def:pairwise`,
`def:monotonic`, `def:tails` and `def:family`] that the library did not have yet, and the learner
`π^sw` of [INC-P007, Lemma `lem:gms-classes`], with the conventions of the roadmap
StochasticBandits: a learner is an LML `Algorithm Unit α ℝ`, its run on `ν` is
`trajMeasure alg (Environment.bandit ν)`, rounds are numbered from `0`, `N_a(T)` is LML's
`pullCount IT.action a T` (pulls of `a` in the rounds `0, …, T - 1`), the pseudo-regret `R̂_T` is
LML's `regret ν IT.action T` and the regret is its integral. As in `IsConsistent`,
`IsUniformlyFastConvergent` and `IsUniformlySuperFastConvergent`, a class is a set
`E : Set (Kernel α ℝ)` and every property quantifies over the Markov kernels of `E`.

A horizon-dependent learner `(π^T)_{T ≥ 1}` is `π : ℕ → Algorithm Unit α ℝ`, `π T` being used at
the horizon `T` (`π 0` is never used); its family versions replace, at each horizon `T`, the run
of `alg` by the run of `π T` ([INC-P007, Definition `def:family`]).

## Main definitions

* `IsAlphaConsistent γ alg E`: `γ`-consistency, `R_T / T^p → 0` for every `p > γ`
  (consistency is `γ = 0`: `isAlphaConsistent_zero_iff`).
* `IsSmarterThanUniform alg E`: `E[N_a(T)] ≥ T / K` for every optimal arm and every `T ≥ 1`.
* `IsPairwiseSymmetricOptimal alg E`: two optimal arms with the same law have exchangeable
  counts.
* `IsMonotonic alg E`: the optimal arms are pulled at least as often, in total, when the other arms
  get worse.
* `HasUpperTailedPullCount f alg E`, `HasUpperTailedRegret f alg E`: the tail classes of [SA11].
* `switchAlgorithm b c`: the learner `π^sw`, which pulls `b` at round `0`, then `b` if `X_0 ≤ 1/2`
  and `c` otherwise.
* The family versions `IsAlphaConsistentFamily`, `IsUniformlyFastConvergentFamily`,
  `IsUniformlySuperFastConvergentFamily`, `IsSmarterThanUniformFamily`,
  `IsPairwiseSymmetricOptimalFamily`, `IsMonotonicFamily`, `HasUpperTailedPullCountFamily` and
  `HasUpperTailedRegretFamily`.

## Main statements (the checks of AGENTS.md §6.4)

* `isAlphaConsistent_zero_iff` (known case: `0`-consistency is LMLExplore's `IsConsistent`).
* `not_isSmarterThanUniform_const` (exclusion: the learner that always pulls `b`, on a class with
  an instance where `b` is suboptimal).
* `not_isPairwiseSymmetricOptimal_const` (exclusion: the learner that always pulls `b`, on a class
  with an instance where `b` and another arm with the same law are optimal).
* `isMonotonic_const` (witness: the learner that always pulls `c`, on every class).
* `hasUpperTailedPullCount_one`, `hasUpperTailedRegret_one` (witnesses: every learner, for the
  constant function `f = 1`).
* `isAlphaConsistentFamily_const_iff`, …, `hasUpperTailedRegretFamily_const_iff` (known cases: the
  constant family `(alg)_{T ≥ 1}` has a family property if and only if `alg` has the property).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits

open scoped Topology

namespace Incognita.StochasticBandits

variable {α : Type*} [DecidableEq α] [MeasurableSpace α]

/-! ### Anytime learners -/

omit [DecidableEq α] in
/-- A learner is **`γ`-consistent** on a class `E` [INC-P007, Definition `def:consistent`; SAE13,
Definition 5, where it is called `α`-consistency] if, for every Markov kernel `ν ∈ E` and every
`p > γ`, `R_T(π, ν) / T^p → 0` as `T → ∞`, where `R_T` is the expected pseudo-regret. The paper
takes `γ ∈ [0, 1)`; the definition is stated for every real `γ`. Consistency is the case `γ = 0`,
LMLExplore's `IsConsistent` (`isAlphaConsistent_zero_iff`). -/
def IsAlphaConsistent (γ : ℝ) (alg : Algorithm Unit α ℝ) (E : Set (Kernel α ℝ)) : Prop :=
  ∀ ν ∈ E, ∀ [IsMarkovKernel ν], ∀ p : ℝ, γ < p →
    Tendsto (fun T : ℕ ↦ (∫ ω, regret ν IT.action T ω ∂(trajMeasure alg (Environment.bandit ν))) /
      (T : ℝ) ^ p) atTop (𝓝 0)

omit [DecidableEq α] in
/-- **Known case**: `0`-consistency is consistency [LS, Definition 16.1], LMLExplore's
`IsConsistent`. -/
lemma isAlphaConsistent_zero_iff {alg : Algorithm Unit α ℝ} {E : Set (Kernel α ℝ)} :
    IsAlphaConsistent 0 alg E ↔ LMLExplore.Bandits.IsConsistent alg E :=
  (LMLExplore.Bandits.isConsistent_def alg E).symm

/-- A learner is **smarter than the uniform learner** on a class `E` [INC-P007, Definition
`def:smarter`; GMS19, Definition 2] if, for every Markov kernel `ν ∈ E`, every optimal arm `a`
(`Δ_a = 0`) and every horizon `T ≥ 1`, `E[N_a(T)] ≥ T / K`, where `K = Fintype.card α`. -/
def IsSmarterThanUniform [Fintype α] (alg : Algorithm Unit α ℝ) (E : Set (Kernel α ℝ)) : Prop :=
  ∀ ν ∈ E, ∀ [IsMarkovKernel ν], ∀ a, gap ν a = 0 → ∀ T : ℕ, 1 ≤ T →
    (T : ℝ) / Fintype.card α ≤
      ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν))

/-- **Exclusion** [INC-P007, Lemma `lem:constant`]: on a class that contains an instance where `b`
is suboptimal, the learner that always pulls `b` is not smarter than the uniform learner: an
optimal arm `a ≠ b` has `E[N_a(1)] = 0 < 1 / K`. -/
lemma not_isSmarterThanUniform_const [Fintype α] [MeasurableSingletonClass α]
    {E : Set (Kernel α ℝ)} {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ E) {b : α}
    (hb : 0 < gap ν b) :
    ¬ IsSmarterThanUniform (Algorithm.const (Measure.dirac b)) E := by
  intro h
  have : Nonempty α := ⟨b⟩
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite (f := fun i ↦ (ν i)[id])
  have hgap : gap ν a = 0 := by rw [gap, ← ha, sub_self]
  have hab : a ≠ b := by rintro rfl; exact hb.ne' hgap
  have h1 := h ν hν a hgap 1 le_rfl
  rw [integral_pullCount_const_of_ne hab] at h1
  have : (0 : ℝ) < (1 : ℕ) / Fintype.card α := by
    rw [Nat.cast_one]; exact one_div_pos.mpr (by exact_mod_cast Fintype.card_pos)
  linarith

/-- A learner is **pairwise symmetric for optimal arms** on a class `E` [INC-P007, Definition
`def:pairwise`; GMS19, Definition 3] if, for every Markov kernel `ν ∈ E`, every pair of optimal
arms `a, a'` with `ν_a = ν_{a'}` and every horizon `T ≥ 1`, the pairs `(N_a(T), N_{a'}(T))` and
`(N_{a'}(T), N_a(T))` have the same law under the run (the images of `trajMeasure` are equal).
The definition does not assume `[MeasurableSingletonClass α]` (without it, `pullCount` need not be
measurable and `Measure.map` gives `0` on both sides, making the property hold trivially);
following the roadmap's Lean conventions, every statement using it carries
`[MeasurableSingletonClass α]`. -/
def IsPairwiseSymmetricOptimal (alg : Algorithm Unit α ℝ) (E : Set (Kernel α ℝ)) : Prop :=
  ∀ ν ∈ E, ∀ [IsMarkovKernel ν], ∀ a a', gap ν a = 0 → gap ν a' = 0 → ν a = ν a' →
    ∀ T : ℕ, 1 ≤ T →
      (trajMeasure alg (Environment.bandit ν)).map
          (fun ω ↦ (pullCount IT.action a T ω, pullCount IT.action a' T ω)) =
        (trajMeasure alg (Environment.bandit ν)).map
          (fun ω ↦ (pullCount IT.action a' T ω, pullCount IT.action a T ω))

/-- **Exclusion** [INC-P007, Lemma `lem:gms-classes`(ii)]: on a class that contains an instance in
which `b` and another arm `a` are optimal with `ν_a = ν_b`, the learner that always pulls `b` is not
pairwise symmetric for optimal arms: almost surely `(N_a(1), N_b(1)) = (0, 1)`. -/
lemma not_isPairwiseSymmetricOptimal_const [MeasurableSingletonClass α] {E : Set (Kernel α ℝ)}
    {ν : Kernel α ℝ} [IsMarkovKernel ν] (hν : ν ∈ E) {a b : α} (hab : a ≠ b) (ha : gap ν a = 0)
    (hb : gap ν b = 0) (hlaw : ν a = ν b) :
    ¬ IsPairwiseSymmetricOptimal (Algorithm.const (Measure.dirac b)) E := by
  intro h
  have key := h ν hν a b ha hb hlaw 1 le_rfl
  have h1 : (fun ω ↦ (pullCount IT.action a 1 ω, pullCount IT.action b 1 ω)) =ᵐ[trajMeasure
      (Algorithm.const (Measure.dirac b)) (Environment.bandit ν)] fun _ ↦ ((0 : ℕ), (1 : ℕ)) := by
    filter_upwards [BatchedBandits.ae_forall_action_eq_const b ν] with ω hω
    simp [pullCount, hω, hab.symm]
  have h2 : (fun ω ↦ (pullCount IT.action b 1 ω, pullCount IT.action a 1 ω)) =ᵐ[trajMeasure
      (Algorithm.const (Measure.dirac b)) (Environment.bandit ν)] fun _ ↦ ((1 : ℕ), (0 : ℕ)) := by
    filter_upwards [BatchedBandits.ae_forall_action_eq_const b ν] with ω hω
    simp [pullCount, hω, hab.symm]
  rw [Measure.map_congr h1, Measure.map_congr h2, Measure.map_const, Measure.map_const] at key
  have := congrArg (fun m : Measure (ℕ × ℕ) ↦ m {((0 : ℕ), (1 : ℕ))}) key
  simp at this

/-- A learner is **monotonic** on a class `E` [INC-P007, Definition `def:monotonic`; GMS19,
Definition 4, with the inequality required for every `T ≥ 1`] if, for all Markov kernels
`ν, ν' ∈ E` with `ν' ≼ ν` (the optimal arms of `ν` keep their laws in `ν'`, and every other arm has
a mean in `ν'` at most its mean in `ν`) and every horizon `T ≥ 1`,
`∑_{a ∈ 𝒜⋆(ν')} E_{ν'}[N_a(T)] ≥ ∑_{a ∈ 𝒜⋆(ν)} E_ν[N_a(T)]`, where `𝒜⋆(ν) = {a : Δ_a = 0}`. -/
def IsMonotonic [Fintype α] (alg : Algorithm Unit α ℝ) (E : Set (Kernel α ℝ)) : Prop :=
  ∀ ν ∈ E, ∀ ν' ∈ E, ∀ [IsMarkovKernel ν] [IsMarkovKernel ν'],
    (∀ a, gap ν a = 0 → ν' a = ν a) → (∀ a, 0 < gap ν a → (ν' a)[id] ≤ (ν a)[id]) →
    ∀ T : ℕ, 1 ≤ T →
      ∑ a ∈ Finset.univ.filter (fun a ↦ gap ν a = 0),
          ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) ≤
        ∑ a ∈ Finset.univ.filter (fun a ↦ gap ν' a = 0),
          ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν'))

/-- **Witness**: the learner that always pulls `c` is monotonic on every class. If `c` is optimal
in `ν` and `ν' ≼ ν`, then `c` keeps its law and no arm of `ν'` has a mean above the best mean of
`ν`, so `c` is optimal in `ν'`; the two sums are then `T` (or the left one is `0`). -/
lemma isMonotonic_const [Fintype α] [MeasurableSingletonClass α] (c : α) (E : Set (Kernel α ℝ)) :
    IsMonotonic (Algorithm.const (Measure.dirac c)) E := by
  intro ν _ ν' _ _ _ hopt hsub T _
  have hterm : ∀ (μ : Kernel α ℝ) [IsMarkovKernel μ] (a : α),
      ∫ ω, (pullCount IT.action a T ω : ℝ)
        ∂(trajMeasure (Algorithm.const (Measure.dirac c)) (Environment.bandit μ)) =
        if c = a then (T : ℝ) else 0 := by
    intro μ _ a
    split_ifs with h
    · subst h; exact integral_pullCount_const_self _ μ T
    · exact integral_pullCount_const_of_ne (Ne.symm h) μ T
  have himp : gap ν c = 0 → gap ν' c = 0 := by
    intro hc
    have hle : ∀ i, (ν' i)[id] ≤ ⨆ j, (ν j)[id] := by
      intro i
      have hi : (ν i)[id] ≤ ⨆ j, (ν j)[id] :=
        le_ciSup (f := fun j ↦ (ν j)[id]) (Set.finite_range _).bddAbove i
      rcases (gap_nonneg (ν := ν) (a := i)).eq_or_lt with h0 | h0
      · rw [hopt i h0.symm]; exact hi
      · exact (hsub i h0).trans hi
    have : Nonempty α := ⟨c⟩
    refine le_antisymm ?_ gap_nonneg
    rw [gap, hopt c hc, sub_nonpos]
    calc (⨆ i, (ν' i)[id]) ≤ ⨆ j, (ν j)[id] := ciSup_le hle
      _ = (ν c)[id] := by rw [gap, sub_eq_zero] at hc; exact hc
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hc : gap ν c = 0
  · simp [hc, himp hc]
  · simp only [hc, ite_false]
    split_ifs <;> positivity

/-- A learner has **`f`-upper tailed counts** on a class `E` [INC-P007, Definition `def:tails`;
SA11, Definition 1] if there are `C, C̃ > 0` such that, for every Markov kernel `ν ∈ E` with a
unique optimal arm (`∃! a, Δ_a = 0`), every suboptimal arm `a` and every `n ≥ 2`,
`P(N_a(n) ≥ C log n / Δ_a²) ≤ C̃ / f(n)`. The paper takes `f : {2, 3, …} → (0, ∞)`; here
`f : ℕ → ℝ`, of which only the values at `n ≥ 2` matter. The probability is the measure of the
event under `trajMeasure`, in `ℝ≥0∞`, and the bound is `ENNReal.ofReal (C̃ / f n)`. For
`f n ≤ 0`, `ENNReal.ofReal (C' / f n) = 0`, so statements using this definition assume positivity
`∀ n, 2 ≤ n → 0 < f n`. -/
def HasUpperTailedPullCount (f : ℕ → ℝ) (alg : Algorithm Unit α ℝ) (E : Set (Kernel α ℝ)) :
    Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧
    ∀ ν ∈ E, ∀ [IsMarkovKernel ν], (∃! a, gap ν a = 0) → ∀ a, 0 < gap ν a → ∀ n : ℕ, 2 ≤ n →
      trajMeasure alg (Environment.bandit ν)
          {ω | C * Real.log n / gap ν a ^ 2 ≤ (pullCount IT.action a n ω : ℝ)} ≤
        ENNReal.ofReal (C' / f n)

omit [DecidableEq α] in
/-- A learner has **`f`-upper tailed pseudo-regret** on a class `E` [INC-P007, Definition
`def:tails`; SA11, Definition 1, with the pseudo-regret] if there are `C, C̃ > 0` such that, for
every Markov kernel `ν ∈ E` with a unique optimal arm and every `n ≥ 2`,
`P(R̂_n ≥ C log n / Δ_min) ≤ C̃ / f(n)`, where `R̂_n` is LML's `regret ν IT.action n` and
`Δ_min = min_{a ≠ a⋆} Δ_a` is the infimum of the gaps of the suboptimal arms (the arms
`a ≠ a⋆`, under a unique optimal arm `a⋆`). Conventions as in `HasUpperTailedPullCount`
(statements assume `∀ n, 2 ≤ n → 0 < f n`). Without `[Nontrivial α]`, a one-arm instance has an
empty suboptimal subtype, `⨅ = 0`, threshold `0`, and the event is the whole space; matching the
paper's `K ≥ 2`, statements using this definition carry `[Nontrivial α]`. -/
def HasUpperTailedRegret (f : ℕ → ℝ) (alg : Algorithm Unit α ℝ) (E : Set (Kernel α ℝ)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧
    ∀ ν ∈ E, ∀ [IsMarkovKernel ν], (∃! a, gap ν a = 0) → ∀ n : ℕ, 2 ≤ n →
      trajMeasure alg (Environment.bandit ν)
          {ω | C * Real.log n / (⨅ a : {a : α // 0 < gap ν a}, gap ν a) ≤
            regret ν IT.action n ω} ≤
        ENNReal.ofReal (C' / f n)

/-- **Witness**: every learner has `1`-upper tailed counts on every class, with `C = C̃ = 1` (a
probability is at most `1`). -/
lemma hasUpperTailedPullCount_one (alg : Algorithm Unit α ℝ) (E : Set (Kernel α ℝ)) :
    HasUpperTailedPullCount (fun _ ↦ 1) alg E :=
  ⟨1, one_pos, 1, one_pos, fun ν _ _ _ _ _ _ _ ↦ by
    rw [div_one, ENNReal.ofReal_one]; exact prob_le_one⟩

omit [DecidableEq α] in
/-- **Witness**: every learner has `1`-upper tailed pseudo-regret on every class, with
`C = C̃ = 1`. -/
lemma hasUpperTailedRegret_one (alg : Algorithm Unit α ℝ) (E : Set (Kernel α ℝ)) :
    HasUpperTailedRegret (fun _ ↦ 1) alg E :=
  ⟨1, one_pos, 1, one_pos, fun ν _ _ _ _ _ ↦ by
    rw [div_one, ENNReal.ofReal_one]; exact prob_le_one⟩

omit [DecidableEq α] in
/-- The learner **`π^sw`** of [INC-P007, Lemma `lem:gms-classes`]: it pulls `b` at round `0`, and
at every round `t ≥ 1` it pulls `b` if the reward `X_0` of round `0` is at most `1/2`, and `c`
otherwise. -/
noncomputable def switchAlgorithm (b c : α) : Algorithm Unit α ℝ :=
  Algorithm.deterministic
    (fun n x ↦ if h : 0 < n then (if (x.1 ⟨0, h⟩).2.2 ≤ 1 / 2 then b else c) else b)
    fun n ↦ by
      by_cases h : 0 < n
      · simp only [h, ↓reduceDIte]
        exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
          measurable_const
      · simp only [h, ↓reduceDIte]
        exact measurable_const

/-! ### Horizon-dependent learners -/

omit [DecidableEq α] in
/-- A horizon-dependent learner `π = (π^T)_{T ≥ 1}` is **`γ`-consistent** on `E` [INC-P007,
Definitions `def:consistent` and `def:family`] if, for every Markov kernel `ν ∈ E` and every
`p > γ`, `R_T(π^T, ν) / T^p → 0`. A consistent horizon-dependent learner is the case `γ = 0`. -/
def IsAlphaConsistentFamily (γ : ℝ) (π : ℕ → Algorithm Unit α ℝ) (E : Set (Kernel α ℝ)) : Prop :=
  ∀ ν ∈ E, ∀ [IsMarkovKernel ν], ∀ p : ℝ, γ < p →
    Tendsto (fun T : ℕ ↦
      (∫ ω, regret ν IT.action T ω ∂(trajMeasure (π T) (Environment.bandit ν))) / (T : ℝ) ^ p)
      atTop (𝓝 0)

/-- The family version of `IsUniformlyFastConvergent` [INC-P007, Definition `def:family`]: for
every Markov kernel `ν ∈ E`, every suboptimal arm `a` and every `p ∈ (0, 1]`,
`E_{π^T, ν}[N_a(T)] / T^p → 0`. -/
def IsUniformlyFastConvergentFamily (π : ℕ → Algorithm Unit α ℝ) (E : Set (Kernel α ℝ)) :
    Prop :=
  ∀ ν ∈ E, ∀ [IsMarkovKernel ν], ∀ a, 0 < gap ν a → ∀ p : ℝ, 0 < p → p ≤ 1 →
    Tendsto (fun T : ℕ ↦ (∫ ω, (pullCount IT.action a T ω : ℝ)
      ∂(trajMeasure (π T) (Environment.bandit ν))) / (T : ℝ) ^ p) atTop (𝓝 0)

/-- The family version of `IsUniformlySuperFastConvergent` [INC-P007, Definition `def:family`]:
for every Markov kernel `ν ∈ E`, every suboptimal arm `a` and every `T ≥ 2`,
`E_{π^T, ν}[N_a(T)] ≤ C log T / Δ_a²`. -/
def IsUniformlySuperFastConvergentFamily (π : ℕ → Algorithm Unit α ℝ) (E : Set (Kernel α ℝ))
    (C : ℝ) : Prop :=
  ∀ ν ∈ E, ∀ [IsMarkovKernel ν], ∀ a, 0 < gap ν a → ∀ T : ℕ, 2 ≤ T →
    ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure (π T) (Environment.bandit ν)) ≤
      C * Real.log T / gap ν a ^ 2

/-- The family version of `IsSmarterThanUniform` [INC-P007, Definition `def:family`]: for every
Markov kernel `ν ∈ E`, every optimal arm `a` and every `T ≥ 1`, `E_{π^T, ν}[N_a(T)] ≥ T / K`. -/
def IsSmarterThanUniformFamily [Fintype α] (π : ℕ → Algorithm Unit α ℝ)
    (E : Set (Kernel α ℝ)) : Prop :=
  ∀ ν ∈ E, ∀ [IsMarkovKernel ν], ∀ a, gap ν a = 0 → ∀ T : ℕ, 1 ≤ T →
    (T : ℝ) / Fintype.card α ≤
      ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure (π T) (Environment.bandit ν))

/-- The family version of `IsPairwiseSymmetricOptimal` [INC-P007, Definition `def:family`]: at
every horizon `T ≥ 1`, the law of `(N_a(T), N_{a'}(T))` is taken under the run of `π^T`.
Conventions as in `IsPairwiseSymmetricOptimal` (statements carry `[MeasurableSingletonClass α]`).
-/
def IsPairwiseSymmetricOptimalFamily (π : ℕ → Algorithm Unit α ℝ) (E : Set (Kernel α ℝ)) :
    Prop :=
  ∀ ν ∈ E, ∀ [IsMarkovKernel ν], ∀ a a', gap ν a = 0 → gap ν a' = 0 → ν a = ν a' →
    ∀ T : ℕ, 1 ≤ T →
      (trajMeasure (π T) (Environment.bandit ν)).map
          (fun ω ↦ (pullCount IT.action a T ω, pullCount IT.action a' T ω)) =
        (trajMeasure (π T) (Environment.bandit ν)).map
          (fun ω ↦ (pullCount IT.action a' T ω, pullCount IT.action a T ω))

/-- The family version of `IsMonotonic` [INC-P007, Definition `def:family`]: at every horizon
`T ≥ 1`, both expectations are taken under the runs of `π^T`. -/
def IsMonotonicFamily [Fintype α] (π : ℕ → Algorithm Unit α ℝ) (E : Set (Kernel α ℝ)) : Prop :=
  ∀ ν ∈ E, ∀ ν' ∈ E, ∀ [IsMarkovKernel ν] [IsMarkovKernel ν'],
    (∀ a, gap ν a = 0 → ν' a = ν a) → (∀ a, 0 < gap ν a → (ν' a)[id] ≤ (ν a)[id]) →
    ∀ T : ℕ, 1 ≤ T →
      ∑ a ∈ Finset.univ.filter (fun a ↦ gap ν a = 0),
          ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure (π T) (Environment.bandit ν)) ≤
        ∑ a ∈ Finset.univ.filter (fun a ↦ gap ν' a = 0),
          ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure (π T) (Environment.bandit ν'))

/-- The family version of `HasUpperTailedPullCount` [INC-P007, Definition `def:family`]: at
every `n ≥ 2`, the probability is taken under the run of `π^n`. Conventions as in
`HasUpperTailedPullCount` (statements assume `∀ n, 2 ≤ n → 0 < f n`). -/
def HasUpperTailedPullCountFamily (f : ℕ → ℝ) (π : ℕ → Algorithm Unit α ℝ)
    (E : Set (Kernel α ℝ)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧
    ∀ ν ∈ E, ∀ [IsMarkovKernel ν], (∃! a, gap ν a = 0) → ∀ a, 0 < gap ν a → ∀ n : ℕ, 2 ≤ n →
      trajMeasure (π n) (Environment.bandit ν)
          {ω | C * Real.log n / gap ν a ^ 2 ≤ (pullCount IT.action a n ω : ℝ)} ≤
        ENNReal.ofReal (C' / f n)

omit [DecidableEq α] in
/-- The family version of `HasUpperTailedRegret` [INC-P007, Definition `def:family`]: at every
`n ≥ 2`, the probability is taken under the run of `π^n`. Conventions as in `HasUpperTailedRegret`
(statements assume `∀ n, 2 ≤ n → 0 < f n` and `[Nontrivial α]`). -/
def HasUpperTailedRegretFamily (f : ℕ → ℝ) (π : ℕ → Algorithm Unit α ℝ)
    (E : Set (Kernel α ℝ)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧
    ∀ ν ∈ E, ∀ [IsMarkovKernel ν], (∃! a, gap ν a = 0) → ∀ n : ℕ, 2 ≤ n →
      trajMeasure (π n) (Environment.bandit ν)
          {ω | C * Real.log n / (⨅ a : {a : α // 0 < gap ν a}, gap ν a) ≤
            regret ν IT.action n ω} ≤
        ENNReal.ofReal (C' / f n)

/-! ### Constant families (known cases) -/

section Const

variable {alg : Algorithm Unit α ℝ} {E : Set (Kernel α ℝ)}

omit [DecidableEq α] in
/-- **Known case**: the constant family `(alg)_{T ≥ 1}` is `γ`-consistent if and only if `alg`
is. -/
lemma isAlphaConsistentFamily_const_iff {γ : ℝ} :
    IsAlphaConsistentFamily γ (fun _ ↦ alg) E ↔ IsAlphaConsistent γ alg E :=
  Iff.rfl

/-- **Known case**: the constant family is uniformly fast convergent if and only if `alg` is. -/
lemma isUniformlyFastConvergentFamily_const_iff :
    IsUniformlyFastConvergentFamily (fun _ ↦ alg) E ↔ IsUniformlyFastConvergent alg E :=
  Iff.rfl

/-- **Known case**: the constant family is uniformly super-fast convergent with the constant `C`
if and only if `alg` is. -/
lemma isUniformlySuperFastConvergentFamily_const_iff {C : ℝ} :
    IsUniformlySuperFastConvergentFamily (fun _ ↦ alg) E C ↔
      IsUniformlySuperFastConvergent alg E C :=
  Iff.rfl

/-- **Known case**: the constant family is smarter than the uniform learner if and only if `alg`
is. -/
lemma isSmarterThanUniformFamily_const_iff [Fintype α] :
    IsSmarterThanUniformFamily (fun _ ↦ alg) E ↔ IsSmarterThanUniform alg E :=
  Iff.rfl

/-- **Known case**: the constant family is pairwise symmetric for optimal arms if and only if
`alg` is. -/
lemma isPairwiseSymmetricOptimalFamily_const_iff :
    IsPairwiseSymmetricOptimalFamily (fun _ ↦ alg) E ↔ IsPairwiseSymmetricOptimal alg E :=
  Iff.rfl

/-- **Known case**: the constant family is monotonic if and only if `alg` is. -/
lemma isMonotonicFamily_const_iff [Fintype α] :
    IsMonotonicFamily (fun _ ↦ alg) E ↔ IsMonotonic alg E :=
  Iff.rfl

/-- **Known case**: the constant family has `f`-upper tailed counts if and only if `alg` has. -/
lemma hasUpperTailedPullCountFamily_const_iff {f : ℕ → ℝ} :
    HasUpperTailedPullCountFamily f (fun _ ↦ alg) E ↔ HasUpperTailedPullCount f alg E :=
  Iff.rfl

omit [DecidableEq α] in
/-- **Known case**: the constant family has `f`-upper tailed pseudo-regret if and only if `alg`
has. -/
lemma hasUpperTailedRegretFamily_const_iff {f : ℕ → ℝ} :
    HasUpperTailedRegretFamily f (fun _ ↦ alg) E ↔ HasUpperTailedRegret f alg E :=
  Iff.rfl

end Const

end Incognita.StochasticBandits
