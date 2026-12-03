/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HY
public import LMLExplore.Data.Finset.RoundRobin
public import LeanMachineLearning.SequentialLearning.SumRewards

/-! # The example learners `RR`, `FL^g` and `UCB`

Three deterministic learners of [INC-P006, Definition `def:exlearners`], for arms enumerated as
`c_1, …, c_K` by an equivalence `e : Fin K ≃ α` (`c_i = e (i - 1)`). The learners `Const_c`,
`React` and `Par^{(k),g}` of the same definition are LML's `Algorithm.const (Measure.dirac c)`,
`reactAlg` and `parityAlg` (`Incognita.BatchedBandits.Batched`).

**Rounds are numbered from `0`**: the paper's round `t` is the round `n = t - 1`, whose policy sees
the history `h` of the rounds `0, …, n - 1` (the paper's `a_s, y_s` for `s ≤ t - 1`).

## Main definitions

* `Incognita.BatchedBandits.firstArgmax e f`: the first arm, in the order `c_1, …, c_K`, at which
  `f : α → ℝ` is maximal (the tie rule of the paper): Mathlib's `List.argmax f (List.ofFn e)`.
* `Incognita.BatchedBandits.roundRobinAlg e` (`RR`): pulls `c_i`, `i = (n mod K) + 1`, at the
  round `n`.
* `Incognita.BatchedBandits.frozenLeaderAlg e g` (`FL^g`): plays as `RR` in the first batch, then,
  during batch `ℓ + 1`, the first maximiser of the empirical means frozen at the end `t ℓ`.
* `Incognita.BatchedBandits.ucbAlg e` (`UCB`, the policy UCB1 of [ACF02]): pulls `c_{n+1}` at the
  rounds `n < K`, then the first maximiser of `ȳ_c + √(2 log n / max(n_c, 1))`.

## Main statements

* `measurable_firstArgmax`: an arm chosen as `firstArgmax` of measurable scores is measurable.
* `firstArgmax_spec`, `firstArgmax_eq_of_lt`: `firstArgmax e f` maximises `f`, and it is the
  unique maximiser when the maximum is strict.
* `apply_firstArgmax_eq_apply_argmax`, `firstArgmax_eq_argmax_of_lt`: `firstArgmax e f` and LML's
  `argmax f` have the same value, and are equal when the maximiser is unique.
* `roundRobinOn_univ_eq_roundRobinArm`: for the enumeration `Finset.univ.equivFin`, `RR` is
  LMLExplore's `Finset.roundRobinOn Finset.univ`.
* `frozenLeaderArm_eq_leader`: after the first batch, `FL^g` pulls P000's `HY.leader 0` at the
  cutoff `t ℓ` when the frozen means have a unique maximiser.
* `roundRobinAlg_policy`, `frozenLeaderAlg_policy`, `ucbAlg_policy`: the policies, as Dirac masses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

namespace Incognita.BatchedBandits

variable {α : Type*} {K : ℕ}

/-! ### The first maximiser in the order of an enumeration -/

lemma pos_of_equiv [Nonempty α] (e : Fin K ≃ α) : 0 < K := (e.symm (Classical.arbitrary α)).pos

/-- The list `[c_1, …, c_K]` has a maximiser of `f`, since `α` is nonempty. -/
lemma isSome_argmax_ofFn [Nonempty α] (e : Fin K ≃ α) (f : α → ℝ) :
    ((List.ofFn e).argmax f).isSome := by
  simpa [Option.isSome_iff_ne_none, List.ofFn_eq_nil_iff] using (pos_of_equiv e).ne'

/-- The **first maximiser** of `f : α → ℝ` in the order `c_1 = e 0, …, c_K = e (K - 1)`: the arm
`e i` with the smallest index `i` such that `f (e i)` is maximal [INC-P006, Definition
`def:exlearners`, "the first arm (in the order `c_1, …, c_K`) that maximises"]. It is Mathlib's
`List.argmax f` of the list `[c_1, …, c_K]` (`argmax_ofFn`), which is nonempty since `α` is. -/
noncomputable def firstArgmax [Nonempty α] (e : Fin K ≃ α) (f : α → ℝ) : α :=
  ((List.ofFn e).argmax f).get (isSome_argmax_ofFn e f)

/-- `firstArgmax e f` is Mathlib's `List.argmax f` of the list `[c_1, …, c_K]`. -/
lemma argmax_ofFn [Nonempty α] (e : Fin K ≃ α) (f : α → ℝ) :
    (List.ofFn e).argmax f = some (firstArgmax e f) :=
  (Option.some_get _).symm

/-- The first maximiser maximises `f`. -/
lemma firstArgmax_spec [Nonempty α] (e : Fin K ≃ α) (f : α → ℝ) (b : α) :
    f b ≤ f (firstArgmax e f) :=
  List.le_of_mem_argmax (by simp [List.mem_ofFn']) (argmax_ofFn e f)

private lemma idxOf_ofFn [DecidableEq α] (e : Fin K ≃ α) (j : Fin K) :
    (List.ofFn e).idxOf (e j) = j := by
  simpa using (List.nodup_ofFn.mpr e.injective).idxOf_getElem j (by simp)

/-- `firstArgmax e f = a` if and only if `f a` is maximal and every arm before `a` in the order
of `e` has a smaller value than `a`. -/
lemma firstArgmax_eq_iff [Nonempty α] (e : Fin K ≃ α) (f : α → ℝ) (a : α) :
    firstArgmax e f = a ↔ (∀ j, f (e j) ≤ f a) ∧ ∀ j < e.symm a, f (e j) < f a := by
  classical
  rw [← Option.some_inj, ← argmax_ofFn, List.argmax_eq_some_iff]
  simp only [List.forall_mem_ofFn_iff]
  have ha : (List.ofFn e).idxOf a = e.symm a := by simpa using idxOf_ofFn e (e.symm a)
  simp only [ha, idxOf_ofFn, Fin.val_fin_le]
  refine ⟨fun ⟨_, h₁, h₂⟩ ↦ ⟨h₁, fun j hj ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨by simp [List.mem_ofFn'], h₁, fun j hj ↦ ?_⟩⟩
  · exact lt_of_not_ge fun h ↦ (h₂ j h).not_gt hj
  · exact le_of_not_gt fun h ↦ (h₂ j h).not_ge hj

/-- An arm whose value is larger than the values of all the other arms is the first maximiser. -/
lemma firstArgmax_eq_of_lt [Nonempty α] (e : Fin K ≃ α) {f : α → ℝ} {a : α}
    (ha : ∀ b, b ≠ a → f b < f a) : firstArgmax e f = a := by
  by_contra hne
  exact absurd (firstArgmax_spec e f a) (not_le.mpr (ha _ hne))

/-- `firstArgmax` and LML's `argmax` differ only in the tie rule: they have the same value. -/
lemma apply_firstArgmax_eq_apply_argmax [Fintype α] [Nonempty α] (e : Fin K ≃ α) (f : α → ℝ) :
    f (firstArgmax e f) = f (argmax f) :=
  le_antisymm (isMaxOn_univ_iff.mp (isMaxOn_argmax f) _) (firstArgmax_spec e f _)

/-- When `f` has a unique maximiser, `firstArgmax` and LML's `argmax` agree. -/
lemma firstArgmax_eq_argmax_of_lt [Fintype α] [Nonempty α] (e : Fin K ≃ α) {f : α → ℝ} {a : α}
    (ha : ∀ b, b ≠ a → f b < f a) : firstArgmax e f = argmax f := by
  rw [firstArgmax_eq_of_lt e ha]
  by_contra hne
  exact absurd (isMaxOn_univ_iff.mp (isMaxOn_argmax f) a) (not_le.mpr (ha _ (Ne.symm hne)))

variable [MeasurableSpace α] [MeasurableSingletonClass α]

omit [MeasurableSingletonClass α] in
/-- An arm chosen as the first maximiser of scores that are measurable functions of `x` is a
measurable function of `x`. -/
lemma measurable_firstArgmax [Nonempty α] [Countable α] (e : Fin K ≃ α) {X : Type*}
    [MeasurableSpace X] {F : X → α → ℝ} (hF : ∀ c, Measurable fun x ↦ F x c) :
    Measurable fun x ↦ firstArgmax e (F x) := by
  refine measurable_to_countable' fun a ↦ ?_
  have : (fun x ↦ firstArgmax e (F x)) ⁻¹' {a} =
      {x | ∀ j, F x (e j) ≤ F x a} ∩ {x | ∀ j < e.symm a, F x (e j) < F x a} := by
    ext x
    simp [firstArgmax_eq_iff]
  rw [this]
  simp only [Set.ofPred_forall]
  exact MeasurableSet.inter (MeasurableSet.iInter fun j ↦ measurableSet_le (hF _) (hF _))
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt (hF _) (hF _))

/-! ### The index of `UCB` -/

variable [DecidableEq α] {n : ℕ}

/-- The index of `UCB` at the round `n ≥ K` (the paper's round `t = n + 1 > K`):
`ȳ_c + √(2 log n / max(n_c, 1))`, with `n_c = pullCount' n h c` the number of pulls of `c` and
`ȳ_c = empMean' n h c` their mean reward in the rounds `< n` (LML), the paper's `s ≤ t - 1`; the
paper's `log (t - 1)` is `log n`. LML's `empMean'` divides by `n_c`, the paper by `max(n_c, 1)`:
they agree, since the sum of the rewards is `0` when `n_c = 0` and `x / 0 = 0` in Lean. -/
noncomputable def ucbIndex (h : Hist Unit α ℝ n) (c : α) : ℝ :=
  empMean' n h c + √(2 * Real.log n / max (pullCount' n h c : ℝ) 1)

lemma measurable_ucbIndex (c : α) : Measurable fun h : Hist Unit α ℝ n ↦ ucbIndex h c := by
  unfold ucbIndex
  refine Measurable.add (by fun_prop) (Measurable.sqrt (measurable_const.div ?_))
  exact (measurable_from_nat.comp (measurable_pullCount' n c)).max measurable_const

/-! ### Round robin -/

variable [Nonempty α]

/-- The arm `c_i`, `i = (n mod K) + 1`, of `RR` at the round `n` (rounds from `0`). -/
noncomputable def roundRobinArm (e : Fin K ≃ α) (n : ℕ) : α :=
  e ⟨n % K, Nat.mod_lt n (pos_of_equiv e)⟩

/-- The learner **`RR` (round robin)** [INC-P006, Definition `def:exlearners`]: at the round `n`
(the paper's round `t = n + 1`) it pulls `c_i` with `i = (n mod K) + 1 = ((t - 1) mod K) + 1`,
whatever the history. -/
noncomputable def roundRobinAlg (e : Fin K ≃ α) : Algorithm Unit α ℝ :=
  Algorithm.deterministic (fun n _ ↦ roundRobinArm e n) fun _ ↦ measurable_const

omit [MeasurableSingletonClass α] [DecidableEq α] in
lemma roundRobinAlg_policy (e : Fin K ≃ α) (n : ℕ) (x : Hist Unit α ℝ n × Unit) :
    (roundRobinAlg e).policy n x = Measure.dirac (roundRobinArm e n) := by
  simp [roundRobinAlg, Kernel.deterministic_apply]

omit [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α] in
/-- For the enumeration `Finset.univ.equivFin` of a finite type, `RR` is LMLExplore's round robin
`Finset.roundRobinOn Finset.univ`. -/
lemma roundRobinOn_univ_eq_roundRobinArm [Fintype α] (n : ℕ) :
    Finset.roundRobinOn (Finset.univ : Finset α) n = roundRobinArm
      (Finset.univ.equivFin.symm.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)) n := by
  simp [Finset.roundRobinOn_def, roundRobinArm]
  rfl

/-! ### Frozen leader -/

/-- The arm of `FL^g` at the round `n` after the history `h`: the arm of `RR` if `n < t 1` (first
batch); otherwise, with `ℓ = g.batchOf n - 1 ≥ 1`, the first maximiser of the empirical means
frozen at `t ℓ`, `HY.pseudoMean 0 h (t ℓ) c = (∑_{i < t ℓ, a_i = c} y_i) / n_c` (P000's
pseudo-mean with the weight `w₀ = 0`, `n_c = HY.count h (t ℓ) c`). The paper divides by
`max(n_c, 1)`: the two agree, since the sum is `0` when `n_c = 0` and `x / 0 = 0` in Lean. -/
noncomputable def frozenLeaderArm (e : Fin K ≃ α) {K' : ℕ} (g : Grid K') (n : ℕ)
    (h : Hist Unit α ℝ n) : α :=
  if n < g.t 1 then roundRobinArm e n
  else firstArgmax e fun c ↦ HY.pseudoMean 0 h (g.t (g.batchOf n - 1)) c

lemma measurable_frozenLeaderArm [Countable α] (e : Fin K ≃ α) {K' : ℕ} (g : Grid K') (n : ℕ) :
    Measurable (frozenLeaderArm e g n) := by
  unfold frozenLeaderArm
  by_cases hn : n < g.t 1
  · simp only [hn, ↓reduceIte]
    exact measurable_const
  · simp only [hn, ↓reduceIte]
    exact measurable_firstArgmax e fun c ↦ HY.measurable_pseudoMean 0 _ c

/-- The learner **`FL^g` (frozen leader)** on the grid `g` [INC-P006, Definition
`def:exlearners`]: it plays as `RR` during the first batch (the rounds `n < t 1`, the paper's
`t ≤ t_1`); during batch `ℓ + 1`, `ℓ ≥ 1`, it pulls the first arm (in the order `c_1, …, c_K`)
that maximises the empirical mean `HY.pseudoMean 0 h (t ℓ) c` of the rewards of the rounds
`< t ℓ` (the paper's `s ≤ t_ℓ`). -/
noncomputable def frozenLeaderAlg [Countable α] (e : Fin K ≃ α) {K' : ℕ} (g : Grid K') :
    Algorithm Unit α ℝ :=
  Algorithm.deterministic (fun n x ↦ frozenLeaderArm e g n x.1) fun n ↦
    (measurable_frozenLeaderArm e g n).comp measurable_fst

lemma frozenLeaderAlg_policy [Countable α] (e : Fin K ≃ α) {K' : ℕ} (g : Grid K') (n : ℕ)
    (x : Hist Unit α ℝ n × Unit) :
    (frozenLeaderAlg e g).policy n x = Measure.dirac (frozenLeaderArm e g n x.1) := by
  simp [frozenLeaderAlg, Kernel.deterministic_apply]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- After the first batch, when the frozen means have a unique maximiser, `FL^g` pulls P000's
leader `HY.leader 0` at the cutoff `t ℓ`, `ℓ = g.batchOf n - 1` (the two differ only in the tie
rule). -/
lemma frozenLeaderArm_eq_leader [Fintype α] (e : Fin K ≃ α) {K' : ℕ} (g : Grid K') {n : ℕ}
    (hn : g.t 1 ≤ n) (h : Hist Unit α ℝ n) {a : α}
    (ha : ∀ b, b ≠ a → HY.pseudoMean 0 h (g.t (g.batchOf n - 1)) b <
      HY.pseudoMean 0 h (g.t (g.batchOf n - 1)) a) :
    frozenLeaderArm e g n h = HY.leader 0 h (g.t (g.batchOf n - 1)) := by
  simp only [frozenLeaderArm, not_lt.mpr hn, ↓reduceIte, HY.leader]
  exact firstArgmax_eq_argmax_of_lt e ha

/-! ### UCB1 -/

/-- The arm of `UCB` at the round `n` after the history `h`: `c_{n+1} = e n` if `n < K`, and
otherwise the first maximiser of `ucbIndex h`. -/
noncomputable def ucbArm (e : Fin K ≃ α) (n : ℕ) (h : Hist Unit α ℝ n) : α :=
  if hn : n < K then e ⟨n, hn⟩ else firstArgmax e fun c ↦ ucbIndex h c

lemma measurable_ucbArm [Countable α] (e : Fin K ≃ α) (n : ℕ) :
    Measurable (ucbArm e n) := by
  unfold ucbArm
  by_cases hn : n < K
  · simp only [hn, ↓reduceDIte]
    exact measurable_const
  · simp only [hn, ↓reduceDIte]
    exact measurable_firstArgmax e fun c ↦ measurable_ucbIndex c

/-- The learner **`UCB`**, the policy UCB1 of [ACF02, Figure 1] with a fixed order and a fixed tie
rule [INC-P006, Definition `def:exlearners`]: at the rounds `n < K` (the paper's `t ≤ K`) it pulls
`c_{n+1}` whatever the history; at the rounds `n ≥ K` it pulls the first arm (in the order
`c_1, …, c_K`) that maximises `ȳ_c + √(2 log n / max(n_c, 1))` (`ucbIndex`). -/
noncomputable def ucbAlg [Countable α] (e : Fin K ≃ α) : Algorithm Unit α ℝ :=
  Algorithm.deterministic (fun n x ↦ ucbArm e n x.1) fun n ↦
    (measurable_ucbArm e n).comp measurable_fst

lemma ucbAlg_policy [Countable α] (e : Fin K ≃ α) (n : ℕ) (x : Hist Unit α ℝ n × Unit) :
    (ucbAlg e).policy n x = Measure.dirac (ucbArm e n x.1) := by
  simp [ucbAlg, Kernel.deterministic_apply]

end Incognita.BatchedBandits
