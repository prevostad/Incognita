/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Models
public import LMLExplore.SequentialLearning.EmpiricalLaw
public import LeanMachineLearning.SequentialLearning.Algorithms.RandomSampling.Basic
public import LeanMachineLearning.SequentialLearning.SumRewards
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # KL-UCB with the information function of the bounded-kurtosis class

The learner `KL-UCB-Kurt` of [INC-P005, Definition `def:algorithm`]: KL-UCB run with
`𝒦(P, μ) = 𝒦_inf(P, μ; 𝓗_κ)` (LMLExplore's `dInf (kurtosisLaws κ) P μ`) and the threshold of
[AJK21], with an arbitrary order of the first pulls and an arbitrary (measurable, possibly random)
tie rule.

Conventions of the roadmap StochasticBandits: a learner is an LML `Algorithm Unit α ℝ`; at the Lean
round `n` (rounds from `0`) its policy sees the history `h` of the rounds `0, …, n - 1`. The paper
numbers rounds from `1` and chooses the arm of round `t + 1` at the end of round `t`: its `t` is the
Lean `n` (the number of rounds played), its `N_a(t)` is `pullCount' n h a`, and its empirical law
`P̂_a(t)` is LMLExplore's `empiricalLaw` of the rewards of `a` in `h`.

## Main definitions

* `klucbKurtThreshold t n`: `g(t, n) = log (t ∨ 3) + 2 log log (t ∨ 3) + 2 log (1 + n) + 1`.
* `klucbKurtIndex κ n h a`: the index `U_a(t) = sup {μ : N_a(t) 𝒦(P̂_a(t), μ) ≤ g(t, N_a(t))}` in
  `EReal` (`sup ∅ = -∞`), and `⊤` for an arm not yet pulled.
* `IsKLUCBKurt κ alg`: after every history in which some arm has not been pulled, the policy of
  `alg` is concentrated on the arms not yet pulled (the first `K` rounds, in an arbitrary order);
  after every history in which every arm has been pulled, it is concentrated on the arms of maximal
  index (the tie rule is the policy).

## Main statements (the optional checks of AGENTS.md §6.4)

* `klucbKurtThreshold_ge_one` (known case: `g(t, n) ≥ 1`, so that `g > 0`).
* `klucbKurtIndex_of_pullCount'_eq_zero` (known case: an arm not yet pulled has index `+∞`).
* `isKLUCBKurt_const_of_subsingleton` (witness: with a single arm, the learner that always pulls it
  is `KL-UCB-Kurt`); `not_isKLUCBKurt_const` (exclusion: with two arms or more, the learner that
  always pulls `b` is not).

The non-vacuity of the frozen statements about `KL-UCB-Kurt` with two arms or more needs a learner
with `IsKLUCBKurt κ alg`, hence a measurable index: this is [INC-P005, Lemma `lem:index`(i)]
(`papers/P005-bounded-kurtosis/blueprint.md`, Modelling decisions).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

open scoped ENNReal

namespace Incognita.StochasticBandits

variable {α : Type*} [DecidableEq α]

/-- The **threshold of `KL-UCB-Kurt`** [INC-P005, (`eq:threshold`)], the threshold of KL_inf-UCB
[AJK21]: `g(t, n) = log (t ∨ 3) + 2 log log (t ∨ 3) + 2 log (1 + n) + 1`, for natural numbers `t`
(the rounds played) and `n` (the pulls of the arm). -/
noncomputable def klucbKurtThreshold (t n : ℕ) : ℝ :=
  Real.log (max t 3 : ℕ) + 2 * Real.log (Real.log (max t 3 : ℕ)) + 2 * Real.log (1 + n) + 1

/-- **Known case**: `g(t, n) ≥ 1`: `log (t ∨ 3) ≥ log 3 > 1`, so that `log log (t ∨ 3) > 0`. -/
lemma klucbKurtThreshold_ge_one (t n : ℕ) : 1 ≤ klucbKurtThreshold t n := by
  have h3 : (3 : ℝ) ≤ ((max t 3 : ℕ) : ℝ) := by exact_mod_cast le_max_right t 3
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_three
  have hlog : 1 < Real.log ((max t 3 : ℕ) : ℝ) :=
    hlog3.trans_le (Real.log_le_log (by norm_num) h3)
  have hll : 0 ≤ Real.log (Real.log ((max t 3 : ℕ) : ℝ)) := Real.log_nonneg hlog.le
  have hn : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
  unfold klucbKurtThreshold
  linarith

/-- The **index of `KL-UCB-Kurt`** [INC-P005, (`eq:index`)] at the Lean round `n`, after the
history `h` of the rounds `0, …, n - 1`: `⊤` if the arm `a` has not been pulled, and otherwise
`U_a = sup {μ ∈ ℝ : N_a 𝒦(P̂_a, μ) ≤ g(n, N_a)} ∈ [-∞, +∞]`, the supremum in `EReal` of the image of
this set of reals (`sup ∅ = ⊥`, the paper's `sup ∅ := -∞`). Here `N_a = pullCount' n h a`,
`P̂_a` is LMLExplore's `empiricalLaw` of the rewards of `a` in `h`, `𝒦 = dInf (kurtosisLaws κ)`,
and `N_a 𝒦` is computed in `ℝ≥0∞` (`N · ∞ = ∞` for `N ≥ 1`) and compared with `ofReal g`.

The paper defines the index only at rounds `t ≥ K`, where every arm has been pulled; the value `⊤`
for an arm not yet pulled is the usual convention of UCB indices and is not used by `IsKLUCBKurt`,
which pulls such arms first. -/
noncomputable def klucbKurtIndex (κ : ℝ) (n : ℕ) (h : Hist Unit α ℝ n) (a : α) : EReal :=
  if pullCount' n h a = 0 then ⊤ else
    sSup ((fun μ : ℝ ↦ (μ : EReal)) '' {μ : ℝ | (pullCount' n h a : ℝ≥0∞) *
      LMLExplore.Bandits.dInf (kurtosisLaws κ)
        (LMLExplore.empiricalLaw Finset.univ (fun s ↦ (h s).action) (fun s ↦ (h s).feedback) a) μ ≤
      ENNReal.ofReal (klucbKurtThreshold n (pullCount' n h a))})

/-- **Known case**: an arm not yet pulled has the index `+∞`. -/
lemma klucbKurtIndex_of_pullCount'_eq_zero {κ : ℝ} {n : ℕ} {h : Hist Unit α ℝ n} {a : α}
    (ha : pullCount' n h a = 0) : klucbKurtIndex κ n h a = ⊤ := by
  simp [klucbKurtIndex, ha]

/-- The learner **`KL-UCB-Kurt` with some order of the first pulls and some tie rule**
[INC-P005, Definition `def:algorithm` and Algorithm `alg:kucb`]:

* after every history `h` of `n` rounds in which some arm has not been pulled, the policy gives
  mass `1` to the arms not yet pulled: in the rounds `1, …, K` of the paper it pulls every arm once,
  in an order that the policy chooses (it may depend on the history and randomise);
* after every history in which every arm has been pulled, the policy gives mass `1` to the arms of
  maximal index `klucbKurtIndex κ n h`: the paper's rounds `t + 1` with `t ≥ K`, ties broken by the
  policy (it may randomise; the paper's "any fixed rule, for example uniformly at random").

On the histories that the learner produces, "some arm not yet pulled" is "`n < K`", as in the paper.
As in `IsIMED` and `IsHoeffdingUCB`, the conditions are imposed after every history. The paper's
results hold "for all of them": the frozen statements quantify over every `alg` with
`IsKLUCBKurt κ alg`. -/
def IsKLUCBKurt [MeasurableSpace α] (κ : ℝ) (alg : Algorithm Unit α ℝ) : Prop :=
  (∀ (n : ℕ) (x : Hist Unit α ℝ n × Unit), (∃ a, pullCount' n x.1 a = 0) →
      alg.policy n x {a | pullCount' n x.1 a = 0} = 1) ∧
    ∀ (n : ℕ) (x : Hist Unit α ℝ n × Unit), (∀ a, pullCount' n x.1 a ≠ 0) →
      alg.policy n x {a | ∀ b, klucbKurtIndex κ n x.1 b ≤ klucbKurtIndex κ n x.1 a} = 1

/-- **Witness**: with a single arm, the learner that always pulls it is `KL-UCB-Kurt`. (With two
arms or more, a learner with `IsKLUCBKurt` needs a measurable index, [INC-P005, Lemma
`lem:index`(i)].) -/
lemma isKLUCBKurt_const_of_subsingleton [Subsingleton α] [MeasurableSpace α] (κ : ℝ) (b : α) :
    IsKLUCBKurt κ (Algorithm.const (Measure.dirac b) : Algorithm Unit α ℝ) := by
  refine ⟨fun n x ⟨a, ha⟩ ↦ ?_, fun n x _ ↦ ?_⟩
  · simp only [Algorithm.const, Kernel.const_apply]
    exact Measure.dirac_apply_of_mem (by simpa [Subsingleton.elim b a] using ha)
  · simp only [Algorithm.const, Kernel.const_apply]
    exact Measure.dirac_apply_of_mem fun c ↦ by rw [Subsingleton.elim c b]

/-- **Exclusion**: with at least two arms, the learner that always pulls `b` is not `KL-UCB-Kurt`:
after one pull of `b`, another arm has not been pulled, and must be pulled next. -/
lemma not_isKLUCBKurt_const [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (κ : ℝ) (b : α) :
    ¬ IsKLUCBKurt κ (Algorithm.const (Measure.dirac b) : Algorithm Unit α ℝ) := by
  intro h
  obtain ⟨c, hcb⟩ := exists_ne b
  let hist : Hist Unit α ℝ 1 := fun _ ↦ ((), b, 0)
  have hb1 : pullCount' 1 hist b = 1 := by simp [pullCount', hist]
  have hc0 : pullCount' 1 hist c = 0 := by simp [pullCount', hist, Ne.symm hcb]
  have hnot : b ∉ {a | pullCount' 1 hist a = 0} := by simp [hb1]
  have := h.1 1 (hist, ()) ⟨c, hc0⟩
  simp only [Algorithm.const, Kernel.const_apply] at this
  rw [Measure.dirac_apply, Set.indicator_of_notMem hnot] at this
  exact zero_ne_one this

end Incognita.StochasticBandits
