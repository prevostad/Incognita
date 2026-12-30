/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.AnytimeGame
public import LeanMachineLearning.SequentialLearning.FiniteActions
public import LeanMachineLearning.SequentialLearning.IonescuTulceaSpace
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.BrownianMotion.WienerMeasure

/-! # Policies that follow a law of the anytime game

The objects of [INC-P017, Definitions `def:extended`, `def:policy`, `def:virtual` and
`def:blockpolicy`]: how a bandit learner reproduces, with real pulls, a limit policy `Q` on
`[0, ∞)`.

The arms are a finite linear order `α` (the paper's `[K]`: "the smallest `k`" is for this order).
Rounds, blocks and ranks are numbered from `0`, so `requestArm M n` is the paper's `A_{n+1}`.

## The requests of a law of the game

The policy `Follow-the-game` and the runs of `Block-follow-the-game` read `Q` in the same way: an
arm that has been requested `i` times is requested again when its clock exceeds a level `M_i`.
The levels are `0, 1, 2, …` for the first one, and the sums of the sizes of the blocks for the
second one. The definitions take any sequence `M : ℕ → ℕ` of levels.

* `gameLaw Q`: the law of `((X, τ), β)`, with `(X, τ)` of law `Q` and `β` independent standard
  Brownian motions, independent of `(X, τ)` (the extension of the probability space).
* `extendedArm p k r`: the extended arm `Y_k(r)`.
* `requestTime`, `requestedArms`, `nextArm`: for given numbers of requests, the first time at which
  a clock exceeds its level, the arms whose clock exceeds its level immediately after it, and the
  smallest of them.
* `requestCounts M τ n`, `requestArm M n p`, `requestReward M n p`, `requestHist M n p`: the
  numbers of requests of the arms before the request `n`, its arm, its reward
  `Y_a(M_{i+1}) - Y_a(M_i)`, and the first `n` pairs (arm, reward).
* `requestKernel Q M n`: the conditional law of the arm `n` given these pairs, under `gameLaw Q`.

## The policies

* `followTheGame Q σ`: the policy `Follow-the-game` for `(Q, σ)`, a learner of LML.
* `blockLevel δ b i`, `blockSize δ b i`: the levels `M_i` and the sizes `B_i` of the blocks.
* `virtualReward σbar δ B x g`, `IsOutlier μ B z`: the virtual reward of a block of size `B` whose
  rewards are `x` and whose noise is `g`, and the outliers.
* `blockLaw ν`, `virtualLaw ν σbar δ B`, `blockKernel ν`: the law of the data `(x, g)` of a block of
  an arm with law `ν`, the law of its virtual reward, and the blocks of all the arms.
* `blockFollowTheGame Q σbar δ b`: one run of `Block-follow-the-game`, without test rounds and
  without tests, as a learner that plays blocks: its feedback is the data `(x, g)` of a block.
* `earlyPulls σbar δ b μ k T h`: the number `N'_k(T)` of pulls of the arm `k` in the first `T`
  rounds of the run, where only the blocks that begin when no completed block is an outlier count.

The checks of AGENTS.md §6.4 are in `Incognita.StochasticBandits.FollowTheGameChecks`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Filter

open scoped NNReal

namespace Incognita.StochasticBandits.LimitGame

/-! ### The extended arms -/

section ExtendedArms

variable {α : Type*}

/-- The law of `((X, τ), β)`, where `(X, τ)` has the law `Q` and `β = (β_k)_k` are independent
standard Brownian motions, independent of `(X, τ)`: the **extension of the probability space** of
[INC-P017, Definition `def:extended`]. -/
noncomputable def gameLaw [Fintype α] (Q : Measure (OmegaHalfLine α)) :
    Measure (OmegaHalfLine α × (α → C(ℝ≥0, ℝ))) :=
  Q.prod (Measure.pi fun _ ↦ TauCeti.wienerMeasure)

instance [Fintype α] (Q : Measure (OmegaHalfLine α)) [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (gameLaw Q) := by
  unfold gameLaw; infer_instance

open scoped Classical in
/-- The **extended arm** `Y_k(r)`, `r ≥ 0` [INC-P017, Definition `def:extended`], at the point
`p = ((X, τ), β)`. For `r < τ_k(∞)`, that is `r < τ_k(t)` for some `t`, it is the value of `X_k` at
the first time `t` with `τ_k(t) ≥ r` (at this time `τ_k(t) = r`, and `X_k` has almost surely the
same value at all the times with `τ_k(t) = r`). For `r ≥ τ_k(∞)` it is
`X_k(∞) + β_k(r - τ_k(∞))`. -/
noncomputable def extendedArm (p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ))) (k : α) (r : ℝ≥0) : ℝ :=
  if ∃ t, (r : ℝ) < p.1.2 t k then p.1.1 (sInf {t | (r : ℝ) ≤ p.1.2 t k}) k
  else limUnder atTop (fun t ↦ p.1.1 t k) + p.2 k (r - (⨆ t, p.1.2 t k).toNNReal)

end ExtendedArms

/-! ### The requests -/

section Requests

variable {α : Type*}

/-- The time `θ = inf {t ≥ 0 : τ_k(t) > M_{c_k} for some k}` of the next request, when the arm `k`
has been requested `c_k` times [INC-P017, (`eq:requests`)]. It is Mathlib's hitting time
`hittingAfter` of the set `{x | ∃ k, M_{c_k} < x_k}` by the clock, with `⊤` sent to `0`
(`requestTime_eq_hittingAfter`). -/
noncomputable def requestTime (M : ℕ → ℕ) (c : α → ℕ) (τ : C(ℝ≥0, α → ℝ)) : ℝ≥0 :=
  sInf {t | ∃ k, (M (c k) : ℝ) < τ t k}

open scoped Classical in
/-- The arms whose clock exceeds its level **immediately after** the time `θ` of the next request:
`τ_k(t) > M_{c_k}` for all `t > θ` [INC-P017, Definition `def:policy`]. -/
noncomputable def requestedArms [Fintype α] (M : ℕ → ℕ) (c : α → ℕ) (τ : C(ℝ≥0, α → ℝ)) :
    Finset α :=
  {k | ∀ t, requestTime M c τ < t → (M (c k) : ℝ) < τ t k}

variable [Fintype α] [LinearOrder α] [Nonempty α]

/-- The arm of the next request: the smallest arm of `requestedArms` [INC-P017, Definition
`def:policy`]. The arbitrary arm is used only if this set is empty, which does not happen when `τ`
is a clock (`requestedArms_nonempty`). -/
noncomputable def nextArm (M : ℕ → ℕ) (c : α → ℕ) (τ : C(ℝ≥0, α → ℝ)) : α :=
  if h : (requestedArms M c τ).Nonempty then (requestedArms M c τ).min' h
  else Classical.arbitrary α

/-- The numbers of requests of the arms before the request `n` (numbered from `0`): `0` at first,
and one more for the arm of each request [INC-P017, Definition `def:policy`]. For the levels
`M_i = i` it is the paper's `c^n`; in general the paper's level `c^n_k` is `M` at this number. Along
the requests it is LML's `pullCount` of the arms `requestArm M` (`requestCounts_eq_pullCount`); the
recursion is needed to define these arms. -/
noncomputable def requestCounts (M : ℕ → ℕ) (τ : C(ℝ≥0, α → ℝ)) : ℕ → α → ℕ
  | 0 => 0
  | n + 1 => requestCounts M τ n + Pi.single (nextArm M (requestCounts M τ n) τ) 1

/-- The arm of the request `n`, numbered from `0`: the paper's `A_{n+1}` [INC-P017, Definition
`def:policy`]. -/
noncomputable def requestArm (M : ℕ → ℕ) (n : ℕ) (p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ))) : α :=
  nextArm M (requestCounts M p.1.2 n) p.1.2

/-- The reward of the request `n`, numbered from `0`: the increment `Y_a(M_{i+1}) - Y_a(M_i)` of the
extended arm `a` requested, when `a` has been requested `i` times before. For the levels `M_i = i`
it is the paper's `Z_{n+1}` [INC-P017, Definition `def:policy`]. -/
noncomputable def requestReward (M : ℕ → ℕ) (n : ℕ) (p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ))) :
    ℝ :=
  extendedArm p (requestArm M n p) (M (requestCounts M p.1.2 n (requestArm M n p) + 1)) -
    extendedArm p (requestArm M n p) (M (requestCounts M p.1.2 n (requestArm M n p)))

/-- The arms and the rewards of the first `n` requests, the paper's `(A_1, Z_1, …, A_n, Z_n)`
[INC-P017, Definition `def:policy`]. -/
noncomputable def requestHist (M : ℕ → ℕ) (n : ℕ) (p : OmegaHalfLine α × (α → C(ℝ≥0, ℝ))) :
    Fin n → α × ℝ :=
  fun i ↦ (requestArm M i p, requestReward M i p)

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The conditional law, under `Q`, of the arm of the request `n` given the arms and the rewards of
the first `n` requests [INC-P017, Definition `def:policy`]: Mathlib's regular conditional
distribution, which is one version, fixed once and for all. -/
noncomputable def requestKernel (Q : Measure (OmegaHalfLine α)) [IsProbabilityMeasure Q]
    (M : ℕ → ℕ) (n : ℕ) : Kernel (Fin n → α × ℝ) α :=
  condDistrib (requestArm M n) (requestHist M n) (gameLaw Q)

instance (Q : Measure (OmegaHalfLine α)) [IsProbabilityMeasure Q] (M : ℕ → ℕ) (n : ℕ) :
    IsMarkovKernel (requestKernel Q M n) := by
  unfold requestKernel; infer_instance

/-- The policy **`Follow-the-game`** for `(Q, σ)` [INC-P017, Definition `def:policy`]: at each round
it draws an arm from the conditional law, under `Q`, of the arm of the next request given the past
requests, evaluated at the past arms and at the past rewards divided by `σ`. The levels are
`0, 1, 2, …`: a request is one pull. -/
noncomputable def followTheGame (Q : Measure (OmegaHalfLine α)) [IsProbabilityMeasure Q] (σ : ℝ) :
    Algorithm Unit α ℝ where
  policy n := (requestKernel Q (fun i ↦ i) n).comap
    (fun x i ↦ ((x.1 i).action, (x.1 i).feedback / σ)) (by fun_prop)

end Requests

/-! ### Blocks and virtual rewards -/

section Blocks

/-- The **levels** `M_i = B_0 + ⋯ + B_{i-1}` of the blocks of an arm in a run whose first blocks
have the size `b` [INC-P017, Definition `def:blockpolicy`]: `M_0 = 0`, `M_1 = b`, and
`M_{i+1} = M_i + ⌈δ M_i⌉` for `i ≥ 1`. In the run `r` of the paper, `b = 2^r m`. -/
noncomputable def blockLevel (δ : ℝ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => b
  | i + 2 => blockLevel δ b (i + 1) + ⌈δ * blockLevel δ b (i + 1)⌉₊

/-- The **size** `B_i = M_{i+1} - M_i` of the block of rank `i` of an arm: `B_0 = b` and
`B_i = ⌈δ M_i⌉` for `i ≥ 1` (`blockSize_zero`, `blockSize_succ`) [INC-P017, Definition
`def:blockpolicy`]. -/
noncomputable def blockSize (δ : ℝ) (b i : ℕ) : ℕ := blockLevel δ b (i + 1) - blockLevel δ b i

/-- **Known case**: `B_0 = b`. -/
lemma blockSize_zero (δ : ℝ) (b : ℕ) : blockSize δ b 0 = b := by
  simp [blockSize, blockLevel]

/-- **Known case**: `B_i = ⌈δ M_i⌉` for `i ≥ 1`. -/
lemma blockSize_succ (δ : ℝ) (b i : ℕ) :
    blockSize δ b (i + 1) = ⌈δ * blockLevel δ b (i + 1)⌉₊ := by
  simp [blockSize, blockLevel]

/-- **Known case**: `M_i = B_0 + ⋯ + B_{i-1}`. -/
lemma sum_blockSize (δ : ℝ) (b n : ℕ) :
    ∑ i ∈ Finset.range n, blockSize δ b i = blockLevel δ b n := by
  induction n with
  | zero => simp [blockLevel]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    cases n with
    | zero => simp [blockSize_zero, blockLevel]
    | succ n => rw [blockSize_succ, blockLevel]

/-- The number `B + 2⌈δB⌉` of rewards that a block of size `B` uses [INC-P017, Definition
`def:virtual`]. -/
noncomputable def blockLength (δ : ℝ) (B : ℕ) : ℕ := B + 2 * ⌈δ * B⌉₊

/-- The variance estimate `ŝ²` of a block of size `B` whose rewards are `x_0, x_1, …`: half the mean
of the squares of the differences of the last `2⌈δB⌉` rewards, taken in pairs [INC-P017, Definition
`def:virtual`]. -/
noncomputable def pairVariance (δ : ℝ) (B : ℕ) (x : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range ⌈δ * B⌉₊, (x (B + 2 * j) - x (B + 2 * j + 1)) ^ 2) / ⌈δ * B⌉₊ / 2

/-- The **virtual reward** of a block of size `B` [INC-P017, Definition `def:virtual`]: the sum of
the first `B` rewards, plus `√(B (δ + (σ̄² - ŝ²)⁺)) g`, where `g` is the noise. Only the first
`blockLength δ B` terms of `x` are used. -/
noncomputable def virtualReward (σbar δ : ℝ) (B : ℕ) (x : ℕ → ℝ) (g : ℝ) : ℝ :=
  ∑ i ∈ Finset.range B, x i + √(B * (δ + max (σbar ^ 2 - pairVariance δ B x) 0)) * g

/-- The virtual reward `z` of a block of size `B` of an arm of mean `μ` is an **outlier** when
`|z - Bμ| > 3 B^{1/2 + 1/16}` [INC-P017, Definition `def:virtual`]. -/
def IsOutlier (μ : ℝ) (B : ℕ) (z : ℝ) : Prop := 3 * (B : ℝ) ^ (1 / 2 + 1 / 16 : ℝ) < |z - B * μ|

/-- The law of the data of a block of an arm with law `ν`: independent rewards `x_0, x_1, …` of law
`ν`, and an independent standard Gaussian noise `g` [INC-P017, Definition `def:virtual`]. A block
uses finitely many of the rewards. -/
noncomputable def blockLaw (ν : Measure ℝ) : Measure ((ℕ → ℝ) × ℝ) :=
  (Measure.infinitePi fun _ ↦ ν).prod (gaussianReal 0 1)

instance (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (blockLaw ν) := by
  unfold blockLaw; infer_instance

/-- The law of the virtual reward of a block of size `B` of an arm with law `ν` [INC-P017,
Definition `def:virtual`]. -/
noncomputable def virtualLaw (ν : Measure ℝ) (σbar δ : ℝ) (B : ℕ) : Measure ℝ :=
  (blockLaw ν).map fun x ↦ virtualReward σbar δ B x.1 x.2

/-- The virtual reward is a measurable function of the data of the block, so `virtualLaw` is not a
junk value. -/
lemma measurable_virtualReward (σbar δ : ℝ) (B : ℕ) :
    Measurable fun x : (ℕ → ℝ) × ℝ ↦ virtualReward σbar δ B x.1 x.2 := by
  unfold virtualReward pairVariance
  fun_prop

variable {α : Type*} [MeasurableSpace α]

/-- The blocks of all the arms: the data of a block of the arm `k` have the law `blockLaw (ν k)`. It
is the environment of a run, seen as a bandit whose feedback is a whole block. -/
noncomputable def blockKernel [Countable α] [MeasurableSingletonClass α] (ν : Kernel α ℝ) :
    Kernel α ((ℕ → ℝ) × ℝ) :=
  Kernel.ofFunOfCountable fun k ↦ blockLaw (ν k)

instance [Countable α] [MeasurableSingletonClass α] (ν : Kernel α ℝ) [IsMarkovKernel ν] :
    IsMarkovKernel (blockKernel ν) :=
  ⟨fun k ↦ inferInstanceAs (IsProbabilityMeasure (blockLaw (ν k)))⟩

end Blocks

/-! ### One run of `Block-follow-the-game` -/

section Run

variable {α : Type*} [DecidableEq α]

/-- The rank of the block `i` among the blocks of its arm: the number of the blocks before `i` that
have the same arm. It is LML's pull count of this arm in the history before the block `i`. -/
noncomputable def blockRank {n : ℕ} (h : Hist Unit α ((ℕ → ℝ) × ℝ) n) (i : Fin n) : ℕ :=
  pullCount' (i : ℕ) (fun j ↦ h (Fin.castLE i.isLt.le j)) (h i).action

/-- The size of the block `i` of a run whose first blocks have the size `b`. -/
noncomputable def runSize (δ : ℝ) (b : ℕ) {n : ℕ} (h : Hist Unit α ((ℕ → ℝ) × ℝ) n) (i : Fin n) :
    ℕ :=
  blockSize δ b (blockRank h i)

/-- The virtual reward of the block `i` of a run. -/
noncomputable def runVirtual (σbar δ : ℝ) (b : ℕ) {n : ℕ} (h : Hist Unit α ((ℕ → ℝ) × ℝ) n)
    (i : Fin n) : ℝ :=
  virtualReward σbar δ (runSize δ b h i) (h i).feedback.1 (h i).feedback.2

/-- The round at which the block `i` of a run begins (rounds numbered from `0`): the sum of the
lengths of the blocks before it. -/
noncomputable def runStart (δ : ℝ) (b : ℕ) {n : ℕ} (h : Hist Unit α ((ℕ → ℝ) × ℝ) n)
    (i : Fin n) : ℕ :=
  ∑ j with j < i, blockLength δ (runSize δ b h j)

open scoped Classical in
/-- The number `N'_k(T)` of pulls of the arm `k` in the first `T` rounds of a run, where only the
blocks that begin when no completed block is an outlier count [INC-P017, Lemma `lem:run`]; `μ` are
the means of the arms. The block `i` occupies the rounds from `runStart` on, `blockLength` of them,
and `min (·) T` keeps those before `T`. Every block has at least one round (for `b ≥ 1` and
`δ > 0`), so the first `T` blocks are enough. -/
noncomputable def earlyPulls (σbar δ : ℝ) (b : ℕ) (μ : α → ℝ) (k : α) (T : ℕ)
    (h : Hist Unit α ((ℕ → ℝ) × ℝ) T) : ℕ :=
  ∑ i, if (h i).action = k ∧
      ∀ j < i, ¬ IsOutlier (μ (h j).action) (runSize δ b h j) (runVirtual σbar δ b h j)
    then min (runStart δ b h i + blockLength δ (runSize δ b h i)) T - min (runStart δ b h i) T
    else 0

variable [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

lemma measurable_blockRank {n : ℕ} (i : Fin n) :
    Measurable fun h : Hist Unit α ((ℕ → ℝ) × ℝ) n ↦ blockRank h i := by
  exact (measurable_uncurry_pullCount' (i : ℕ)).comp
    (Measurable.prodMk (Measurable.of_eval fun j ↦ by fun_prop) (by fun_prop))

lemma measurable_runVirtual (σbar δ : ℝ) (b : ℕ) {n : ℕ} (i : Fin n) :
    Measurable fun h : Hist Unit α ((ℕ → ℝ) × ℝ) n ↦ runVirtual σbar δ b h i := by
  have hm : Measurable fun q : ℕ × ((ℕ → ℝ) × ℝ) ↦
      virtualReward σbar δ (blockSize δ b q.1) q.2.1 q.2.2 :=
    measurable_from_prod_countable_right fun i ↦ measurable_virtualReward σbar δ (blockSize δ b i)
  exact hm.comp ((measurable_blockRank i).prodMk (by fun_prop))

end Run

section RunPolicy

variable {α : Type*} [Fintype α] [LinearOrder α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- **One run of `Block-follow-the-game`**, without test rounds and without tests [INC-P017,
Definition `def:blockpolicy` and Lemma `lem:run`], as a learner that plays blocks. The first blocks
have the size `b` (`2^r m` for the run `r`). The arm of the next block is drawn from the conditional
law, under `Q`, of the arm of the next request given the past requests, for the levels
`blockLevel δ b`, evaluated at the arms of the past blocks and at their virtual rewards divided by
`(σ̄² + δ)^{1/2}`. The feedback of a block is its data `(x, g)`: its rewards and its noise. -/
noncomputable def blockFollowTheGame (Q : Measure (OmegaHalfLine α)) [IsProbabilityMeasure Q]
    (σbar δ : ℝ) (b : ℕ) : Algorithm Unit α ((ℕ → ℝ) × ℝ) where
  policy n := (requestKernel Q (blockLevel δ b) n).comap
    (fun x i ↦ ((x.1 i).action, runVirtual σbar δ b x.1 i / √(σbar ^ 2 + δ)))
    (by
      refine Measurable.of_eval fun i ↦ Measurable.prodMk (by fun_prop) ?_
      exact ((measurable_runVirtual σbar δ b i).comp measurable_fst).div_const _)

end RunPolicy

end Incognita.StochasticBandits.LimitGame
