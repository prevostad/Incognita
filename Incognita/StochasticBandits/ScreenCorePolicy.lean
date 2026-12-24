/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.ScreenCore
public import Incognita.StochasticBandits.LimitGameVariance
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import LMLExplore.Bandits.LinearBandit.Basic
public import LMLExplore.Probability.Kernel.Empirical

/-! # The policy Screen-Core as a learner

The policy `SC(δ, A, π°)` of [INC-P001, Definition `def:sc`], with the discretization of its core
[INC-P001, Definition `def:u-disc`], as LML learners, and the regret of a learner with an external
randomization.

**Randomized learners.** A policy of the paper draws an external randomization once, before the
first round, and is then a deterministic function of it and of the rewards received. LML's
`Algorithm` draws each action from a kernel of the history, which cannot carry a variable drawn
once; so a randomized learner is a family `alg : R → Algorithm Unit α ℝ` of learners indexed by the
randomization `r ∈ R`, with a law `P` on `R`, and its regret is the average over `r` of the regrets
of the learners `alg r` (`randomizedRegret`): the randomization is independent of the rewards.

**Screen-Core.** For each value `(u, g)` of its randomization (`u ∈ [0, 1]` the paper's `U` of the
core, `g : ℕ → ℝ` the standard Gaussian variables `G_t` of the noises, Step 1 of the proof of
`thm:u-upper`) the policy is a deterministic learner (`ScreenCore.algorithm`), whose action at round
`t` is a function of the arms and rewards of the rounds `< t` (`ScreenCore.nextArm`): Stage 1 (the
screening, on the reward table read from the history, `ScreenCore.tableOf`), then Stage 2, the
discretization of the batched policy `π°` (`ScreenCore.coreArm`) on the virtual arms. Its regret is
`ScreenCore.regret`, with the randomization law `ScreenCore.randomization` (uniform `u`, i.i.d.
standard Gaussian `g`).

The arms are not enumerated in the roadmap's convention; the paper breaks ties by the smallest
index, falls back to arm `1`, and orders the pulls of a batch by increasing index. These rules use
an enumeration `e : α ≃ Fin K` given as a parameter: the paper's arm `k` is `e.symm (k - 1)`.

## Main definitions

* `randomizedRegret P alg ν T`: the regret `R_T` of a learner with an external randomization.
* `ScreenCore.firstIn e s`, `ScreenCore.nthIn e s i`: the arm of smallest index of `s`, its `i`-th
  arm in increasing index.
* `ScreenCore.tableOf t p r`: the reward table read from the arms `p` and rewards `r` of the rounds
  `< t`.
* `ScreenCore.cycleStart`, `ScreenCore.cycleOf`, `ScreenCore.stageOneArm`: the cycles and the
  arms of Stage 1.
* `ScreenCore.meanHat`, `ScreenCore.varHat`, `ScreenCore.refArm`, `ScreenCore.garble`,
  `ScreenCore.virtualArm`: `μ̂_k(N)`, `σ̂_k²`, `i_0`, `w_k`, the map `c`.
* `ScreenCore.batchStart`, `ScreenCore.batchIndex`, `ScreenCore.batchArm`,
  `ScreenCore.coreArmOf`, `ScreenCore.clockOf`, `ScreenCore.obsPathOf`,
  `ScreenCore.coreProps`, `ScreenCore.coreArm`: the discretization `π_T[m_0, σ]` of a batched
  policy, run on a stream of rewards.
* `ScreenCore.stageTwoArm`, `ScreenCore.nextArm`: the arms of Stage 2, and of the policy.
* `ScreenCore.extendArms`, `ScreenCore.histArms`: the arms of a history read as a sequence (its
  rewards are LMLExplore's `histReward`).
* `ScreenCore.algorithm`, `ScreenCore.randomization`, `ScreenCore.expectedRegret`: the policy
  `SC(δ, A, π°)` for a value of its randomization, the law of the randomization, and the regret
  `R_T(SC(δ, A, π°), ν)`.

## Main statements

* `randomizedRegret_const` (known case: a family that does not depend on the randomization has the
  regret of its learner); `ScreenCore.nextArm_of_eq_zero` (known case: for `N = 0` the policy pulls
  arm `1` at every round).
* `ScreenCore.meanHat_eq_integral_empiricalKernel`, `ScreenCore.varHat_eq_variance_empiricalKernel`:
  `μ̂_k(N)` and `σ̂_k²` are the mean and the variance of LMLExplore's `empiricalKernel`.
* `ScreenCore.measurable_nextArm_hist`: the action maps of Screen-Core are measurable in the
  history (finitely many patterns of arms; for each one, Borel in the rewards), so that each
  `ScreenCore.algorithm` is an LML learner.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Finset

open scoped ENNReal NNReal unitInterval

namespace Incognita.StochasticBandits

section Randomized

variable {α R : Type*} [MeasurableSpace α] [MeasurableSpace R]

/-- The **regret of a learner with an external randomization** [INC-P001, Definition `def:regret`]:
the randomization `r` has the law `P` and is drawn before the first round, independently of the
rewards, and the learner then plays `alg r`. Its regret at horizon `T` on the instance `ν` is the
average over `r` of the regrets `R_T(alg r, ν) = 𝔼[∑_{s < T} Δ_{A_s}]` of the learners `alg r`
(LML's `regret` under `trajMeasure`), in `ℝ≥0∞` (each regret is nonnegative). -/
noncomputable def randomizedRegret (P : Measure R) (alg : R → Algorithm Unit α ℝ)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ) : ℝ≥0∞ :=
  ∫⁻ r, ENNReal.ofReal (∫ ω, regret ν IT.action T ω ∂(trajMeasure (alg r) (Environment.bandit ν)))
    ∂P

/-- **Known case**: a family of learners that does not depend on the randomization has the regret
of its learner. -/
lemma randomizedRegret_const (P : Measure R) [IsProbabilityMeasure P] (alg : Algorithm Unit α ℝ)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ) :
    randomizedRegret P (fun _ ↦ alg) ν T =
      ENNReal.ofReal (∫ ω, regret ν IT.action T ω ∂(trajMeasure alg (Environment.bandit ν))) := by
  simp [randomizedRegret]

end Randomized

namespace ScreenCore

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (e : α ≃ Fin (Fintype.card α))

/-! ### Tie rules -/

/-- The arm of **smallest index** of `s` for the enumeration `e` (the paper's tie rule), and the
arm of index `0` (the paper's arm `1`) when `s` is empty. -/
noncomputable def firstIn (s : Finset α) : α :=
  e.symm (if h : (s.image e).Nonempty then (s.image e).min' h else ⟨0, Fintype.card_pos⟩)

/-- The `i`-th arm of `s` in increasing index (`i` from `0`), through Mathlib's
`Finset.orderEmbOfFin` on the indices `e '' s`; the arm of index `0` (the paper's arm `1`) when
`i ≥ |s|`. -/
noncomputable def nthIn (s : Finset α) (i : ℕ) : α :=
  if h : i < s.card then
    e.symm ((s.image e).orderEmbOfFin (card_image_of_injective s e.injective) ⟨i, h⟩)
  else e.symm ⟨0, Fintype.card_pos⟩

/-! ### Stage 1: the screening -/

omit [Nonempty α] in
/-- The **reward table read from a run**: `tableOf t p r k i` is the reward of the `(i + 1)`-th
pull of arm `k` among the rounds `s < t`, where round `s` pulled `p s` and received `r s` (`0` if
arm `k` has fewer than `i + 1` pulls). The paper's `X_{k, i+1}` as far as observed. -/
noncomputable def tableOf (t : ℕ) (p : ℕ → α) (r : ℕ → ℝ) (k : α) (i : ℕ) : ℝ :=
  ∑ s ∈ range t, if p s = k ∧ pullCount (fun j (_ : Unit) ↦ p j) k s () = i then r s else 0

omit [Fintype α] [Nonempty α] in
/-- The table read from the rounds `< t` is LML's `rewardByCount` on the pulls already made: the
entry `(k, i)` is the reward of the `(i + 1)`-th pull of `k` if `k` has more than `i` pulls before
`t` (whatever the fallback array `z`), and `0` otherwise. -/
lemma tableOf_eq (t : ℕ) (p : ℕ → α) (r : ℕ → ℝ) (k : α) (i : ℕ) (z : ℕ → α → ℝ) :
    tableOf t p r k i = if i < pullCount (fun j (_ : Unit) ↦ p j) k t () then
      rewardByCount (fun j (_ : Unit) ↦ p j) (fun j _ ↦ r j) k (i + 1) ((), z) else 0 := by
  induction t with
  | zero => simp [tableOf]
  | succ t ih =>
    rw [tableOf, sum_range_succ, ← tableOf, ih, pullCount_add_one]
    by_cases ht : p t = k ∧ pullCount (fun j (_ : Unit) ↦ p j) k t () = i
    · obtain ⟨rfl, rfl⟩ := ht
      simp only [and_self, ite_true, lt_irrefl, ite_false, zero_add, lt_add_one]
      exact (rewardByCount_pullCount_add_one_eq_reward (A := fun j (_ : Unit) ↦ p j)
        (R' := fun j _ ↦ r j) t ((), z)).symm
    · simp only [ht, ite_false, add_zero]
      by_cases hk : p t = k
      · have hi : pullCount (fun j (_ : Unit) ↦ p j) k t () ≠ i := fun h ↦ ht ⟨hk, h⟩
        simp only [hk, ite_true]
        congr 1
        exact propext ⟨fun h ↦ h.trans (lt_add_one _), fun h ↦
          lt_of_le_of_ne (Nat.lt_add_one_iff.1 h) fun h' ↦ hi h'.symm⟩
      · simp [hk]

omit [Fintype α] [Nonempty α] in
/-- **Known case**: on the pulls already made, the table read from the rounds `< t` is LML's
`rewardByCount`, whatever its fallback array `z`. -/
lemma tableOf_eq_rewardByCount {t : ℕ} {p : ℕ → α} (r : ℕ → ℝ) {k : α} {i : ℕ}
    (hi : i < pullCount (fun j (_ : Unit) ↦ p j) k t ()) (z : ℕ → α → ℝ) :
    tableOf t p r k i =
      rewardByCount (fun j (_ : Unit) ↦ p j) (fun j _ ↦ r j) k (i + 1) ((), z) := by
  simp [tableOf_eq t p r k i z, hi]

omit [DecidableEq α] [Nonempty α] in
/-- The first round of **cycle `n`** of Stage 1 (0-based: the paper's cycle `n + 1`, in which each
arm of `S_n` is pulled once): `∑_{j < n} |S_j|`. `cycleStart σp A N x N` is the length of
Stage 1, the paper's `∑_k n_k`. -/
noncomputable def cycleStart (σp A : ℝ) (N : ℕ) (x : α → ℕ → ℝ) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, (active σp A N x j).card

omit [Nonempty α] in
/-- **Known case**: Stage 1 lasts `∑_k n_k` rounds, the pulls `n_k = pulls σp A N x k` of the arms
in Stage 1. -/
lemma cycleStart_eq_sum_pulls (σp A : ℝ) (N : ℕ) (x : α → ℕ → ℝ) :
    cycleStart σp A N x N = ∑ k, pulls σp A N x k := by
  simp only [cycleStart, pulls, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ by simp

omit [DecidableEq α] [Nonempty α] in
/-- The cycle of Stage 1 that contains the round `t`: the number of cycles `j < N` that end before
`t`. -/
noncomputable def cycleOf (σp A : ℝ) (N : ℕ) (x : α → ℕ → ℝ) (t : ℕ) : ℕ :=
  ((range N).filter fun j ↦ cycleStart σp A N x (j + 1) ≤ t).card

/-- The arm pulled at the round `t` of Stage 1: in the cycle `n` that contains `t`, the arms of
`S_n` are pulled once each, in increasing index. -/
noncomputable def stageOneArm (σp A : ℝ) (N : ℕ) (x : α → ℕ → ℝ) (t : ℕ) : α :=
  nthIn e (active σp A N x (cycleOf σp A N x t)) (t - cycleStart σp A N x (cycleOf σp A N x t))

omit [Fintype α] [DecidableEq α] [Nonempty α] in
/-- The empirical mean `μ̂_k(N)` of the first `N` rewards of arm `k`. -/
noncomputable def meanHat (N : ℕ) (x : α → ℕ → ℝ) (k : α) : ℝ :=
  (∑ i ∈ range N, x k i) / N

omit [Fintype α] [DecidableEq α] [Nonempty α] in
/-- The empirical variance `σ̂_k² = (1/N) ∑_{n ≤ N} (X_{k,n} - μ̂_k(N))²` of arm `k`. -/
noncomputable def varHat (N : ℕ) (x : α → ℕ → ℝ) (k : α) : ℝ :=
  (∑ i ∈ range N, (x k i - meanHat N x k) ^ 2) / N

section Empirical

variable [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Fintype α] [DecidableEq α] [Nonempty α] in
/-- `μ̂_k(N)` is the mean of LMLExplore's empirical law of the first `N` entries of row `k`. -/
lemma meanHat_eq_integral_empiricalKernel (N : ℕ) (x : α → ℕ → ℝ) (k : α) :
    meanHat N x k = ∫ y, y ∂(LMLExplore.empiricalKernel N (fun i j ↦ x j i) k) := by
  rw [LMLExplore.integral_empiricalKernel N _ k (f := fun y : ℝ ↦ y) stronglyMeasurable_id,
    meanHat, smul_eq_mul, div_eq_inv_mul]

omit [Fintype α] [DecidableEq α] [Nonempty α] in
/-- `σ̂_k²` is the variance of LMLExplore's empirical law of the first `N` entries of row `k`. -/
lemma varHat_eq_variance_empiricalKernel (N : ℕ) (x : α → ℕ → ℝ) (k : α) :
    varHat N x k = Var[id; LMLExplore.empiricalKernel N (fun i j ↦ x j i) k] := by
  rw [LMLExplore.variance_empiricalKernel N _ k measurable_id]
  rfl

end Empirical

omit [Fintype α] [DecidableEq α] [Nonempty α] in
/-- The garbling variance `w_k = (σ̄² - σ̂_k²)_+` of arm `k`. -/
noncomputable def garble (σbar : ℝ) (N : ℕ) (x : α → ℕ → ℝ) (k : α) : ℝ :=
  max (σbar ^ 2 - varHat N x k) 0

/-- The reference arm `i_0`: the arm of smallest index among the survivors `S = S_N` with the
largest empirical mean `μ̂_k(N)`. -/
noncomputable def refArm (σp A : ℝ) (N : ℕ) (x : α → ℕ → ℝ) : α :=
  firstIn e ((active σp A N x N).filter fun k ↦
    ∀ i ∈ active σp A N x N, meanHat N x i ≤ meanHat N x k)

/-- The map `c` of the virtual arms: `c(k) = k` for a survivor `k ∈ S`, `c(k) = i_0` otherwise. -/
noncomputable def virtualArm (σp A : ℝ) (N : ℕ) (x : α → ℕ → ℝ) (k : α) : α :=
  if k ∈ active σp A N x N then k else refArm e σp A N x

/-! ### The discretization of a batched policy -/

section Core

variable (π : LimitGame.DiscretePolicy α)

omit [DecidableEq α] [Nonempty α] in
/-- The first round `⌊t_i T⌋` of the batch `i` (0-based: the paper's batch `i + 1`, on
`[t_i, t_{i+1}]`) of the discretization at horizon `T` [INC-P001, Definition `def:u-disc`]; it is
`T` for `i ≥ m`. -/
noncomputable def batchStart (T i : ℕ) : ℕ := ⌊π.grid.time i * T⌋₊

omit [DecidableEq α] [Nonempty α] in
/-- The batch of the round `s`: the number of batches `i ∈ [1, m)` that start at or before `s`
(the last nonempty batch starting at or before `s`). -/
noncomputable def batchIndex (T s : ℕ) : ℕ :=
  ((Ico 1 π.grid.m).filter fun i ↦ batchStart π T i ≤ s).card

/-- The virtual arm pulled at the offset `o` of a batch in which each arm `k` is pulled `c k` times,
in increasing index, then arm `1` during the remaining rounds [INC-P001, Definition `def:u-disc`]:
the arm `k` of smallest index with `o < ∑_{e k' ≤ e k} c k'` (arm `1` if there is none). -/
noncomputable def batchArm (c : α → ℕ) (o : ℕ) : α :=
  firstIn e (univ.filter fun k ↦ o < ∑ k' ∈ univ.filter (fun k' ↦ e k' ≤ e k), c k')

/-- The virtual arm pulled at the round `s` of the discretization at horizon `T`, when the batch
`i` has the proportions `q i`: in a batch of `R_i = ⌊t_{i+1} T⌋ - ⌊t_i T⌋` rounds, each arm `k` is
pulled `⌊q_{i,k} R_i⌋` times. -/
noncomputable def coreArmOf (T : ℕ) (q : ℕ → α → ℝ) (s : ℕ) : α :=
  batchArm e
    (fun k ↦ ⌊q (batchIndex π T s) k *
      (batchStart π T (batchIndex π T s + 1) - batchStart π T (batchIndex π T s) : ℕ)⌋₊)
    (s - batchStart π T (batchIndex π T s))

omit [Nonempty α] in
/-- The clock `τ̂_k(t)` of the discretization, at the start of the batch `n`: `τ̂(t_i) = N^{(i)}/T`
for `i ≤ n` (`N^{(i)}_k` the number of pulls of `k` in the batches `< i`), linearly interpolated on
each `[t_i, t_{i+1}]`, and constant after `t_n`. -/
noncomputable def clockOf (T : ℕ) (v : ℕ → α) (n : ℕ) (t : ℝ) (k : α) : ℝ :=
  ∑ i ∈ range n, π.grid.cellTime i t / (π.grid.time (i + 1) - π.grid.time i) *
    (((pullCount (fun j (_ : Unit) ↦ v j) k (batchStart π T (i + 1)) () : ℝ) -
      pullCount (fun j (_ : Unit) ↦ v j) k (batchStart π T i) ()) / T)

omit [Nonempty α] in
lemma continuous_clockOf (T : ℕ) (v : ℕ → α) (n : ℕ) (k : α) :
    Continuous fun t ↦ clockOf π T v n t k := by
  unfold clockOf LimitGame.TimeGrid.cellTime
  fun_prop

omit [Nonempty α] in
/-- The **observed path** `X̂` of the discretization `π_T[m_0, σ]` at the start of the batch `n`
[INC-P001, Definition `def:u-disc`], for the arms `v` and the rewards `y` of the rounds
`< ⌊t_n T⌋` (`y s k` is the reward of the round `s` when it pulls `k`): `X̂_k(t) = ẑ_k(τ̂_k(t))`,
with `ẑ_k(u) = (σ√T)⁻¹ (∑_{i ≤ ⌊uT⌋} (x_{k,i} - m_0) + (uT - ⌊uT⌋)(x_{k,⌊uT⌋+1} - m_0))`, written
as `(σ√T)⁻¹ ∑_i (x_{k,i} - m_0) min(max(uT - (i - 1), 0), 1)` over the pulls `i` of `k` so far
(the same function for `u ≤ N_k/T`, the only values it is read at). It is constant after `t_n`:
the rule of the batch `n` reads it as the path stopped at `t_n`. -/
noncomputable def obsPathOf (T : ℕ) (m₀ sc : ℝ) (y : ℕ → α → ℝ) (v : ℕ → α) (n : ℕ) :
    C(I, α → ℝ) where
  toFun t k := (sc * √T)⁻¹ * ∑ s ∈ (range (batchStart π T n)).filter (fun s ↦ v s = k),
    (y s k - m₀) *
      min (max (clockOf π T v n t k * T - pullCount (fun j (_ : Unit) ↦ v j) k s ()) 0) 1
  continuous_toFun := by
    refine continuous_pi fun k ↦ ?_
    have : Continuous fun t : I ↦ clockOf π T v n t k :=
      (continuous_clockOf π T v n k).comp continuous_subtypeVal
    fun_prop

/-- The proportions `α̂^{(i)}` of the batches `i < n` of the discretization `π_T[m_0, σ]` with the
randomization `u`, on the rewards `y` (and `0` for `i ≥ n`), by the recursion of [INC-P001,
Definition `def:u-disc`]: `α̂^{(n)} = F_n(u, X̂)`, where `X̂` is the observed path built from the
batches `< n`. -/
noncomputable def coreProps (T : ℕ) (m₀ sc u : ℝ) (y : ℕ → α → ℝ) : ℕ → ℕ → α → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 => fun j ↦
    if j = n then
      (if h : n < π.grid.m then
        π.rule ⟨n, h⟩ (u, obsPathOf π T m₀ sc y (coreArmOf e π T (coreProps T m₀ sc u y n)) n)
      else 0)
    else coreProps T m₀ sc u y n j

/-- The virtual arm pulled at the round `s` of the **discretization** `π_T[m_0, σ]` of the batched
policy `π` [INC-P001, Definition `def:u-disc`], with the randomization `u`, when the round `s'`
returns `y s' k` if it pulls `k`. It only reads `y s' k` for `s' < s`. -/
noncomputable def coreArm (T : ℕ) (m₀ sc u : ℝ) (y : ℕ → α → ℝ) (s : ℕ) : α :=
  coreArmOf e π T (coreProps e π T m₀ sc u y π.grid.m) s

end Core

/-! ### The policy -/

/-- The arm pulled at the round `t` of Stage 2 of `SC(δ, A, π°)`, from the table `x` of Stage 1 and
the rewards `r` of the rounds `< t`, with the randomization `(u, g)`: the discretization
`π°_{T'}[μ̂_ref, σ̄]` on the `T' = T - ∑_k n_k` remaining rounds, on the virtual arms: virtual arm
`k` is a pull of `c(k)`, whose reward at the round `s` of Stage 2 is returned with the noise
`√(w_{c(k)}) g_s`. -/
noncomputable def stageTwoArm (σbar σp A : ℝ) (N : ℕ) (π : LimitGame.DiscretePolicy α) (T : ℕ)
    (u : ℝ) (g : ℕ → ℝ) (x : α → ℕ → ℝ) (r : ℕ → ℝ) (t : ℕ) : α :=
  virtualArm e σp A N x
    (coreArm e π (T - cycleStart σp A N x N) (meanHat N x (refArm e σp A N x)) σbar u
      (fun s k ↦ r (cycleStart σp A N x N + s) + √(garble σbar N x (virtualArm e σp A N x k)) * g s)
      (t - cycleStart σp A N x N))

/-- The arm pulled at the round `t` (0-based) by **`SC(δ, A, π°)`** at horizon `T` [INC-P001,
Definition `def:sc`], with the randomization `(u, g)`, when the rounds `s < t` pulled `p s` and
received `r s`. With `N = ⌊δT/K⌋`: arm `1` at every round if `N = 0`; otherwise Stage 1 (the
screening, on the reward table read from the history) during its `∑_k n_k` rounds, then Stage 2. -/
noncomputable def nextArm (σbar σp δ A : ℝ) (π : LimitGame.DiscretePolicy α) (T : ℕ) (u : ℝ)
    (g : ℕ → ℝ) (t : ℕ) (p : ℕ → α) (r : ℕ → ℝ) : α :=
  if ⌊δ * T / Fintype.card α⌋₊ = 0 then firstIn e univ
  else if t < cycleStart σp A ⌊δ * T / Fintype.card α⌋₊ (tableOf t p r) ⌊δ * T / Fintype.card α⌋₊
  then stageOneArm e σp A ⌊δ * T / Fintype.card α⌋₊ (tableOf t p r) t
  else stageTwoArm e σbar σp A ⌊δ * T / Fintype.card α⌋₊ π T u g (tableOf t p r) r t

/-- A sequence of `t` arms, extended by arm `1` after `t`. -/
noncomputable def extendArms (t : ℕ) (w : Fin t → α) (s : ℕ) : α :=
  if hs : s < t then w ⟨s, hs⟩ else firstIn e univ

/-- The arms of a history of `t` rounds, as a sequence (arm `1` after `t`); its rewards are
LMLExplore's `histReward`, extended by `0`. -/
noncomputable def histArms (t : ℕ) (h : Hist Unit α ℝ t) : ℕ → α :=
  extendArms e t fun i ↦ (h i).action

/-- **Known case**: when `N = ⌊δT/K⌋ = 0`, the policy pulls arm `1` at every round. -/
lemma nextArm_of_eq_zero {σbar σp δ A : ℝ} (π : LimitGame.DiscretePolicy α) {T : ℕ}
    (h : ⌊δ * T / Fintype.card α⌋₊ = 0) (u : ℝ) (g : ℕ → ℝ) (t : ℕ) (p : ℕ → α) (r : ℕ → ℝ) :
    nextArm e σbar σp δ A π T u g t p r = firstIn e univ := by
  simp [nextArm, h]

/-! ### Measurability of the action maps -/

section Measurability

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- A map that reads its argument through a measurable map into a countable type with measurable
singletons, and is measurable for each value of that map, is measurable. -/
private lemma measurable_comp_countable {X D Y : Type*} [MeasurableSpace X] [MeasurableSpace D]
    [MeasurableSpace Y] [Countable D] [MeasurableSingletonClass D] {f : X → D} (hf : Measurable f)
    {g : D → X → Y} (hg : ∀ d, Measurable (g d)) : Measurable fun x ↦ g (f x) x :=
  (measurable_from_prod_countable_right (f := fun z : D × X ↦ g z.1 z.2) hg).comp
    (hf.prodMk measurable_id)

omit [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma measurable_mem_active (σp A : ℝ) (N n : ℕ) (k : α) :
    Measurable fun x : α → ℕ → ℝ ↦ k ∈ active σp A N x n := by
  induction n generalizing k with
  | zero => simp only [active_zero, mem_univ]; exact measurable_const
  | succ n ih =>
    simp only [active, mem_filter]
    refine (ih k).and (Measurable.forall fun i ↦ (ih i).imp ?_)
    exact measurableSet_setOfPred.mp (measurableSet_le (by fun_prop) (by fun_prop))

omit [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma measurable_active (σp A : ℝ) (N n : ℕ) :
    Measurable fun x : α → ℕ → ℝ ↦ active σp A N x n :=
  measurable_finset_iff.2 fun k ↦ measurable_mem_active σp A N n k

omit [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma measurable_cycleStart (σp A : ℝ) (N n : ℕ) :
    Measurable fun x : α → ℕ → ℝ ↦ cycleStart σp A N x n := by
  unfold cycleStart
  exact Finset.measurable_sum _ fun j _ ↦
    (Measurable.of_discrete (f := Finset.card)).comp (measurable_active σp A N j)

omit [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma measurable_cycleOf (σp A : ℝ) (N t : ℕ) :
    Measurable fun x : α → ℕ → ℝ ↦ cycleOf σp A N x t := by
  refine (Measurable.of_discrete (f := Finset.card)).comp (measurable_finset_iff.2 fun j ↦ ?_)
  simp only [mem_filter]
  exact measurable_const.and (measurableSet_setOfPred.mp
    (measurableSet_le (measurable_cycleStart σp A N (j + 1)) measurable_const))

omit [DecidableEq α] [MeasurableSingletonClass α] in
lemma measurable_stageOneArm (σp A : ℝ) (N t : ℕ) :
    Measurable fun x : α → ℕ → ℝ ↦ stageOneArm e σp A N x t := by
  have h : ∀ n, Measurable fun x : α → ℕ → ℝ ↦
      nthIn e (active σp A N x n) (t - cycleStart σp A N x n) := by
    intro n
    exact measurable_comp_countable (measurable_cycleStart σp A N n)
      (g := fun m x ↦ nthIn e (active σp A N x n) (t - m)) fun m ↦
      (Measurable.of_discrete (f := fun S ↦ nthIn e S (t - m))).comp (measurable_active σp A N n)
  unfold stageOneArm
  exact measurable_comp_countable (f := fun x ↦ cycleOf σp A N x t) (measurable_cycleOf σp A N t)
    (g := fun n x ↦ nthIn e (active σp A N x n) (t - cycleStart σp A N x n)) h

omit [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma measurable_meanHat (N : ℕ) (k : α) : Measurable fun x : α → ℕ → ℝ ↦ meanHat N x k := by
  unfold meanHat
  fun_prop

omit [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma measurable_garble (σbar : ℝ) (N : ℕ) (k : α) :
    Measurable fun x : α → ℕ → ℝ ↦ garble σbar N x k := by
  unfold garble varHat meanHat
  fun_prop

omit [MeasurableSingletonClass α] in
lemma measurable_refArm (σp A : ℝ) (N : ℕ) :
    Measurable fun x : α → ℕ → ℝ ↦ refArm e σp A N x := by
  refine (Measurable.of_discrete (f := firstIn e)).comp (measurable_finset_iff.2 fun k ↦ ?_)
  simp only [mem_filter]
  exact (measurable_mem_active σp A N N k).and (Measurable.forall fun i ↦
    (measurable_mem_active σp A N N i).imp (measurableSet_setOfPred.mp
      (measurableSet_le (measurable_meanHat N i) (measurable_meanHat N k))))

omit [MeasurableSingletonClass α] in
lemma measurable_virtualArm (σp A : ℝ) (N : ℕ) (k : α) :
    Measurable fun x : α → ℕ → ℝ ↦ virtualArm e σp A N x k :=
  Measurable.ite (measurableSet_setOfPred.2 (measurable_mem_active σp A N N k)) measurable_const
    (measurable_refArm e σp A N)

omit [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma measurable_tableOf (t : ℕ) (p : ℕ → α) : Measurable fun r : ℕ → ℝ ↦ tableOf t p r := by
  refine Measurable.of_eval fun k ↦ Measurable.of_eval fun i ↦ ?_
  exact Finset.measurable_sum _ fun s _ ↦ by
    split_ifs
    · exact measurable_pi_apply s
    · exact measurable_const

variable (π : LimitGame.DiscretePolicy α)

omit [DecidableEq α] [MeasurableSingletonClass α] in
lemma measurable_coreArmOf (T s : ℕ) : Measurable fun q : ℕ → α → ℝ ↦ coreArmOf e π T q s :=
  (Measurable.of_discrete (f := fun c : α → ℕ ↦
      batchArm e c (s - batchStart π T (batchIndex π T s)))).comp
    (Measurable.of_eval fun k ↦ Measurable.nat_floor (Measurable.mul_const
      (f := fun q : ℕ → α → ℝ ↦ q (batchIndex π T s) k) (by fun_prop) _))

omit [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma batchStart_mono (T : ℕ) : Monotone (batchStart π T) := by
  intro i j hij
  refine Nat.floor_mono (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact π.grid.strictMono.monotone (Fin.mk_le_mk.mpr (min_le_min_right _ hij))

omit [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma pullCount_congr {v v' : ℕ → α} {s : ℕ} (h : ∀ s' < s, v s' = v' s') (k : α) :
    pullCount (fun j (_ : Unit) ↦ v j) k s () = pullCount (fun j (_ : Unit) ↦ v' j) k s () := by
  unfold pullCount
  exact congrArg card (filter_congr fun s' hs' ↦ by simp only [h s' (mem_range.1 hs')])

omit [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma obsPathOf_congr (T : ℕ) (m₀ sc : ℝ) (y : ℕ → α → ℝ) {v v' : ℕ → α} {n : ℕ}
    (h : ∀ s < batchStart π T n, v s = v' s) :
    obsPathOf π T m₀ sc y v n = obsPathOf π T m₀ sc y v' n := by
  have hc : ∀ i ≤ n, ∀ k, pullCount (fun j (_ : Unit) ↦ v j) k (batchStart π T i) () =
      pullCount (fun j (_ : Unit) ↦ v' j) k (batchStart π T i) () := fun i hi k ↦
    pullCount_congr (fun s hs ↦ h s (hs.trans_le (batchStart_mono π T hi))) k
  have hclock : ∀ t k, clockOf π T v n t k = clockOf π T v' n t k := by
    intro t k
    unfold clockOf
    refine sum_congr rfl fun i hi ↦ ?_
    rw [hc (i + 1) (mem_range.1 hi) k, hc i (mem_range.1 hi).le k]
  ext t k
  simp only [obsPathOf, ContinuousMap.coe_mk]
  rw [filter_congr fun s hs ↦ by rw [h s (mem_range.1 hs)]]
  refine congrArg _ (sum_congr rfl fun s hs ↦ ?_)
  have hcs : pullCount (fun j (_ : Unit) ↦ v j) k s () =
      pullCount (fun j (_ : Unit) ↦ v' j) k s () :=
    pullCount_congr (fun s' hs' ↦ h s' (hs'.trans (mem_range.1 (mem_filter.1 hs).1))) k
  rw [hclock, hcs]

omit [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma continuous_obsPathOf (T : ℕ) (sc : ℝ) (v : ℕ → α) (n : ℕ) :
    Continuous fun z : ℝ × (ℕ → α → ℝ) ↦ obsPathOf π T z.1 sc z.2 v n := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_pi fun k ↦ ?_)
  have : Continuous fun t : I ↦ clockOf π T v n t k :=
    (continuous_clockOf π T v n k).comp continuous_subtypeVal
  simp only [Function.uncurry, obsPathOf, ContinuousMap.coe_mk]
  refine continuous_const.mul (continuous_finsetSum _ fun s _ ↦ ?_)
  refine (show Continuous fun a : (ℝ × (ℕ → α → ℝ)) × I ↦ a.1.2 s k - a.1.1 by fun_prop).mul ?_
  exact ((((this.comp continuous_snd).mul continuous_const).sub continuous_const).max
    continuous_const).min continuous_const

lemma measurable_obsPathOf {Z : Type*} [MeasurableSpace Z] (T : ℕ) (sc : ℝ) (n : ℕ)
    {m₀ : Z → ℝ} {y : Z → ℕ → α → ℝ} {v : Z → ℕ → α} (hm : Measurable m₀) (hy : Measurable y)
    (hv : ∀ s, Measurable fun z ↦ v z s) :
    Measurable fun z ↦ obsPathOf π T (m₀ z) sc (y z) (v z) n := by
  let ext : (Fin (batchStart π T n) → α) → ℕ → α := fun w s ↦
    if hs : s < batchStart π T n then w ⟨s, hs⟩ else Classical.arbitrary α
  have key : (fun z ↦ obsPathOf π T (m₀ z) sc (y z) (v z) n) =
      fun z ↦ obsPathOf π T (m₀ z) sc (y z) (ext fun i ↦ v z i) n :=
    funext fun z ↦ obsPathOf_congr π T _ _ _ fun s hs ↦ by simp [ext, hs]
  rw [key]
  exact measurable_comp_countable (f := fun z (i : Fin (batchStart π T n)) ↦ v z i)
    (Measurable.of_eval fun i ↦ hv i)
    (g := fun w z ↦ obsPathOf π T (m₀ z) sc (y z) (ext w) n) fun w ↦
    (continuous_obsPathOf π T sc (ext w) n).measurable.comp (hm.prodMk hy)

lemma measurable_coreProps_comp {Z : Type*} [MeasurableSpace Z] (T : ℕ) (sc : ℝ) {m₀ u : Z → ℝ}
    {y : Z → ℕ → α → ℝ} (hm : Measurable m₀) (hu : Measurable u) (hy : Measurable y) (n : ℕ) :
    Measurable fun z ↦ coreProps e π T (m₀ z) sc (u z) (y z) n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine Measurable.of_eval fun j ↦ ?_
    rcases eq_or_ne j n with rfl | hj
    · by_cases hn : j < π.grid.m
      · simp only [coreProps, ite_true, hn, dite_true]
        exact (π.measurable_rule _).comp (hu.prodMk
          (measurable_obsPathOf π T sc j hm hy fun s ↦
            (measurable_coreArmOf e π T s).comp ih))
      · simp only [coreProps, ite_true, hn, dite_false]
        exact measurable_const
    · simp only [coreProps, hj, ite_false]
      exact (measurable_pi_apply j).comp ih

lemma measurable_coreProps (T : ℕ) (sc u : ℝ) (n : ℕ) :
    Measurable fun z : ℝ × (ℕ → α → ℝ) ↦ coreProps e π T z.1 sc u z.2 n :=
  measurable_coreProps_comp e π T sc measurable_fst measurable_const measurable_snd n

lemma measurable_coreArm (T : ℕ) (sc u : ℝ) (s : ℕ) :
    Measurable fun z : ℝ × (ℕ → α → ℝ) ↦ coreArm e π T z.1 sc u z.2 s :=
  (measurable_coreArmOf e π T s).comp (measurable_coreProps e π T sc u π.grid.m)

lemma measurable_stageTwoArm (σbar σp A : ℝ) (N T : ℕ) (u : ℝ) (g : ℕ → ℝ) (t : ℕ)
    {X : (ℕ → ℝ) → α → ℕ → ℝ} (hX : Measurable X) :
    Measurable fun r ↦ stageTwoArm e σbar σp A N π T u g (X r) r t := by
  refine measurable_comp_countable ((measurable_cycleStart σp A N N).comp hX)
    (g := fun l r ↦ virtualArm e σp A N (X r)
      (coreArm e π (T - l) (meanHat N (X r) (refArm e σp A N (X r))) σbar u
        (fun s k ↦ r (l + s) + √(garble σbar N (X r) (virtualArm e σp A N (X r) k)) * g s)
        (t - l))) fun l ↦ ?_
  have hm : Measurable fun r ↦ meanHat N (X r) (refArm e σp A N (X r)) :=
    measurable_comp_countable ((measurable_refArm e σp A N).comp hX)
      (g := fun k r ↦ meanHat N (X r) k) fun k ↦ (measurable_meanHat N k).comp hX
  have hy : Measurable fun r : ℕ → ℝ ↦ fun s k ↦
      r (l + s) + √(garble σbar N (X r) (virtualArm e σp A N (X r) k)) * g s :=
    Measurable.of_eval fun s ↦ Measurable.of_eval fun k ↦
      (measurable_pi_apply (l + s)).add
        ((measurable_comp_countable ((measurable_virtualArm e σp A N k).comp hX)
          (g := fun j r ↦ garble σbar N (X r) j)
          fun j ↦ (measurable_garble σbar N j).comp hX).sqrt.mul_const _)
  exact measurable_comp_countable ((measurable_coreArm e π (T - l) σbar u (t - l)).comp
    (hm.prodMk hy)) (g := fun k r ↦ virtualArm e σp A N (X r) k)
    fun k ↦ (measurable_virtualArm e σp A N k).comp hX

lemma measurable_nextArm (σbar σp δ A : ℝ) (T : ℕ) (u : ℝ) (g : ℕ → ℝ) (t : ℕ) (p : ℕ → α) :
    Measurable fun r ↦ nextArm e σbar σp δ A π T u g t p r := by
  unfold nextArm
  by_cases h0 : ⌊δ * T / Fintype.card α⌋₊ = 0
  · simp only [h0, ite_true]
    exact measurable_const
  · simp only [h0, ite_false]
    have hX := measurable_tableOf t p
    exact Measurable.ite (measurableSet_lt measurable_const
        ((measurable_cycleStart σp A _ _).comp hX))
      ((measurable_stageOneArm e σp A _ t).comp hX)
      (measurable_stageTwoArm e π σbar σp A _ T u g t hX)

lemma measurable_nextArm_hist (σbar σp δ A : ℝ) (T : ℕ) (u : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    Measurable fun h : Hist Unit α ℝ t × Unit ↦
      nextArm e σbar σp δ A π T u g t (histArms e t h.1) (LMLExplore.Bandits.histReward h.1) := by
  have hA : Measurable fun h : Hist Unit α ℝ t × Unit ↦ fun i : Fin t ↦ (h.1 i).action :=
    Measurable.of_eval fun i ↦ Round.measurable_action.comp
      ((measurable_pi_apply i).comp measurable_fst)
  exact measurable_comp_countable (f := fun h : Hist Unit α ℝ t × Unit ↦ fun i : Fin t ↦
      (h.1 i).action) hA
    (g := fun w h ↦ nextArm e σbar σp δ A π T u g t (extendArms e t w)
      (LMLExplore.Bandits.histReward h.1))
    fun w ↦ (measurable_nextArm e π σbar σp δ A T u g t (extendArms e t w)).comp
      ((LMLExplore.Bandits.measurable_histReward t).comp measurable_fst)

end Measurability

/-! ### The learner and its regret -/

variable [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The **policy `SC(δ, A, π°)`** at horizon `T` [INC-P001, Definition `def:sc`] for the value
`z = (u, g)` of its randomization: the deterministic LML learner whose action at the round `t` is
`nextArm`, read from the history of the rounds `< t`. -/
noncomputable def algorithm (σbar σp δ A : ℝ) (π : LimitGame.DiscretePolicy α) (T : ℕ)
    (z : ℝ × (ℕ → ℝ)) : Algorithm Unit α ℝ :=
  Algorithm.deterministic
    (fun t h ↦ nextArm e σbar σp δ A π T z.1 z.2 t (histArms e t h.1)
      (LMLExplore.Bandits.histReward h.1))
    fun t ↦ measurable_nextArm_hist e π σbar σp δ A T z.1 z.2 t

omit [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The law of the randomization `(U, (G_t)_t)` of Screen-Core: `U` uniform on `[0, 1]` (the
randomization of the core), independent of the i.i.d. standard Gaussian variables `G_t` (the noise
added at the round `t` of Stage 2 is `√(w_{c(k)}) G_t`). -/
noncomputable def randomization : Measure (ℝ × (ℕ → ℝ)) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1)

/-- The regret `R_T(SC(δ, A, π°), ν)` of Screen-Core at horizon `T` on the instance `ν` [INC-P001,
Definitions `def:regret`, `def:sc`]: the average over its randomization of the regrets of the
deterministic learners `algorithm e σbar σp δ A π T z`, in `ℝ≥0∞`. -/
noncomputable def expectedRegret (σbar σp δ A : ℝ) (π : LimitGame.DiscretePolicy α)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ) : ℝ≥0∞ :=
  randomizedRegret randomization (algorithm e σbar σp δ A π T) ν T

end ScreenCore

end Incognita.StochasticBandits
