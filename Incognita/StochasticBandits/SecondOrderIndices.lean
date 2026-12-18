/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ExpFamilyClasses
public import LMLExplore.Bandits.AsymptoticallyOptimalUCB
public import LMLExplore.Bandits.MOSS
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-! # Index learners of the second order: levels and indices

The index policies of [INC-P009, Section 3]: `KL-UCB_𝒜` (Algorithm `alg:klucb`), `UCB-2L`
(`alg:ucb2l`), `UCB-A`, `UCB-R` and `KL-UCB-R_𝒜` (`alg:ucbr`), `MA-3` (`alg:ma3`), `UCB-C`
(`alg:ucbc`) and `UCB-P` (`alg:ucbp`). Each of them pulls every arm once, then, at each round, an
arm of largest index, with any tie rule independent of the stacks.

As P007's `IsHoeffdingUCB`, such a learner is a predicate on an LML `Algorithm Unit α ℝ`:
`IsIndexPolicy alg I` says that at every round `n`, after every history `h` of the rounds
`0, …, n - 1`, the policy of `alg` is concentrated on the arms of largest index `I n h`. An arm not
pulled yet has the index `⊤`, so that every arm is pulled once before any is pulled twice; the tie
rule is the policy itself, which depends only on the history and the internal randomization, hence
is independent of the stacks. The paper's round `t + 1` is LML's round `n = t` (rounds from `0`),
after the history of the paper's rounds `1, …, t`: the paper's `N_k(t)` is `pullCount' n h k` and
its level of round `t` is taken at `t = n`.

## Main definitions

* `IsIndexPolicy alg I`: the policy is concentrated on the arms of largest index.
* `gaussianIndex ℓ n h a`: the Gaussian index `μ̂_a + √(2 ℓ(n, N_a) / N_a)` with the level
  `ℓ(t, N)` (`⊤` if `N_a = 0`).
* The levels: `constantLevel β κ T` (`UCB-C`), `anytimeLevel β κ ℓ_min t` (`eq:level`, `UCB-A`),
  `raisedLevel β κ ℓ_min ϑ t n` (`eq:raise`, `UCB-R`, `KL-UCB-R_𝒜`), `ucbpLevel p κ c₀ T n`
  (`UCB-P`), `ma3Plateau` and `ma3Level` (`MA-3`), `ucb2lHighLevel`, `ucb2lDropCount` and
  `ucb2lLevel` (`UCB-2L`).
* `glrIndex 𝔪 a₁ a₂ ℓ n m` (`eq:index-glr`): the restricted index of the family on `[a₁, a₂]`;
  `klIndex 𝔪 a₁ a₂ ℓ n h a` the index of an arm (`⊤` if not pulled).

## Main statements (checks, AGENTS.md §6.4)

* `isIndexPolicy_indexAlgorithm` (witness): LMLExplore's index policy with a measurable index `I`
  satisfies `IsIndexPolicy _ I`; `measurable_gaussianIndex` makes it apply to every Gaussian index,
  and `measurable_klIndex` (from `monotone_glrIndex`: the restricted index is nondecreasing in the
  empirical mean) to the index of `KL-UCB_𝒜` on a segment of natural parameters.
* `gaussianIndex_log_eq_hoeffdingIndex` (known case): with the level `log (t + 1)`, the Gaussian
  index is the index of P007's `UCB`, so that `IsIndexPolicy alg (gaussianIndex …)` is
  `IsHoeffdingUCB alg` (`isIndexPolicy_gaussianIndex_log_iff`).
* `gaussianIndex_eq_ucbFIndex`, `gaussianIndex_eq_mossIndex` (known cases): with the levels
  `log (1 + (t + 1) log² (t + 1))` and `2 log₊ (T / (K N))`, the Gaussian index is the index of
  LMLExplore's `ucbF 1` and `moss 1 T`.
* `anytimeLevel_of_three_le`, `ucb2lHighLevel_eq` (known cases): the anytime level is the paper's
  formula for `t ≥ 3`, and `ucb2lHighLevel T` is the solution of the paper's equation whenever it
  has one.
* `not_isIndexPolicy_const` (exclusion): the learner that always pulls one arm is no index policy
  for an index that is `⊤` exactly at the arms not pulled.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits

namespace Incognita.StochasticBandits

variable {α : Type*} [DecidableEq α] [MeasurableSpace α]

/-! ### Index policies -/

/-- The learner `alg` is an **index policy** for the index `I` [INC-P009, Section 3]: at every
round `n`, after every history `h` of the rounds `0, …, n - 1`, its policy gives mass `1` to the
set of the arms of largest index `I n h`. The tie rule is the policy itself. As in P007's
`IsHoeffdingUCB`, the condition is imposed after every history. -/
def IsIndexPolicy (alg : Algorithm Unit α ℝ) (I : (n : ℕ) → Hist Unit α ℝ n → α → EReal) :
    Prop :=
  ∀ (n : ℕ) (x : Hist Unit α ℝ n × Unit), alg.policy n x {a | ∀ b, I n x.1 b ≤ I n x.1 a} = 1

omit [DecidableEq α] in
/-- **Witness**: LMLExplore's index policy with a measurable index `I` (ties broken by LML's
`argmax`) is an index policy for `I`. -/
lemma isIndexPolicy_indexAlgorithm [Fintype α] [Nonempty α]
    (I : (n : ℕ) → Hist Unit α ℝ n → α → EReal) (hI : ∀ n, Measurable (I n)) :
    IsIndexPolicy (LMLExplore.Bandits.indexAlgorithm (fun n x ↦ I n x.1)
      fun n ↦ (hI n).comp measurable_fst) I := by
  intro n x
  rw [LMLExplore.Bandits.indexAlgorithm_policy, Kernel.deterministic_apply]
  refine Measure.dirac_apply_of_mem fun b ↦ ?_
  exact isMaxOn_iff.mp (isMaxOn_argmax _) b (Set.mem_univ b)

/-- **Exclusion**: with at least two arms, the learner that always pulls `b` is not an index
policy for an index that is `⊤` exactly at the arms not pulled: after one pull of `b`, another arm
has the index `⊤`, and `b` does not. -/
lemma not_isIndexPolicy_const [Nontrivial α] [MeasurableSingletonClass α] (b : α)
    {I : (n : ℕ) → Hist Unit α ℝ n → α → EReal}
    (hI : ∀ n h a, I n h a = ⊤ ↔ pullCount' n h a = 0) :
    ¬ IsIndexPolicy (Algorithm.const (Measure.dirac b) : Algorithm Unit α ℝ) I := by
  intro h
  obtain ⟨c, hcb⟩ := exists_ne b
  let hist : Hist Unit α ℝ 1 := fun _ ↦ ((), b, 0)
  have hb1 : pullCount' 1 hist b = 1 := by simp [pullCount', hist]
  have hc0 : pullCount' 1 hist c = 0 := by simp [pullCount', hist, Ne.symm hcb]
  have hnot : b ∉ {a | ∀ b', I 1 hist b' ≤ I 1 hist a} := by
    intro hmem
    have hle := hmem c
    rw [(hI 1 hist c).mpr hc0, top_le_iff, hI, hb1] at hle
    exact one_ne_zero hle
  have := h 1 (hist, ())
  simp only [Algorithm.const, Kernel.const_apply] at this
  rw [Measure.dirac_apply, Set.indicator_of_notMem hnot] at this
  exact zero_ne_one this

/-! ### The Gaussian index with a level -/

/-- The **Gaussian index with the level `ℓ`** [INC-P009, Section 3]: at the round `n`, after the
history `h`, `⊤` if the arm `a` has not been pulled, and otherwise `μ̂_a + √(2 ℓ(n, N_a) / N_a)`,
where `N_a = pullCount' n h a` and `μ̂_a = empMean' n h a`. The level `ℓ(t, N)` may depend on the
round `t` and on the count `N`. A negative level gives the bonus `0` (Mathlib's `√` of a negative
number); the levels of the paper are positive in the ranges where it uses them. -/
noncomputable def gaussianIndex (ℓ : ℕ → ℕ → ℝ) (n : ℕ) (h : Hist Unit α ℝ n) (a : α) : EReal :=
  if pullCount' n h a = 0 then ⊤ else
    ((empMean' n h a + √(2 * ℓ n (pullCount' n h a) / pullCount' n h a) : ℝ) : EReal)

omit [MeasurableSpace α] in
/-- An arm has the Gaussian index `⊤` if and only if it has not been pulled. -/
lemma gaussianIndex_eq_top_iff {ℓ : ℕ → ℕ → ℝ} {n : ℕ} {h : Hist Unit α ℝ n} {a : α} :
    gaussianIndex ℓ n h a = ⊤ ↔ pullCount' n h a = 0 := by
  by_cases h0 : pullCount' n h a = 0
  · simp [gaussianIndex, h0]
  · simp [gaussianIndex, h0]

lemma measurable_gaussianIndex [MeasurableSingletonClass α] (ℓ : ℕ → ℕ → ℝ) (n : ℕ) :
    Measurable (gaussianIndex (α := α) ℓ n) := by
  refine Measurable.of_eval fun a ↦ ?_
  have hN : Measurable fun h : Hist Unit α ℝ n ↦ (pullCount' n h a : ℝ) :=
    measurable_from_nat.comp (measurable_pullCount' n a)
  have hℓ : Measurable fun h : Hist Unit α ℝ n ↦ ℓ n (pullCount' n h a) :=
    measurable_from_nat.comp (measurable_pullCount' n a)
  simp_rw [gaussianIndex]
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurableSet_singleton 0).preimage (measurable_pullCount' n a)
  · exact Measurable.coe_real_ereal ((measurable_empMean' n a).add
      ((hℓ.const_mul 2).div hN).sqrt)

omit [MeasurableSpace α] in
/-- **Known case**: with the level `log (t + 1)`, the Gaussian index is the index of P007's `UCB`
with a Hoeffding bonus. -/
lemma gaussianIndex_log_eq_hoeffdingIndex :
    gaussianIndex (α := α) (fun t _ ↦ Real.log (t + 1)) = hoeffdingIndex := by
  ext n h a
  simp [gaussianIndex, hoeffdingIndex]

omit [MeasurableSpace α] in
/-- **Known case**: with the level `log (1 + (t + 1) log² (t + 1))`, the Gaussian index is the
index `ucbFIndex 1` of LMLExplore's asymptotically optimal UCB `ucbF 1` [LS, Algorithm 6]. -/
lemma gaussianIndex_eq_ucbFIndex :
    gaussianIndex (α := α) (fun t _ ↦ Real.log (1 + (t + 1) * Real.log (t + 1) ^ 2)) =
      LMLExplore.Bandits.ucbFIndex 1 := by
  ext n h a
  simp [gaussianIndex, LMLExplore.Bandits.ucbFIndex_def]

omit [MeasurableSpace α] in
/-- **Known case**: with the level `2 log₊ (T / (K N))` at the horizon `T`, `K` arms and the count
`N`, the Gaussian index is the index `mossIndex 1 T` of LMLExplore's MOSS [LS, Algorithm 7], the
branch of the level of `MA-3` of the type of MOSS. -/
lemma gaussianIndex_eq_mossIndex [Fintype α] (T : ℕ) :
    gaussianIndex (α := α)
        (fun _ N ↦ 2 * Real.posLog (T / (Fintype.card α * N))) =
      LMLExplore.Bandits.mossIndex 1 T := by
  ext n h a
  simp only [gaussianIndex, LMLExplore.Bandits.mossIndex_def, NNReal.coe_one, mul_one]
  congr 4
  ring

/-- **Known case**: an index policy for the Gaussian index with the level `log (t + 1)` is P007's
`UCB` with a Hoeffding bonus. -/
lemma isIndexPolicy_gaussianIndex_log_iff {alg : Algorithm Unit α ℝ} :
    IsIndexPolicy alg (gaussianIndex fun t _ ↦ Real.log (t + 1)) ↔ IsHoeffdingUCB alg := by
  rw [gaussianIndex_log_eq_hoeffdingIndex]
  rfl

/-! ### The levels -/

/-- The constant level of `UCB-C` and `KL-UCB_𝒜` at the horizon `T` [INC-P009, Algorithms
`alg:ucbc` and `alg:klucb`]: `log T - β log log T - κ` (`β = 3/2` for `KL-UCB_𝒜`). -/
noncomputable def constantLevel (β κ : ℝ) (T : ℕ) : ℝ :=
  Real.log T - β * Real.log (Real.log T) - κ

/-- The anytime level of round `t` [INC-P009, (`eq:level`)]:
`max {ℓ_min, log t - β log log t - κ}` for `t ≥ 3`, and the value at `3` for `t < 3` (the paper sets
`ℓ(1) = ℓ(2) = ℓ(3)`; the value at `t = 0` is never used, the index of an arm not pulled being
`⊤`). -/
noncomputable def anytimeLevel (β κ ℓmin : ℝ) (t : ℕ) : ℝ :=
  max ℓmin (Real.log (max t 3 : ℕ) - β * Real.log (Real.log (max t 3 : ℕ)) - κ)

/-- **Known case**: for `t ≥ 3`, the anytime level is `max {ℓ_min, log t - β log log t - κ}`. -/
lemma anytimeLevel_of_three_le {β κ ℓmin : ℝ} {t : ℕ} (ht : 3 ≤ t) :
    anytimeLevel β κ ℓmin t = max ℓmin (Real.log t - β * Real.log (Real.log t) - κ) := by
  rw [anytimeLevel, max_eq_left ht]

/-- The raised level of round `t` at the count `n` [INC-P009, (`eq:raise`)]:
`ℓ(t) + ϑ log₊(ℓ(t) / n)`, with Mathlib's `Real.posLog` for `log₊ x = max {log x, 0}`. -/
noncomputable def raisedLevel (β κ ℓmin ϑ : ℝ) (t n : ℕ) : ℝ :=
  anytimeLevel β κ ℓmin t + ϑ * Real.posLog (anytimeLevel β κ ℓmin t / n)

/-- The level of `UCB-P` at the horizon `T` and the count `n` [INC-P009, Algorithm `alg:ucbp`]:
`min {log T, log T - (3/2 + p) log log T - κ + c₀ log T / n}`. -/
noncomputable def ucbpLevel (p κ c₀ : ℝ) (T n : ℕ) : ℝ :=
  min (Real.log T) (Real.log T - (3 / 2 + p) * Real.log (Real.log T) - κ + c₀ * Real.log T / n)

/-- The plateau of `MA-3` at the horizon `T` [INC-P009, Section `sec:ma3`]:
`ℓ_T = max {c_M + 1/2, log T - (3/2) log log T - log₊ log log T - y}`, `y` the shift. -/
noncomputable def ma3Plateau (cM y : ℝ) (T : ℕ) : ℝ :=
  max (cM + 1 / 2)
    (Real.log T - 3 / 2 * Real.log (Real.log T) - Real.posLog (Real.log (Real.log T)) - y)

/-- The level of `MA-3` at the horizon `T`, with `K` arms, at the count `n` [INC-P009, Section
`sec:ma3`]: the smaller of the raised plateau `ℓ_T + ϑ log₊(ℓ_T / n)` and of the branch
`c_M + log(1 + T / (k_M K n)) + γ log(1 + min {log(1 + T / (k_M K n)), Y₀})`. -/
noncomputable def ma3Level (kM cM γ Y₀ y ϑ : ℝ) (K T n : ℕ) : ℝ :=
  min (ma3Plateau cM y T + ϑ * Real.posLog (ma3Plateau cM y T / n))
    (cM + Real.log (1 + T / (kM * K * n)) +
      γ * Real.log (1 + min (Real.log (1 + T / (kM * K * n))) Y₀))

/-- The function `ℓ ↦ T e^{-ℓ} / (4 √π ℓ^{3/2})` of the high level of `UCB-2L`. -/
noncomputable def ucb2lFun (T : ℕ) (ℓ : ℝ) : ℝ :=
  T * Real.exp (-ℓ) / (4 * √Real.pi * ℓ ^ (3 / 2 : ℝ))

/-- The lower end `log log T - 4 log log log T` of the range of the high level of `UCB-2L`. -/
noncomputable def ucb2lDrop (T : ℕ) : ℝ :=
  Real.log (Real.log T) - 4 * Real.log (Real.log (Real.log T))

/-- The high level `ℓ_h` of `UCB-2L` at the horizon `T` [INC-P009, Section 3, the two-level
index]: the solution, larger than `ucb2lDrop T = log log T - 4 log log log T`, of
`T e^{-ℓ} / (4 √π ℓ^{3/2}) = log log T - 4 log log log T - 1`. The left-hand side is decreasing in
`ℓ > 0`, so the solution is the infimum of the `ℓ > ucb2lDrop T` at which it is at most the
right-hand side; this is the definition, which gives the solution whenever it exists (for `log T`
large enough, as the paper requires) and a junk value otherwise. -/
noncomputable def ucb2lHighLevel (T : ℕ) : ℝ :=
  sInf {ℓ | ucb2lDrop T < ℓ ∧ ucb2lFun T ℓ ≤ ucb2lDrop T - 1}

/-- **Known case**: whenever the equation of `ℓ_h` has a solution `ℓ₀ > log log T - 4 log log log T`
(and this lower end is nonnegative), `ucb2lHighLevel T` is that solution, as in the paper: the
left-hand side `ucb2lFun T` is decreasing on `(0, ∞)`. -/
lemma ucb2lHighLevel_eq {T : ℕ} (hT : 0 < T) (hdrop : 0 ≤ ucb2lDrop T) {ℓ₀ : ℝ}
    (hℓ₀ : ucb2lDrop T < ℓ₀) (heq : ucb2lFun T ℓ₀ = ucb2lDrop T - 1) :
    ucb2lHighLevel T = ℓ₀ := by
  have hanti : ∀ ℓ, 0 < ℓ → ℓ < ℓ₀ → ucb2lFun T ℓ₀ < ucb2lFun T ℓ := by
    intro ℓ hℓ hlt
    have h1 : Real.exp (-ℓ₀) < Real.exp (-ℓ) := Real.exp_lt_exp.mpr (by linarith)
    have h2 : ℓ ^ (3 / 2 : ℝ) < ℓ₀ ^ (3 / 2 : ℝ) := Real.rpow_lt_rpow hℓ.le hlt (by norm_num)
    have hpos : 0 < ℓ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hℓ _
    have hpos₀ : 0 < ℓ₀ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (hℓ.trans hlt) _
    have hc : 0 < 4 * √Real.pi := by positivity
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    have key : Real.exp (-ℓ₀) * ℓ ^ (3 / 2 : ℝ) < Real.exp (-ℓ) * ℓ₀ ^ (3 / 2 : ℝ) :=
      mul_lt_mul'' h1 h2 (Real.exp_pos _).le hpos.le
    have key' := mul_lt_mul_of_pos_left key (mul_pos hT' hc)
    rw [ucb2lFun, ucb2lFun, div_lt_div_iff₀ (by positivity) (by positivity)]
    calc (T : ℝ) * Real.exp (-ℓ₀) * (4 * √Real.pi * ℓ ^ (3 / 2 : ℝ))
        = T * (4 * √Real.pi) * (Real.exp (-ℓ₀) * ℓ ^ (3 / 2 : ℝ)) := by ring
      _ < T * (4 * √Real.pi) * (Real.exp (-ℓ) * ℓ₀ ^ (3 / 2 : ℝ)) := key'
      _ = T * Real.exp (-ℓ) * (4 * √Real.pi * ℓ₀ ^ (3 / 2 : ℝ)) := by ring
  refine IsLeast.csInf_eq ⟨⟨hℓ₀, heq.le⟩, fun ℓ hℓ ↦ ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have := hanti ℓ (hdrop.trans_lt hℓ.1) hlt
  linarith [hℓ.2]

/-- The count at which the level of `UCB-2L` drops [INC-P009, Section 3]:
`n₁ = ⌊ℓ_h (ℓ_h - log log T + 4 log log log T) / (2 log log log T)²⌋`. -/
noncomputable def ucb2lDropCount (T : ℕ) : ℕ :=
  ⌊ucb2lHighLevel T * (ucb2lHighLevel T - ucb2lDrop T) /
    (2 * Real.log (Real.log (Real.log T))) ^ 2⌋₊

/-- The level of `UCB-2L` at the horizon `T` and the count `n` [INC-P009, Algorithm `alg:ucb2l`]:
`ℓ_h` for `n ≤ n₁`, and `ℓ_h - log log T + 4 log log log T` beyond. -/
noncomputable def ucb2lLevel (T n : ℕ) : ℝ :=
  if n ≤ ucb2lDropCount T then ucb2lHighLevel T else ucb2lHighLevel T - ucb2lDrop T

/-! ### The restricted index of an exponential family -/

/-- The **restricted index** of the exponential family of `𝔪` on `𝒜 = [a₁, a₂]`, for `n` samples
of mean `m` and the level `ℓ` [INC-P009, (`eq:index-glr`)]:
`max {λ ∈ 𝒜 : n sup_{t ∈ [a₁, λ]} [(t - λ) m - ψ(t) + ψ(λ)] ≤ ℓ}`, with `ψ = cgf id 𝔪`. The maximum
is `sSup` and the supremum over `[a₁, λ]` an indexed supremum over the subtype. -/
noncomputable def glrIndex (𝔪 : Measure ℝ) (a₁ a₂ ℓ : ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  sSup {l ∈ Set.Icc a₁ a₂ |
    n * (⨆ t : Set.Icc a₁ l, ((t - l) * m - cgf id 𝔪 t + cgf id 𝔪 l)) ≤ ℓ}

/-- The index of `KL-UCB_𝒜` and `KL-UCB-R_𝒜` [INC-P009, Algorithms `alg:klucb` and `alg:klucbr`] at
the round `n`, after the history `h`, with the level `ℓ(t, N)`: `⊤` if the arm `a` has not been
pulled, and otherwise the restricted index `glrIndex 𝔪 a₁ a₂ (ℓ(n, N_a)) N_a μ̂_a`. -/
noncomputable def klIndex (𝔪 : Measure ℝ) (a₁ a₂ : ℝ) (ℓ : ℕ → ℕ → ℝ) (n : ℕ)
    (h : Hist Unit α ℝ n) (a : α) : EReal :=
  if pullCount' n h a = 0 then ⊤ else
    ((glrIndex 𝔪 a₁ a₂ (ℓ n (pullCount' n h a)) (pullCount' n h a) (empMean' n h a) : ℝ) : EReal)

omit [MeasurableSpace α] in
/-- An arm has the restricted index `⊤` if and only if it has not been pulled. -/
lemma klIndex_eq_top_iff {𝔪 : Measure ℝ} {a₁ a₂ : ℝ} {ℓ : ℕ → ℕ → ℝ} {n : ℕ}
    {h : Hist Unit α ℝ n} {a : α} :
    klIndex 𝔪 a₁ a₂ ℓ n h a = ⊤ ↔ pullCount' n h a = 0 := by
  by_cases h0 : pullCount' n h a = 0
  · simp [klIndex, h0]
  · simp [klIndex, h0]

omit [DecidableEq α] [MeasurableSpace α] in
/-- On a segment `[a₁, a₂]` of natural parameters, the restricted index is nondecreasing in the
empirical mean `m`: for `t ≤ λ`, `(t - λ) m` decreases in `m`, so every condition
`n sup_{t ∈ [a₁, λ]} [(t - λ) m - ψ(t) + ψ(λ)] ≤ ℓ` is easier for a larger mean. The set of the `λ`
satisfying it contains `a₁` as soon as it is not empty (its supremum is at least `0`, at `t = λ`),
so it is empty for every mean or for none. -/
lemma monotone_glrIndex {𝔪 : Measure ℝ} {a₁ a₂ : ℝ}
    (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) (ℓ : ℝ) (n : ℕ) :
    Monotone (glrIndex 𝔪 a₁ a₂ ℓ n) := by
  set f : ℝ → ℝ → ℝ → ℝ := fun m l t ↦ (t - l) * m - cgf id 𝔪 t + cgf id 𝔪 l with hf
  have hbdd : ∀ m, ∀ l ∈ Set.Icc a₁ a₂, BddAbove (Set.range fun t : Set.Icc a₁ l ↦ f m l t) := by
    intro m l hl
    have hc : ContinuousOn (f m l) (Set.Icc a₁ l) :=
      (((continuousOn_id.sub continuousOn_const).mul continuousOn_const).sub
        (analyticOn_cgf.continuousOn.mono
          ((Set.Icc_subset_Icc le_rfl hl.2).trans hA))).add continuousOn_const
    rw [← Set.image_eq_range]
    exact (isCompact_Icc.image_of_continuousOn hc).bddAbove
  have hzero : ∀ m, ∀ l ∈ Set.Icc a₁ a₂, 0 ≤ ⨆ t : Set.Icc a₁ l, f m l t := fun m l hl ↦
    (le_ciSup (hbdd m l hl) ⟨l, hl.1, le_rfl⟩).trans_eq' (by simp [hf])
  have hmono : ∀ m m', m ≤ m' → ∀ l ∈ Set.Icc a₁ a₂,
      (⨆ t : Set.Icc a₁ l, f m' l t) ≤ ⨆ t : Set.Icc a₁ l, f m l t := by
    intro m m' hm l hl
    have : Nonempty (Set.Icc a₁ l) := ⟨⟨l, hl.1, le_rfl⟩⟩
    refine ciSup_mono (hbdd m l hl) fun t ↦ ?_
    have := mul_le_mul_of_nonpos_left hm (sub_nonpos.mpr t.prop.2)
    simp only [hf]
    linarith
  have hfirst : ∀ m, a₁ ≤ a₂ → (⨆ t : Set.Icc a₁ a₁, f m a₁ t) = 0 := by
    intro m _
    have : Nonempty (Set.Icc a₁ a₁) := ⟨⟨a₁, le_rfl, le_rfl⟩⟩
    have hc : (fun t : Set.Icc a₁ a₁ ↦ f m a₁ t) = fun _ ↦ 0 := by
      ext t
      rw [le_antisymm t.prop.2 t.prop.1]
      simp [hf]
    rw [hc, ciSup_const]
  intro m m' hm
  simp only [glrIndex]
  change sSup {l ∈ Set.Icc a₁ a₂ | n * (⨆ t : Set.Icc a₁ l, f m l t) ≤ ℓ} ≤
    sSup {l ∈ Set.Icc a₁ a₂ | n * (⨆ t : Set.Icc a₁ l, f m' l t) ≤ ℓ}
  have hsub : {l ∈ Set.Icc a₁ a₂ | n * (⨆ t : Set.Icc a₁ l, f m l t) ≤ ℓ} ⊆
      {l ∈ Set.Icc a₁ a₂ | n * (⨆ t : Set.Icc a₁ l, f m' l t) ≤ ℓ} := fun l hl ↦
    ⟨hl.1, (mul_le_mul_of_nonneg_left (hmono m m' hm l hl.1) (Nat.cast_nonneg n)).trans hl.2⟩
  rcases Set.eq_empty_or_nonempty {l ∈ Set.Icc a₁ a₂ | n * (⨆ t : Set.Icc a₁ l, f m l t) ≤ ℓ}
    with hempty | hne
  · have hempty' : {l ∈ Set.Icc a₁ a₂ | n * (⨆ t : Set.Icc a₁ l, f m' l t) ≤ ℓ} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun l hl ↦ ?_
      have hℓ : 0 ≤ ℓ := (mul_nonneg (Nat.cast_nonneg n) (hzero m' l hl.1)).trans hl.2
      have hle : a₁ ≤ a₂ := hl.1.1.trans hl.1.2
      refine (Set.eq_empty_iff_forall_notMem.mp hempty) a₁ ⟨⟨le_rfl, hle⟩, ?_⟩
      rw [hfirst m hle, mul_zero]
      exact hℓ
    rw [hempty, hempty']
  · exact csSup_le_csSup ⟨a₂, fun l hl ↦ hl.1.2⟩ hne hsub

/-- On a segment `[a₁, a₂]` of natural parameters, the index of `KL-UCB_𝒜` is a measurable
function of the history, so that LMLExplore's `indexAlgorithm` gives a learner of this index. -/
lemma measurable_klIndex [MeasurableSingletonClass α] {𝔪 : Measure ℝ} {a₁ a₂ : ℝ}
    (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) (ℓ : ℕ → ℕ → ℝ) (n : ℕ) :
    Measurable (klIndex (α := α) 𝔪 a₁ a₂ ℓ n) := by
  refine Measurable.of_eval fun a ↦ ?_
  have hg : Measurable fun p : ℕ × ℝ ↦ glrIndex 𝔪 a₁ a₂ (ℓ n p.1) p.1 p.2 :=
    measurable_from_prod_countable_right fun k ↦ (monotone_glrIndex hA (ℓ n k) k).measurable
  have hp : Measurable fun h : Hist Unit α ℝ n ↦ (pullCount' n h a, empMean' n h a) :=
    (measurable_pullCount' n a).prodMk (measurable_empMean' n a)
  have hh := hg.comp hp
  simp only [Function.comp_def] at hh
  simp_rw [klIndex]
  refine Measurable.ite ?_ measurable_const ?_
  · exact (measurableSet_singleton 0).preimage (measurable_pullCount' n a)
  · exact hh.coe_real_ereal

end Incognita.StochasticBandits
