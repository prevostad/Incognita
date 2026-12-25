/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.EmpiricalArms

/-! # The learner NAP (net and plan)

The learner `NAP` of [INC-P015, Definitions `def:nap` and `def:schedule`], as a deterministic LML
algorithm on a grid `g`. At the end `t_ℓ` of a batch it computes a leader and, for every other arm,
a target: the largest of two **nets** (a power of the round, reduced by the evidence against the
arm) and two **plans** (the first-order cost). In batch `ℓ + 1` it raises each count to its target
and pulls the leader the rest of the time. The parameters are two sequences `β ω : ℕ → ℝ`, the pair
`(β ℓ, ω ℓ)` being used at `t_ℓ` (the scheduled `NAP`); the paper's `NAP(β, ω)` has constant
sequences.

**Rounds are numbered from `0`** (LML, [INC-P006]): the paper's round `t` is the round `n = t - 1`,
whose policy sees the history `h` of the rounds `0, …, n - 1`. The paper's `N_c(t - 1)` is
`pullCount' n h c`, its `N_c(t_ℓ)` is `HY.count h (t ℓ) c` and its `μ̂_c(t_ℓ)` is
`HY.pseudoMean 0 h (t ℓ) c`, which is `0` for an arm without pull.

## Main definitions

* `NAP.batchCount`, `NAP.batchMean`: the counts `m_{c,j}` and the means `X̄_{c,j}` of a batch.
* `NAP.information`: `D_ℓ(u)`; `NAP.dispersion`: `W_ℓ`, its value at the empirical means.
* `NAP.effSize`, `NAP.leader`, `NAP.evidence`, `NAP.separation`: `H_ℓ`, `b_ℓ`, `I_ℓ`, `S_ℓ`.
* `NAP.net`, `NAP.budget`, `NAP.plan`, `NAP.target`: the nets, the plans and the target.
* `NAP.next`, `nap`: the arm pulled at a round, and the learner.

## Main statements (checks)

* `NAP.dispersion_one`: there is no dispersion after one batch.
* `NAP.leader_eq_bestSampled`: the leader is P014's best sampled arm for the net size `0`.
* `NAP.natCast_lt_net_iff`, `NAP.plan_equation`: the two remarks of the paper on nets and plans;
  `NAP.plan_of_budget_nonpos`, `NAP.plan_of_separation_le`: the conventions `0/0` and `c/0`.
* `NAP.next_of_lt`, `NAP.next_of_exists`, `NAP.next_of_forall_not`: the three cases of the rule.
* `infoModel_nap`: for sequences that do not depend on the grid, the family is in `𝓜_0`;
  `isBatched_nap`: the learner is batched on its grid.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

namespace Incognita.BatchedBandits

variable {K : ℕ}

namespace NAP

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-! ### Statistics of the batches -/

/-- `1` if the round `i` is in batch `j` and pulled the arm `c`, `0` otherwise. -/
noncomputable def batchInd (g : Grid K) (h : Hist Unit α ℝ n) (j : ℕ) (c : α) (i : Fin n) : ℝ :=
  if g.t (j - 1) ≤ i ∧ (i : ℕ) < g.t j ∧ (h i).action = c then 1 else 0

/-- The number `m_{c,j}` of pulls of `c` in batch `j ≥ 1`, in `ℝ` [INC-P015, Section
`sec:upper`, statistics]. -/
noncomputable def batchCount (g : Grid K) (h : Hist Unit α ℝ n) (j : ℕ) (c : α) : ℝ :=
  ∑ i, batchInd g h j c i

/-- The mean `X̄_{c,j}` of the rewards of `c` in batch `j ≥ 1`, `0` if there is none [INC-P015,
Section `sec:upper`, statistics]. -/
noncomputable def batchMean (g : Grid K) (h : Hist Unit α ℝ n) (j : ℕ) (c : α) : ℝ :=
  (∑ i, batchInd g h j c i * (h i).feedback) / batchCount g h j c

/-- The **information** of the batch means against the vector of means `u`,
`D_ℓ(u) = ½ ∑_c ∑_{j ≤ ℓ} m_{c,j} (X̄_{c,j} - u_c)²` [INC-P015, Definition `def:noise`]. The noise
`Z_ℓ` of the paper is its value at the true means. -/
noncomputable def information [Fintype α] (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) (u : α → ℝ) :
    ℝ :=
  1 / 2 * ∑ c, ∑ j ∈ Finset.Icc 1 ℓ, batchCount g h j c * (batchMean g h j c - u c) ^ 2

/-- The **dispersion** `W_ℓ = ½ ∑_c ∑_{j ≤ ℓ} m_{c,j} (X̄_{c,j} - μ̂_c(t_ℓ))²` [INC-P015, Section
`sec:upper`, dispersion]: the information against the empirical means. -/
noncomputable def dispersion [Fintype α] (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) : ℝ :=
  information g ℓ h (HY.pseudoMean 0 h (g.t ℓ))

/-- The **effective sample size** `H_ℓ(a, c) = N_a N_c / (N_a + N_c)` for comparing two arms, with
the counts at `t_ℓ` [INC-P015, Section `sec:upper`, dispersion]. -/
noncomputable def effSize (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) (a c : α) : ℝ :=
  (HY.count h (g.t ℓ) a : ℝ) * HY.count h (g.t ℓ) c /
    (HY.count h (g.t ℓ) a + HY.count h (g.t ℓ) c)

/-- The **evidence** `I_ℓ(a) = W_ℓ + max_c ½ H_ℓ(a, c) (μ̂_c - μ̂_a)_+²` against "`a` is an optimal
arm" [INC-P015, Section `sec:upper`, evidence]. -/
noncomputable def evidence [Fintype α] (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) (a : α) : ℝ :=
  dispersion g ℓ h + ⨆ c, 1 / 2 * effSize g ℓ h a c *
    max (HY.pseudoMean 0 h (g.t ℓ) c - HY.pseudoMean 0 h (g.t ℓ) a) 0 ^ 2

/-- The **net** of degree `r` and level `lam` at the round `s`,
`exp((lam log s - I_ℓ(a))_+ / r)` [INC-P015, Section `sec:upper`, net]. The round `s` is real: the
paper also uses the nets and the plans at `t_{ℓ+1} / 2`. -/
noncomputable def net [Fintype α] (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) (a : α)
    (s r lam : ℝ) : ℝ :=
  Real.exp (1 / r * max (lam * Real.log s - evidence g ℓ h a) 0)

/-- The **budget** `B_ℓ(s; r, lam) = lam x_ℓ log s - (1 + r) W_ℓ` of a plan [INC-P015, Section
`sec:upper`, plan]; `x_ℓ` is `g.ratio ℓ`, which reads the ends `t_1, …, t_ℓ` only. -/
noncomputable def budget [Fintype α] (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) (s r lam : ℝ) :
    ℝ :=
  lam * g.ratio ℓ * Real.log s - (1 + r) * dispersion g ℓ h

/-- The second term `N_a(t_ℓ) max(log s, 1)²` of a plan: the largest growth of a count. -/
noncomputable def planCap (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) (a : α) (s : ℝ) : ℝ :=
  HY.count h (g.t ℓ) a * max (Real.log s) 1 ^ 2

/-- The smallest power of `2` that is at least the paper's round `t = n + 1` [INC-P015, Algorithm
`alg:nap`]. It is the value of Lean core's `Nat.nextPowerOfTwo (n + 1)`, written with `Nat.clog`,
for which Mathlib has the order lemmas (`roundPow_le_iff`). -/
def roundPow (n : ℕ) : ℕ := 2 ^ Nat.clog 2 (n + 1)

section Leader

variable [Nonempty α]

/-- The **leader** `b_ℓ` [INC-P015, Section `sec:upper`, statistics]: the arm with the largest
empirical mean at `t_ℓ`, the first one in the order `e` in case of ties. It is the case of the net
size `0` of P014's `bestSampled` (`leader_eq_bestSampled`). -/
noncomputable def leader (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) : α :=
  firstArgmax e (HY.pseudoMean 0 h (g.t ℓ))

/-- The **separation** from the leader, `S_ℓ(a) = ½ H_ℓ(a, b_ℓ) (μ̂_{b_ℓ} - μ̂_a)²` [INC-P015,
Section `sec:upper`, evidence]. -/
noncomputable def separation (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) (a : α) :
    ℝ :=
  1 / 2 * effSize g ℓ h a (leader e g ℓ h) *
    (HY.pseudoMean 0 h (g.t ℓ) (leader e g ℓ h) - HY.pseudoMean 0 h (g.t ℓ) a) ^ 2

variable [Fintype α]

/-- The numerator `r H_ℓ(a, b_ℓ) B_+` of the first term of a plan. -/
noncomputable def planNum (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n)
    (a : α) (s r lam : ℝ) : ℝ :=
  r * effSize g ℓ h a (leader e g ℓ h) * max (budget g ℓ h s r lam) 0

/-- The denominator `((1 + r) S_ℓ(a) - B)_+` of the first term of a plan. -/
noncomputable def planDen (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n)
    (a : α) (s r lam : ℝ) : ℝ :=
  max ((1 + r) * separation e g ℓ h a - budget g ℓ h s r lam) 0

/-- The **plan** of degree `r` and level `lam` at the round `s` [INC-P015, (`eq:plan`)]: the minimum
of `planNum / planDen` and `planCap`, with the paper's conventions `0 / 0 = 0` and `c / 0 = ∞` for
`c > 0`, written out since `c / 0 = 0` in Lean. The numerator is nonnegative for `r > 0`. -/
noncomputable def plan (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n)
    (a : α) (s r lam : ℝ) : ℝ :=
  if planNum e g ℓ h a s r lam = 0 then 0
  else if planDen e g ℓ h a s r lam = 0 then planCap g ℓ h a s
  else min (planNum e g ℓ h a s r lam / planDen e g ℓ h a s r lam) (planCap g ℓ h a s)

/-- The **target** `T_ℓ(a, s)` for the parameters `(b, w)` [INC-P015, Section `sec:upper`,
target]: the largest of a net and a plan of degree `b`, for the uniformity over the gap, and of a
net and a plan of degree `1/2`, for the worst-case regret. As in the paper, the level
`(1 + w) x_ℓ` of the first plan is multiplied by `x_ℓ` once more in its budget. -/
noncomputable def target (e : Fin K ≃ α) (g : Grid K) (b w : ℝ) (ℓ : ℕ)
    (h : Hist Unit α ℝ n) (a : α) (s : ℝ) : ℝ :=
  max (max (net g ℓ h a s b ((1 + w / 4) * g.ratio ℓ))
      (plan e g ℓ h a s b ((1 + w) * g.ratio ℓ)))
    (max (net g ℓ h a s (1 / 2) (1 / 2 - w / 8)) (plan e g ℓ h a s (1 / 2) (1 / 2)))

/-- The arm `a` is **below its target** at the round `n` (the paper's `t = n + 1`), in batch
`ℓ + 1`: `a ≠ b_ℓ` and `N_a(t - 1) < min(T_ℓ(a, s), s / (4 K))`, `s = roundPow n` [INC-P015,
Algorithm `alg:nap`]. -/
def IsBelowTarget (e : Fin K ≃ α) (g : Grid K) (b w : ℝ) (ℓ : ℕ)
    (h : Hist Unit α ℝ n) (a : α) : Prop :=
  a ≠ leader e g ℓ h ∧
    (pullCount' n h a : ℝ) < min (target e g b w ℓ h a (roundPow n)) (roundPow n / (4 * K))

open Classical in
/-- The arm pulled by the scheduled `NAP` on the grid `g` at the round `n` (the paper's
`t = n + 1`), from the history `h` of the rounds `0, …, n - 1` [INC-P015, Algorithm `alg:nap`]:
* batch 1 (`n < t 1`): the arms in turn, in the order `e` (`roundRobinArm e n`);
* batch `ℓ + 1`, `ℓ = g.batchOf n - 1 ≥ 1`: the first arm `a ≠ b_ℓ` below its target for the
  parameters `(β ℓ, ω ℓ)` if there is one, and the leader `b_ℓ` otherwise.
The first arm satisfying a condition is the first maximiser of its indicator. -/
noncomputable def next (e : Fin K ≃ α) (g : Grid K) (β ω : ℕ → ℝ) (n : ℕ)
    (h : Hist Unit α ℝ n) : α :=
  if n < g.t 1 then roundRobinArm e n
  else if ∃ a, IsBelowTarget e g (β (g.batchOf n - 1)) (ω (g.batchOf n - 1))
      (g.batchOf n - 1) h a then
    firstArgmax e fun a ↦ if IsBelowTarget e g (β (g.batchOf n - 1)) (ω (g.batchOf n - 1))
      (g.batchOf n - 1) h a then 1 else 0
  else leader e g (g.batchOf n - 1) h

end Leader

/-! ### Checks of the statistics -/

lemma batchInd_eq_sub (g : Grid K) (h : Hist Unit α ℝ n) (j : ℕ) (c : α) (i : Fin n) :
    batchInd g h j c i = HY.ind h (g.t j) c i - HY.ind h (g.t (j - 1)) c i := by
  have hle : g.t (j - 1) ≤ g.t j := g.strictMono.monotone (Nat.sub_le j 1)
  unfold batchInd HY.ind
  by_cases hc : (h i).action = c
  · rcases lt_or_ge (i : ℕ) (g.t (j - 1)) with h1 | h1
    · simp [hc, h1, not_le.mpr h1, h1.trans_le hle]
    · simp [hc, h1, not_lt.mpr h1]
  · simp [hc]

/-- **Known case**: the count of a batch is the difference of the counts at its two ends. -/
lemma batchCount_eq_sub (g : Grid K) (h : Hist Unit α ℝ n) (j : ℕ) (c : α) :
    batchCount g h j c = (HY.count h (g.t j) c : ℝ) - HY.count h (g.t (j - 1)) c := by
  simp only [batchCount, batchInd_eq_sub, Finset.sum_sub_distrib, HY.count_eq_sum_ind]

lemma batchCount_nonneg (g : Grid K) (h : Hist Unit α ℝ n) (j : ℕ) (c : α) :
    0 ≤ batchCount g h j c :=
  Finset.sum_nonneg fun i _ ↦ by unfold batchInd; split_ifs <;> norm_num

lemma effSize_nonneg (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) (a c : α) :
    0 ≤ effSize g ℓ h a c := by
  unfold effSize
  positivity

/-- **Known case**: the mean of the first batch is the empirical mean at `t_1`. -/
lemma batchMean_one (g : Grid K) (h : Hist Unit α ℝ n) (c : α) :
    batchMean g h 1 c = HY.pseudoMean 0 h (g.t 1) c := by
  have h0 : ∀ i, batchInd g h 1 c i = HY.ind h (g.t 1) c i := fun i ↦ by
    rw [batchInd_eq_sub]
    simp [HY.ind, g.t_zero]
  simp only [batchMean, batchCount, h0, HY.pseudoMean, HY.count_eq_sum_ind, add_zero]

/-- **Known case**: after one batch there is no dispersion. -/
lemma dispersion_one [Fintype α] (g : Grid K) (h : Hist Unit α ℝ n) : dispersion g 1 h = 0 := by
  simp [dispersion, information, batchMean_one]

/-- **Known case**: the leader is P014's best sampled arm at the cutoff `t_ℓ` for the net size `0`,
which every arm satisfies. It is thus also P014's `TwoAhead.leader e g (fun _ ↦ 0) ℓ h`, which is by
definition the right-hand side. -/
lemma leader_eq_bestSampled [Nonempty α] (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ)
    (h : Hist Unit α ℝ n) : leader e g ℓ h = bestSampled e h (g.t ℓ) 0 := by
  simp [leader, bestSampled]

/-- **Known case**: `2 ^ i = roundPow n` is the smallest power of `2` with `t = n + 1 ≤ 2 ^ i`. -/
lemma roundPow_le_iff (n i : ℕ) : roundPow n ≤ 2 ^ i ↔ n + 1 ≤ 2 ^ i := by
  rw [roundPow, Nat.pow_le_pow_iff_right (by norm_num), Nat.clog_le_iff_le_pow (by norm_num)]

/-- **Known case** (the remark after the definition of the net): for an arm pulled at least once,
the count is below the net if and only if `r log N + I_ℓ(a) < lam log s`. -/
lemma natCast_lt_net_iff [Fintype α] (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) (a : α)
    (s lam : ℝ) {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) < net g ℓ h a s r lam ↔ r * Real.log N + evidence g ℓ h a < lam * Real.log s := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ r * Real.log N := mul_nonneg hr.le (Real.log_nonneg hN')
  rw [net, ← Real.log_lt_iff_lt_exp (by linarith), one_div, inv_mul_eq_div, lt_div_iff₀ hr,
    mul_comm (Real.log _), lt_max_iff]
  constructor
  · rintro (h1 | h1) <;> linarith
  · exact fun h1 ↦ Or.inl (by linarith)

section Plan

variable [Nonempty α] [Fintype α] (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) (a : α)

/-- **Known case** (the convention `0 / 0 = 0`): a plan without budget is `0`. -/
lemma plan_of_budget_nonpos {s r lam : ℝ} (hB : budget g ℓ h s r lam ≤ 0) :
    plan e g ℓ h a s r lam = 0 := by
  simp [plan, planNum, max_eq_right hB]

/-- **Known case** (the convention `c / 0 = ∞`): when the budget is positive and at least
`(1 + r) S_ℓ(a)`, the plan is its second term. -/
lemma plan_of_separation_le {s r lam : ℝ} (hr : 0 < r)
    (hH : 0 < effSize g ℓ h a (leader e g ℓ h)) (hB : 0 < budget g ℓ h s r lam)
    (hS : (1 + r) * separation e g ℓ h a ≤ budget g ℓ h s r lam) :
    plan e g ℓ h a s r lam = planCap g ℓ h a s := by
  have h1 : planNum e g ℓ h a s r lam ≠ 0 := by
    unfold planNum
    positivity
  have h2 : planDen e g ℓ h a s r lam = 0 := max_eq_right (by linarith)
  rw [plan, ite_eq_right h1, ite_eq_left h2]

/-- **Known case** (the remark after (`eq:plan`)): when `0 < B < (1 + r) S_ℓ(a)`, the first term
`m` of the plan is the solution of `(1 + r) S_ℓ(a) / (1 + r H_ℓ(a, b_ℓ) / m) = B`. -/
lemma plan_equation {s r lam : ℝ} (hr : 0 < r) (hH : 0 < effSize g ℓ h a (leader e g ℓ h))
    (hB : 0 < budget g ℓ h s r lam)
    (hS : budget g ℓ h s r lam < (1 + r) * separation e g ℓ h a) :
    (1 + r) * separation e g ℓ h a / (1 + r * effSize g ℓ h a (leader e g ℓ h) /
      (planNum e g ℓ h a s r lam / planDen e g ℓ h a s r lam)) = budget g ℓ h s r lam := by
  rw [planNum, planDen, max_eq_left hB.le, max_eq_left (by linarith)]
  have h1 : (1 + r) * separation e g ℓ h a - budget g ℓ h s r lam ≠ 0 := by linarith
  have h2 : (1 + r) * separation e g ℓ h a ≠ 0 := by linarith
  have h3 : 1 + r * effSize g ℓ h a (leader e g ℓ h) /
      (r * effSize g ℓ h a (leader e g ℓ h) * budget g ℓ h s r lam /
        ((1 + r) * separation e g ℓ h a - budget g ℓ h s r lam)) =
      (1 + r) * separation e g ℓ h a / budget g ℓ h s r lam := by
    field_simp
    ring
  rw [h3, div_div_cancel₀ h2]

end Plan

/-! ### The three cases of the rule -/

section Rule

variable [Nonempty α] [Fintype α] (e : Fin K ≃ α) (g : Grid K) (β ω : ℕ → ℝ)

/-- **Known case**: in the first batch the arms are pulled in turn. -/
lemma next_of_lt (hn : n < g.t 1) (h : Hist Unit α ℝ n) :
    next e g β ω n h = roundRobinArm e n := by
  simp [next, hn]

/-- **Known case**: after the first batch, if some arm is below its target, `NAP` pulls the first
one. -/
lemma next_of_exists {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : g.batchOf n = ℓ + 1) (h : Hist Unit α ℝ n)
    (hc : ∃ a, IsBelowTarget e g (β ℓ) (ω ℓ) ℓ h a) :
    IsBelowTarget e g (β ℓ) (ω ℓ) ℓ h (next e g β ω n h) ∧
      ∀ j < e.symm (next e g β ω n h), ¬ IsBelowTarget e g (β ℓ) (ω ℓ) ℓ h (e j) := by
  classical
  have hn1 : g.t 1 ≤ n := (g.strictMono.monotone hℓ).trans (g.batchOf_eq_iff.mp hn).1
  have hnext : next e g β ω n h = firstArgmax e fun a ↦
      if IsBelowTarget e g (β ℓ) (ω ℓ) ℓ h a then (1 : ℝ) else 0 := by
    simp only [next, not_lt.mpr hn1, ite_false, hn, Nat.add_sub_cancel, hc, ite_true]
  obtain ⟨h1, h2⟩ := (firstArgmax_eq_iff e _ _).mp hnext.symm
  obtain ⟨c, hc'⟩ := hc
  have hU : IsBelowTarget e g (β ℓ) (ω ℓ) ℓ h (next e g β ω n h) := by
    by_contra hne
    have := h1 (e.symm c)
    simp only [Equiv.apply_symm_apply, hc', hne, ite_true, ite_false] at this
    linarith
  refine ⟨hU, fun j hj hne ↦ ?_⟩
  have := h2 j hj
  simp [hU, hne] at this

/-- **Known case**: after the first batch, if no arm is below its target, `NAP` pulls the
leader. -/
lemma next_of_forall_not {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hn : g.batchOf n = ℓ + 1) (h : Hist Unit α ℝ n)
    (hc : ∀ a, ¬ IsBelowTarget e g (β ℓ) (ω ℓ) ℓ h a) :
    next e g β ω n h = leader e g ℓ h := by
  have hn1 : g.t 1 ≤ n := (g.strictMono.monotone hℓ).trans (g.batchOf_eq_iff.mp hn).1
  simp [next, not_lt.mpr hn1, hn, hc]

end Rule

/-! ### What the rule reads -/

section Congr

variable {g g' : Grid K} {ℓ : ℕ} {h h' : Hist Unit α ℝ n}

lemma information_congr [Fintype α] (ht : ∀ j ≤ ℓ, g.t j = g'.t j)
    (ha : ∀ i, (h i).action = (h' i).action)
    (hy : ∀ i : Fin n, (i : ℕ) < g.t ℓ → (h i).feedback = (h' i).feedback) (u : α → ℝ) :
    information g ℓ h u = information g' ℓ h' u := by
  unfold information
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hj := (Finset.mem_Icc.mp hj).2
  have h1 : ∀ i, batchInd g h j c i = batchInd g' h' j c i := fun i ↦ by
    simp only [batchInd, ht j hj, ht (j - 1) ((Nat.sub_le j 1).trans hj), ha]
  have h2 : ∀ i, batchInd g h j c i * (h i).feedback =
      batchInd g' h' j c i * (h' i).feedback := fun i ↦ by
    rw [← h1]
    by_cases hi : (i : ℕ) < g.t ℓ
    · rw [hy i hi]
    · have : ¬ (i : ℕ) < g.t j := fun hij ↦ hi (hij.trans_le (g.strictMono.monotone hj))
      simp [batchInd, this]
  have h3 : batchCount g h j c = batchCount g' h' j c := Finset.sum_congr rfl fun i _ ↦ h1 i
  have h4 : batchMean g h j c = batchMean g' h' j c := by
    rw [batchMean, batchMean, h3, Finset.sum_congr rfl fun i _ ↦ h2 i]
  rw [h3, h4]

/-- The arm pulled at a round of batch `ℓ + 1` reads only the ends `t_1, …, t_ℓ` of the grid, the
actions, and the rewards of the rounds `< t_ℓ`. -/
lemma next_congr [Fintype α] [Nonempty α] (e : Fin K ≃ α) (β ω : ℕ → ℝ) (hg : g.batchOf n = ℓ + 1)
    (hg' : g'.batchOf n = ℓ + 1) (ht : ∀ j ≤ ℓ, g.t j = g'.t j)
    (ha : ∀ i, (h i).action = (h' i).action)
    (hy : ∀ i : Fin n, (i : ℕ) < g.t ℓ → (h i).feedback = (h' i).feedback) :
    next e g β ω n h = next e g' β ω n h' := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [next_of_lt e g β ω (g.batchOf_eq_iff.mp hg).2,
      next_of_lt e g' β ω (g'.batchOf_eq_iff.mp hg').2]
  have hcount : HY.count h (g.t ℓ) = HY.count h' (g'.t ℓ) := by
    funext c
    rw [HY.count_congr ha, ht ℓ le_rfl]
  have hmean : HY.pseudoMean 0 h (g.t ℓ) = HY.pseudoMean 0 h' (g'.t ℓ) := by
    funext c
    rw [HY.pseudoMean_congr ha hy le_rfl, ht ℓ le_rfl]
  have hlead : leader e g ℓ h = leader e g' ℓ h' := by rw [leader, leader, hmean]
  have hdisp : dispersion g ℓ h = dispersion g' ℓ h' := by
    rw [dispersion, dispersion, hmean, information_congr ht ha hy]
  have hratio : g.ratio ℓ = g'.ratio ℓ := Grid.ratio_eq_of_t_eq ht le_rfl
  have heff : effSize g ℓ h = effSize g' ℓ h' := by
    funext a c
    rw [effSize, effSize, hcount]
  have hnet : net g ℓ h = net g' ℓ h' := by
    funext a s r lam
    simp only [net, evidence, hdisp, heff, hmean]
  have hplan : plan e g ℓ h = plan e g' ℓ h' := by
    funext a s r lam
    have h1 : planNum e g ℓ h a s r lam = planNum e g' ℓ h' a s r lam := by
      simp only [planNum, budget, heff, hlead, hdisp, hratio]
    have h2 : planDen e g ℓ h a s r lam = planDen e g' ℓ h' a s r lam := by
      simp only [planDen, separation, budget, heff, hlead, hmean, hdisp, hratio]
    have h3 : planCap g ℓ h a s = planCap g' ℓ h' a s := by rw [planCap, planCap, hcount]
    rw [plan, plan, h1, h2, h3]
  have hbelow : ∀ b w, IsBelowTarget e g b w ℓ h = IsBelowTarget e g' b w ℓ h' := fun b w ↦ by
    funext a
    rw [IsBelowTarget, IsBelowTarget, target, target, hnet, hplan, hratio, hlead,
      HY.pullCount'_congr ha]
  rw [next, next, hg, hg', Nat.add_sub_cancel, hbelow, hlead, ht 1 hℓ]

end Congr

/-! ### Measurability -/

section Measurability

variable [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] (g : Grid K) (ℓ : ℕ)

lemma measurable_information {u : Hist Unit α ℝ n → α → ℝ} (hu : ∀ c, Measurable fun h ↦ u h c) :
    Measurable fun h : Hist Unit α ℝ n ↦ information g ℓ h (u h) := by
  have hi : ∀ j c i, Measurable fun h : Hist Unit α ℝ n ↦ batchInd g h j c i := fun j c i ↦ by
    simp only [batchInd_eq_sub]
    exact (HY.measurable_ind _ c i).sub (HY.measurable_ind _ c i)
  have hc : ∀ j c, Measurable fun h : Hist Unit α ℝ n ↦ batchCount g h j c := fun j c ↦
    Finset.measurable_sum _ fun i _ ↦ hi j c i
  have hm : ∀ j c, Measurable fun h : Hist Unit α ℝ n ↦ batchMean g h j c := fun j c ↦
    (Finset.measurable_sum _ fun i _ ↦
      (hi j c i).mul (HY.measurable_feedback_apply i)).div (hc j c)
  exact (Finset.measurable_sum _ fun c _ ↦ Finset.measurable_sum _ fun j _ ↦
    (hc j c).mul (((hm j c).sub (hu c)).pow_const 2)).const_mul _

lemma measurable_dispersion : Measurable fun h : Hist Unit α ℝ n ↦ dispersion g ℓ h :=
  measurable_information g ℓ fun c ↦ HY.measurable_pseudoMean 0 _ c

omit [Fintype α] in
lemma measurable_realCount (c : α) :
    Measurable fun h : Hist Unit α ℝ n ↦ (HY.count h (g.t ℓ) c : ℝ) :=
  measurable_from_nat.comp (HY.measurable_count _ c)

omit [Fintype α] in
lemma measurable_effSize (a c : α) : Measurable fun h : Hist Unit α ℝ n ↦ effSize g ℓ h a c :=
  ((measurable_realCount g ℓ a).mul (measurable_realCount g ℓ c)).div
    ((measurable_realCount g ℓ a).add (measurable_realCount g ℓ c))

lemma measurable_evidence (a : α) : Measurable fun h : Hist Unit α ℝ n ↦ evidence g ℓ h a :=
  (measurable_dispersion g ℓ).add (Measurable.iSup fun c ↦
    ((measurable_effSize g ℓ a c).const_mul _).mul
      ((((HY.measurable_pseudoMean 0 _ c).sub (HY.measurable_pseudoMean 0 _ a)).max
        measurable_const).pow_const 2))

lemma measurable_net (a : α) (s r lam : ℝ) :
    Measurable fun h : Hist Unit α ℝ n ↦ net g ℓ h a s r lam :=
  ((((measurable_evidence g ℓ a).const_sub _).max measurable_const).const_mul _).exp

lemma measurable_budget (s r lam : ℝ) :
    Measurable fun h : Hist Unit α ℝ n ↦ budget g ℓ h s r lam :=
  ((measurable_dispersion g ℓ).const_mul _).const_sub _

variable [Nonempty α] (e : Fin K ≃ α)

omit [Fintype α] in
lemma measurable_leader [Countable α] :Measurable fun h : Hist Unit α ℝ n ↦ leader e g ℓ h :=
  measurable_firstArgmax e fun c ↦ HY.measurable_pseudoMean 0 _ c

omit [Fintype α] in
lemma measurable_separation [Countable α] (a : α) :
    Measurable fun h : Hist Unit α ℝ n ↦ separation e g ℓ h a :=
  HY.measurable_comp_arm (F := fun b h ↦ 1 / 2 * effSize g ℓ h a b *
      (HY.pseudoMean 0 h (g.t ℓ) b - HY.pseudoMean 0 h (g.t ℓ) a) ^ 2)
    (fun b ↦ ((measurable_effSize g ℓ a b).const_mul _).mul
      (((HY.measurable_pseudoMean 0 _ b).sub (HY.measurable_pseudoMean 0 _ a)).pow_const 2))
    (measurable_leader g ℓ e)

lemma measurable_plan (a : α) (s r lam : ℝ) :
    Measurable fun h : Hist Unit α ℝ n ↦ plan e g ℓ h a s r lam := by
  have hnum : Measurable fun h : Hist Unit α ℝ n ↦ planNum e g ℓ h a s r lam :=
    ((HY.measurable_comp_arm (fun b ↦ measurable_effSize g ℓ a b)
      (measurable_leader g ℓ e)).const_mul r).mul
        ((measurable_budget g ℓ s r lam).max measurable_const)
  have hden : Measurable fun h : Hist Unit α ℝ n ↦ planDen e g ℓ h a s r lam :=
    (((measurable_separation g ℓ e a).const_mul _).sub (measurable_budget g ℓ s r lam)).max
      measurable_const
  have hcap : Measurable fun h : Hist Unit α ℝ n ↦ planCap g ℓ h a s :=
    (measurable_realCount g ℓ a).mul_const _
  exact Measurable.ite (measurableSet_eq_fun hnum measurable_const) measurable_const
    (Measurable.ite (measurableSet_eq_fun hden measurable_const) hcap ((hnum.div hden).min hcap))

lemma measurable_target (b w : ℝ) (a : α) (s : ℝ) :
    Measurable fun h : Hist Unit α ℝ n ↦ target e g b w ℓ h a s :=
  ((measurable_net g ℓ a s _ _).max (measurable_plan g ℓ e a s _ _)).max
    ((measurable_net g ℓ a s _ _).max (measurable_plan g ℓ e a s _ _))

lemma measurableSet_isBelowTarget (b w : ℝ) (a : α) :
    MeasurableSet {h : Hist Unit α ℝ n | IsBelowTarget e g b w ℓ h a} :=
  (measurableSet_eq_fun measurable_const (measurable_leader g ℓ e)).compl.inter
    (measurableSet_lt (measurable_from_nat.comp (measurable_pullCount' n a))
      ((measurable_target g ℓ e b w a _).min measurable_const))

/-- The arm pulled by `NAP` is a measurable function of the history. -/
lemma measurable_next (β ω : ℕ → ℝ) (n : ℕ) :
    Measurable (next e g β ω n : Hist Unit α ℝ n → α) := by
  classical
  unfold next
  refine Measurable.ite (MeasurableSet.const _) measurable_const (Measurable.ite ?_ ?_
    (measurable_leader g _ e))
  · simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun a ↦ measurableSet_isBelowTarget g _ e _ _ a
  · exact measurable_firstArgmax e fun a ↦
      Measurable.ite (measurableSet_isBelowTarget g _ e _ _ a) measurable_const measurable_const

end Measurability

end NAP

/-! ### The learner -/

variable {α : Type*} [DecidableEq α] [Nonempty α] [Fintype α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- The **scheduled `NAP`** on the grid `g` with the sequences `β` and `ω` [INC-P015, Definitions
`def:nap` and `def:schedule`]: the deterministic LML algorithm whose action at the round `n` is
`NAP.next e g β ω n h` for the history `h` of the rounds `0, …, n - 1`. The paper's `NAP(b, w)` is
`nap e g (fun _ ↦ b) (fun _ ↦ w)`. The paper takes `β ℓ > 1` and `ω ℓ ∈ (0, 1]`; the learner is
defined without these conditions. -/
noncomputable def nap (e : Fin K ≃ α) (g : Grid K) (β ω : ℕ → ℝ) : Algorithm Unit α ℝ :=
  Algorithm.deterministic (fun n x ↦ NAP.next e g β ω n x.1)
    fun n ↦ (NAP.measurable_next g e β ω n).comp measurable_fst

lemma nap_policy (e : Fin K ≃ α) (g : Grid K) (β ω : ℕ → ℝ) (n : ℕ)
    (x : Hist Unit α ℝ n × Unit) :
    (nap e g β ω).policy n x = Measure.dirac (NAP.next e g β ω n x.1) := by
  simp [nap, Kernel.deterministic_apply]

/-- **Witness** ("the learner is batched", Definition `def:schedule`): the scheduled `NAP` is
batched on its grid. -/
lemma isBatched_nap (e : Fin K ≃ α) (g : Grid K) (β ω : ℕ → ℝ) : IsBatched (nap e g β ω) g := by
  intro n h h' ha hy
  have hb : g.batchOf n = (g.batchOf n - 1) + 1 := by have := g.one_le_batchOf n; omega
  rw [nap_policy, nap_policy, NAP.next_congr e β ω hb hb (fun _ _ ↦ rfl) ha hy]

/-- **Witness** ("it belongs to `𝓜_0`", Definition `def:nap`): for sequences that do not depend on
the grid, in particular for constant ones, the family of the learners `NAP` is in `𝓜_0`. -/
lemma infoModel_nap (e : Fin K ≃ α) (β ω : ℕ → ℝ) :
    InfoModel 0 (fun g : Grid K ↦ nap e g β ω) where
  isBatched g := isBatched_nap e g β ω
  policy_eq g g' ℓ n hg hg' ht := by
    have ht' : ∀ j ≤ ℓ, g.t j = g'.t j := fun j hj ↦ by
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [g.t_zero, g'.t_zero]
      · exact ht j hj1 (by simpa using hj)
    ext1 x
    rw [nap_policy, nap_policy, NAP.next_congr e β ω hg hg' ht' (fun _ ↦ rfl) fun _ _ ↦ rfl]

end Incognita.BatchedBandits
