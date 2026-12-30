/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.PlanTestCommit
public import Incognita.TransferBandits.PurchasePrice
public import Mathlib.Probability.Process.HittingTime

/-! # The learner `Anytime Plan-Test-Commit`

The learner of [INC-P018, def:epochs, def:missing, def:apaths, def:apt and def:safe] (paper
`P018-structured-prior-data`), which does not know the horizon. It works in epochs, during which
`log t` is nearly constant. In each one it estimates the parameter, plans the pulls of all the
future epochs, makes those of the current one, tests, and commits to an arm or plays UCB1 until the
end of the epoch.

## Conventions

* The rounds are numbered from `0`: the round `n` is the paper's round `t = n + 1`. The epoch
  `u ≥ 1` is the set of the rounds `n` with `⌊e^{L_{u-1}}⌋ ≤ n < ⌊e^{L_u}⌋`, and the rounds before
  `T_0` are the epoch `0`. The values of the schedule in the epoch `u` are those at the real horizon
  `e^{L_u}` (`Schedule.epochHorizon`).
* The purchases are vectors `x : α → ℝ≥0` indexed by all the arms, as in the programme; the
  coordinate `k̂` enters neither the constraints nor the cost. The missing evidence is a real
  number, written with the `toReal` of the divergences, which are finite by [INC-P018, ass:model].
* The learner is a function of the source data `s` and of the history `h` of the past rounds: the
  phase `aptPhase` recomputes the estimates and the targets of the epochs from `h`. A run is this
  learner on the stacks `X` of the arms (`aptHist`), and the objects of the epoch `u` of a run are
  read in its history until the end of this epoch.
* "By a fixed rule" is a choice that depends only on the set of the admissible estimates, or paths.

## Main definitions

* `Schedule.logEpoch` (`L_u`), `Schedule.epochHorizon`, `Schedule.epochEnd`, `Schedule.epochOf`,
  `Schedule.epochStep` (`α_u`), `Schedule.epochWeight` (`a_{u,v}`),
  `StructuredModel.epochMargin` (`ζ_u`).
* `StructuredModel.missingEvidence` (`need_u`), `StructuredModel.sufficientPurchases` (`S_{v,u}`),
  `StructuredModel.IsEpochPath`, `StructuredModel.epochPath` (`z_{v,u}`),
  `StructuredModel.aptTarget` (`z̄_u`).
* `countAt`, `goalTime`, `StructuredModel.aptEstimates`, `StructuredModel.aptEstimate` (`θ̂_u`),
  `APTPhase`, `StructuredModel.aptPhase`, `StructuredModel.aptArm`,
  `StructuredModel.anytimePlanTestCommit`.
* On a run: `StructuredModel.aptHist`, `StructuredModel.runEstimate`, `StructuredModel.runTarget`,
  `StructuredModel.aptExploration`, `StructuredModel.aptLateRegret` (`R°_T`).
* `StructuredModel.IsGoodEpoch`, `StructuredModel.IsSafeEpoch`, `StructuredModel.IsEpochClose`.

## Main statements

* `Schedule.epochEnd_zero`, `Schedule.epochOf_eq_iff` (known cases): the epoch `0` is the set of the
  first `T_0` rounds, and the epochs are the intervals of the paper.
* `Schedule.sum_epochWeight` (known case): the weights `a_{u,v}` sum to `1 - ∏ (1 - α_v)`.
* `goalTime_eq_sInf` (known case): the end of a step is the first time when its goals are reached.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Bandits

open scoped ENNReal NNReal

namespace Incognita.TransferBandits

/-! ### Epochs -/

namespace Schedule

variable {α : Type*} [Fintype α] (S : Schedule α)

/-- The log-horizon `L_u` of the epoch `u` [INC-P018, def:epochs]: `L_0 = log T_0` and
`L_{u+1} = L_u (1 + 1 / w_u)`, where `w_u` is the factor of the schedule at the horizon
`e^{L_u}`. -/
noncomputable def logEpoch : ℕ → ℝ
  | 0 => Real.log S.start
  | u + 1 => logEpoch u * (1 + 1 / S.width (Real.exp (logEpoch u)))

/-- The horizon `e^{L_u}` of the epoch `u`, at which the values `w_u, ρ_u, m_u, n_{0,u}` of the
schedule are taken [INC-P018, def:epochs]. -/
noncomputable def epochHorizon (u : ℕ) : ℝ := Real.exp (S.logEpoch u)

/-- The number `⌊e^{L_u}⌋` of the rounds up to the end of the epoch `u`: the paper's rounds
`t ≤ e^{L_u}` [INC-P018, def:epochs]. -/
noncomputable def epochEnd (u : ℕ) : ℕ := ⌊S.epochHorizon u⌋₊

/-- The epoch that contains the round `n`, from `0`: the least `u` with `n + 1 ≤ e^{L_u}`
[INC-P018, def:epochs]. The rounds before `T_0` are in the epoch `0`. -/
noncomputable def epochOf (n : ℕ) : ℕ := sInf {u | n < S.epochEnd u}

/-- The number `α_u = w_u^{-3/2}` [INC-P018, def:epochs]. -/
noncomputable def epochStep (u : ℕ) : ℝ := S.width (S.epochHorizon u) ^ (-(3 / 2) : ℝ)

/-- The weight `a_{u,v} = α_v ∏_{s=v+1}^u (1 - α_s)` of the path of the epoch `v` in the target of
the epoch `u` [INC-P018, def:apt, (E3)]. -/
noncomputable def epochWeight (u v : ℕ) : ℝ :=
  S.epochStep v * ∏ s ∈ Finset.Ioc v u, (1 - S.epochStep s)

lemma log_epochHorizon (u : ℕ) : Real.log (S.epochHorizon u) = S.logEpoch u := Real.log_exp _

lemma start_pos : (0 : ℝ) < S.start := by
  have := S.three_le_start
  exact_mod_cast (by omega : 0 < S.start)

/-- The horizons of the epochs are at least `T_0`, where the schedule is constrained. -/
lemma start_le_epochHorizon (u : ℕ) : (S.start : ℝ) ≤ S.epochHorizon u := by
  have h3 : (1 : ℝ) ≤ S.start := by exact_mod_cast (by norm_num : 1 ≤ 3).trans S.three_le_start
  induction u with
  | zero => exact (Real.exp_log S.start_pos).ge
  | succ u ih =>
    refine ih.trans (Real.exp_le_exp.2 ?_)
    have hw := S.one_le_width _ ih
    have hL : 0 ≤ S.logEpoch u := by
      rw [← S.log_epochHorizon]; exact Real.log_nonneg (h3.trans ih)
    exact le_mul_of_one_le_right hL (le_add_of_nonneg_right (by
      change 0 ≤ 1 / S.width (S.epochHorizon u); positivity))

/-- The log-horizons are nondecreasing. -/
lemma logEpoch_mono : Monotone S.logEpoch := monotone_nat_of_le_succ fun u ↦ by
  have hw := S.one_le_width _ (S.start_le_epochHorizon u)
  have h3 : (1 : ℝ) ≤ S.start := by exact_mod_cast (by norm_num : 1 ≤ 3).trans S.three_le_start
  have hL : 0 ≤ S.logEpoch u := by
    rw [← S.log_epochHorizon]; exact Real.log_nonneg (h3.trans (S.start_le_epochHorizon u))
  exact le_mul_of_one_le_right hL (le_add_of_nonneg_right (by
    change 0 ≤ 1 / S.width (S.epochHorizon u); positivity))

lemma one_le_logEpoch (u : ℕ) : 1 ≤ S.logEpoch u := by
  refine le_trans ?_ (S.logEpoch_mono (Nat.zero_le u))
  have h3 : (3 : ℝ) ≤ S.start := by exact_mod_cast S.three_le_start
  exact (Real.le_log_iff_exp_le S.start_pos).2 (Real.exp_one_lt_three.le.trans h3)

lemma epochEnd_mono : Monotone S.epochEnd := fun _ _ h ↦
  Nat.floor_mono (Real.exp_le_exp.2 (S.logEpoch_mono h))

/-- Known case: the epoch `0` is the set of the first `T_0` rounds. -/
lemma epochEnd_zero : S.epochEnd 0 = S.start := by
  rw [epochEnd, epochHorizon, logEpoch, Real.exp_log S.start_pos, Nat.floor_natCast]

/-- **Known case**: for `u ≥ 1`, the round `n` is in the epoch `u` if and only if
`e^{L_{u-1}} < n + 1 ≤ e^{L_u}`, the definition of the paper. -/
lemma epochOf_eq_iff {n u : ℕ} (hu : 1 ≤ u) :
    S.epochOf n = u ↔ S.epochHorizon (u - 1) < (n + 1 : ℕ) ∧ (n + 1 : ℕ) ≤ S.epochHorizon u := by
  have h1 (v : ℕ) : (n + 1 : ℕ) ≤ S.epochHorizon v ↔ n < S.epochEnd v := by
    rw [epochEnd, ← Nat.succ_le_iff,
      Nat.le_floor_iff (show 0 ≤ S.epochHorizon v from (Real.exp_pos _).le)]
  rw [h1, ← not_le, h1, not_lt]
  constructor
  · rintro rfl
    refine ⟨not_lt.1 fun h ↦ ?_, Nat.sInf_mem (Nat.nonempty_of_pos_sInf hu)⟩
    have := Nat.sInf_le (s := {v | n < S.epochEnd v}) h
    rw [epochOf] at this hu
    omega
  · rintro ⟨h2, h3⟩
    refine le_antisymm (Nat.sInf_le h3) (not_lt.1 fun h ↦ ?_)
    have h4 : n < S.epochEnd (S.epochOf n) := Nat.sInf_mem (s := {v | n < S.epochEnd v}) ⟨u, h3⟩
    have := S.epochEnd_mono (Nat.le_sub_one_of_lt h)
    omega

/-- **Known case**: the weights of the paths in the target of the epoch `u` sum to
`1 - ∏_{v ≤ u} (1 - α_v)`; the first epochs are forgotten. -/
lemma sum_epochWeight (u : ℕ) : ∑ v ∈ Finset.Icc 1 u, S.epochWeight u v =
    1 - ∏ v ∈ Finset.Icc 1 u, (1 - S.epochStep v) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h (v : ℕ) (hv : v ∈ Finset.Icc 1 u) :
        S.epochWeight (u + 1) v = S.epochWeight u v * (1 - S.epochStep (u + 1)) := by
      rw [epochWeight, epochWeight, ← Finset.insert_Ioc_right_eq_Ioc_add_one
        (Finset.mem_Icc.1 hv).2, Finset.prod_insert (by simp)]
      ring
    rw [Finset.sum_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega),
      Finset.sum_congr rfl h, ← Finset.sum_mul, ih, epochWeight, Finset.Ioc_self,
      Finset.prod_empty]
    ring

end Schedule

/-! ### Goals and phases -/

/-- The number of pulls of the arm `k` in the first `t` rounds of the history `h`. -/
noncomputable def countAt {α : Type*} {n : ℕ} (h : Fin n → α × ℝ) (t : ℕ) (k : α) : ℕ :=
  onlineCount k (Fin.take (min t n) (min_le_right t n) h)

/-- The first number `t ≥ t₀` of rounds after which each arm `k` has been pulled at least `g k`
times in the history `h` (`0` if there is none): the end of a step "pull each arm `k` until
`n_k ≥ g k`" that begins after `t₀` rounds [INC-P018, def:apt, (E1) and (E3)]. It is Mathlib's
`hittingAfter` of the set `Set.Ici g` by the counts of the history, with `0` in place of `⊤`. -/
noncomputable def goalTime {α : Type*} {n : ℕ} (h : Fin n → α × ℝ) (t₀ : ℕ) (g : α → ℕ) : ℕ :=
  (hittingAfter (fun t (h : Fin n → α × ℝ) ↦ countAt h t) (Set.Ici g) t₀ h).untopD 0

/-- **Known case**: `goalTime` is the least `t ≥ t₀` with `g k ≤ n_k` for every arm `k`, and `0` if
there is none. -/
lemma goalTime_eq_sInf {α : Type*} {n : ℕ} (h : Fin n → α × ℝ) (t₀ : ℕ) (g : α → ℕ) :
    goalTime h t₀ g = sInf {t | t₀ ≤ t ∧ ∀ k, g k ≤ countAt h t k} := by
  classical
  rw [goalTime, hittingAfter_def]
  beta_reduce
  split_ifs with hex
  · rfl
  · refine (Nat.sInf_eq_zero.2 (Or.inr ?_)).symm
    exact Set.eq_empty_of_forall_notMem fun t ht ↦ hex ⟨t, ht⟩

/-- What `Anytime Plan-Test-Commit` does at a round [INC-P018, def:apt]. -/
inductive APTPhase (α : Type*) where
  /-- The first `T_0` rounds, where the first arm is pulled. -/
  | initial
  /-- The exploration, (E1) and (E3): each arm `k` is pulled until it has `goal k` pulls. -/
  | explore (goal : α → ℕ)
  /-- The end of (E3): the test has succeeded, and the arm `k` is played until the end of the
  epoch. -/
  | commit (k : α)
  /-- (E4): UCB1, started without memory after `τ` rounds, is played until the end of the epoch. -/
  | ucb (τ : ℕ)

namespace StructuredModel

variable {Θ α ι : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [Fintype ι]
  [MeasurableSpace ι] (M : StructuredModel Θ α ι) (S : Schedule α)

/-! ### Missing evidence, sufficient purchases and paths -/

omit [Nonempty α] in
/-- The margin `ζ_u = C_0 / w_u²`, with `C_0 = 3K + 4 + |𝒥| (5 + 4 κ̄)` [INC-P018, def:epochs]. -/
noncomputable def epochMargin (u : ℕ) : ℝ :=
  (3 * Fintype.card α + 4 + Fintype.card ι * (5 + 4 * M.divergenceBound.toReal)) /
    S.width (S.epochHorizon u) ^ 2

/-- The **missing evidence** `need_u(θ', ϑ)` [INC-P018, def:missing], for the sizes `n` of the
source samples: `(1 + ζ_u) L_u - w_u L_u κ_{k̂}(θ', ϑ) - ∑_j (n_j ∧ w_u L_u) κ'_j(θ', ϑ)`, where
`k̂` is the optimal arm under `θ'`. -/
noncomputable def missingEvidence (n : ι → ℕ) (u : ℕ) (θ' ϑ : Θ) : ℝ :=
  (1 + M.epochMargin S u) * S.logEpoch u -
    S.width (S.epochHorizon u) * S.logEpoch u *
      (M.targetKL (bestArm (M.target θ')) θ' ϑ).toReal -
    ∑ j, min (n j : ℝ) (S.width (S.epochHorizon u) * S.logEpoch u) * (M.sourceKL j θ' ϑ).toReal

open Classical in
/-- The **sufficient purchases** `S_{v,u}(θ')` [INC-P018, def:missing]: the `x ≥ 0` with
`∑_{k ≠ k̂} x_k κ_k(θ', ϑ) ≥ need_s(θ', ϑ)` for every `s ∈ {v, …, u}` and `ϑ ∈ 𝓑_{k̂}`. The
coordinate `x_{k̂}` is free. -/
def sufficientPurchases (n : ι → ℕ) (v u : ℕ) (θ' : Θ) : Set (α → ℝ≥0) :=
  {x | ∀ s ∈ Set.Icc v u, ∀ ϑ ∈ M.suboptimalAt (bestArm (M.target θ')),
    M.missingEvidence S n s θ' ϑ ≤
      ∑ k ∈ Finset.univ.erase (bestArm (M.target θ')), x k * (M.targetKL k θ' ϑ).toReal}

/-- The points `z_u`, `u ≥ v`, given by [INC-P018, lem:paths] for the sets `S_{v,u}(θ')` that are
not empty and the costs `Δ_k(θ')`, completed by `0` at `k̂` [INC-P018, def:apaths]:
`z_u ∈ S_{v,u}(θ')`, nondecreasing in `u`, of cost at most `Γ_{K-1}` times the least cost over
`S_{v,u}(θ')`. -/
structure IsEpochPath (n : ι → ℕ) (v : ℕ) (θ' : Θ) (z : ℕ → α → ℝ≥0) : Prop where
  /-- The purchases suffice. -/
  mem : ∀ u, v ≤ u → (M.sufficientPurchases S n v u θ').Nonempty →
    z u ∈ M.sufficientPurchases S n v u θ'
  /-- The coordinate of the optimal arm is `0`. -/
  apply_bestArm : ∀ u, v ≤ u → (M.sufficientPurchases S n v u θ').Nonempty →
    z u (bestArm (M.target θ')) = 0
  /-- Nothing is sold. -/
  le_of_le : ∀ u u', v ≤ u → u ≤ u' → (M.sufficientPurchases S n v u' θ').Nonempty → z u ≤ z u'
  /-- The cost is at most `Γ_{K-1}` times the least cost. -/
  cost_le : ∀ u, v ≤ u → (M.sufficientPurchases S n v u θ').Nonempty →
    ENNReal.ofReal (BatchedBandits.allocationCost (z u) (M.target θ')) ≤
      priceOfGoods (Fintype.card α - 1) * ⨅ x ∈ M.sufficientPurchases S n v u θ',
        ENNReal.ofReal (BatchedBandits.allocationCost x (M.target θ'))

open Classical in
/-- The **path** `z_{v,u}(θ')` of `θ'` from the epoch `v` [INC-P018, def:apaths]: points `z_u` as in
`IsEpochPath`, chosen by a fixed rule, or `∞` when `S_{v,u}(θ')` is empty; then each coordinate is
replaced by its minimum with `√w_u L_u`. -/
noncomputable def epochPath (n : ι → ℕ) (v : ℕ) (θ' : Θ) (u : ℕ) (k : α) : ℝ≥0 :=
  let c : ℝ≥0 := (√(S.width (S.epochHorizon u)) * S.logEpoch u).toNNReal
  if (M.sufficientPurchases S n v u θ').Nonempty then
    min (Classical.epsilon (M.IsEpochPath S n v θ') u k) c
  else c

/-- The path `z_{v,u}` of the epoch `v`, for the estimate `o = θ̂_v`: `0` if there is no estimate
[INC-P018, def:apt, (E2)]. -/
noncomputable def estimatePath (n : ι → ℕ) (v : ℕ) (o : Option Θ) (u : ℕ) (k : α) : ℝ≥0 :=
  o.elim 0 fun θ' ↦ M.epochPath S n v θ' u k

/-- The **target** `z̄_u = ∑_{v=1}^u a_{u,v} z_{v,u}` of the epoch `u` [INC-P018, def:apt, (E3)],
for the estimates `E v = θ̂_v`: a weighted average of the paths of the past estimates. -/
noncomputable def aptTarget (n : ι → ℕ) (E : ℕ → Option Θ) (u : ℕ) (k : α) : ℝ :=
  ∑ v ∈ Finset.Icc 1 u, S.epochWeight u v * M.estimatePath S n v (E v) u k

/-! ### The learner -/

/-- The admissible estimates of the epoch `u` [INC-P018, def:apt, (E2)], for the source data `s`,
the stacks `X` and the counts `c` of the arms: the parameters of `Θ_1` whose laws on the cells are
at `ℓ₁` distance at most `ρ_u` from the frequencies in the first `c_k ∧ m_u` rewards of each arm and
in the first `N'_j ∧ m_u` samples of each source with `N'_j ≥ n_{0,u}`. -/
noncomputable def aptEstimates (s : Source ι) (X : α → ℕ → ℝ) (c : α → ℕ) (u : ℕ) : Set Θ :=
  let T := S.epochHorizon u
  {θ' ∈ M.uniqueOptimal |
    (∀ k, cellDist (M.target θ' k) (S.level T) (X k) (min (c k) (S.maxPulls T)) ≤ S.radius T) ∧
    ∀ j, initialPulls T ≤ sourceCount j s →
      cellDist (M.source θ' j) (S.level T) (s.2 j) (min (sourceCount j s) (S.maxPulls T)) ≤
        S.radius T}

/-- The number of rounds at the end of (E1) in the epoch `u`: the first time in this epoch when each
arm has at least `n_{0,u}` pulls [INC-P018, def:apt]. -/
noncomputable def estimateTime {n : ℕ} (h : Fin n → α × ℝ) (u : ℕ) : ℕ :=
  goalTime h (S.epochEnd (u - 1)) fun _ ↦ initialPulls (S.epochHorizon u)

open Classical in
/-- The **estimate** `θ̂_u` of the epoch `u` in the history `h` [INC-P018, def:apt, (E2)]: an
admissible one at the end of (E1), chosen by a fixed rule, or `none` if there is none. -/
noncomputable def aptEstimate (s : Source ι) {n : ℕ} (h : Fin n → α × ℝ) (u : ℕ) : Option Θ :=
  let D := M.aptEstimates S s (observedStack h) (countAt h (estimateTime S h u)) u
  if hD : D.Nonempty then some hD.some else none

open Classical in
/-- The numbers of pulls that end (E3) in the epoch `u` [INC-P018, def:apt], for the estimate `θ'`
and the target `y = z̄_u`: `m_u` for the arm `k̂`, and `⌈z̄_{u,k}⌉` for the others. -/
noncomputable def aptGoal (u : ℕ) (θ' : Θ) (y : α → ℝ) (k : α) : ℕ :=
  if k = bestArm (M.target θ') then S.maxPulls (S.epochHorizon u) else ⌈y k⌉₊

open Classical in
/-- The **phase** of `Anytime Plan-Test-Commit` at the round `n`, from `0`, for the source data `s`
and the history `h` of the past rounds [INC-P018, def:apt]. In the epoch `u ≥ 1`: (E1) while an arm
has fewer than `n_{0,u}` pulls; then (E2), the estimate, without which UCB1 is played; then (E3)
while an arm is below its goal. When all the goals are reached, `Λ^{(u)}` is computed with the
counts `n_k ∧ m_u` at that time and the first `N'_j ∧ m_u` samples of the sources: the learner
commits to `k̂` if `Λ^{(u)} ≥ L_u` on `𝓑_{k̂}`, and otherwise plays UCB1. -/
noncomputable def aptPhase (s : Source ι) {n : ℕ} (h : Fin n → α × ℝ) : APTPhase α :=
  let u := S.epochOf n
  let T := S.epochHorizon u
  if u = 0 then .initial
  else if ∃ k, onlineCount k h < initialPulls T then .explore fun _ ↦ initialPulls T
  else match M.aptEstimate S s h u with
    | none => .ucb (estimateTime S h u)
    | some θ' =>
      let g := M.aptGoal S u θ' (M.aptTarget S s.1 (M.aptEstimate S s h) u)
      if ∃ k, onlineCount k h < g k then .explore g
      else
        let τ := goalTime h (estimateTime S h u) g
        if ∀ ϑ ∈ M.suboptimalAt (bestArm (M.target θ')), (S.logEpoch u : EReal) ≤
            M.totalEvidence (S.level T) (M.sourceEvidence (S.level T) (S.maxPulls T) s)
              (observedStack h) (fun k ↦ min (countAt h τ k) (S.maxPulls T)) ϑ then
          .commit (bestArm (M.target θ'))
        else .ucb τ

variable (e : Fin (Fintype.card α) ≃ α)

omit [MeasurableSpace α] in
open Classical in
/-- The arm pulled in a phase after the history `h`, for the order `e` of the arms: the first arm in
the first rounds; in the exploration, the first arm with the most pulls left; then the arm of the
commitment, or that of UCB1 on the history that follows the first `τ` rounds. -/
noncomputable def aptPlay (p : APTPhase α) {n : ℕ} (h : Fin n → α × ℝ) : α :=
  match p with
  | .initial => e ⟨0, Fintype.card_pos⟩
  | .explore g => BatchedBandits.firstArgmax e fun k ↦ (g k : ℝ) - onlineCount k h
  | .commit k => k
  | .ucb τ => BatchedBandits.ucbArm e (n - τ) (pairsHist fun j ↦ h ⟨τ + j, by omega⟩)

/-- The arm of `Anytime Plan-Test-Commit` after the history `h` [INC-P018, def:apt]. -/
noncomputable def aptArm (s : Source ι) {n : ℕ} (h : Fin n → α × ℝ) : α :=
  aptPlay e (M.aptPhase S s h) h

/-- The learner **`Anytime Plan-Test-Commit`** [INC-P018, def:apt]. It is one learner for all the
horizons: the horizon acts through the source data only. -/
noncomputable def anytimePlanTestCommit : PriorDataAlgorithm (Source ι) α :=
  PriorDataAlgorithm.ofArms fun _ p ↦ M.aptArm S e p.1 p.2

/-! ### Runs of the learner -/

/-- The history of the first `n` rounds of `Anytime Plan-Test-Commit` in the stack model, for the
source data `s` and the stacks `X` of the arms. -/
noncomputable def aptHist (s : Source ι) (X : α → ℕ → ℝ) (n : ℕ) : Fin n → α × ℝ :=
  stackHist (fun _ h ↦ M.aptArm S e s h) X n

/-- The estimate `θ̂_u` of the epoch `u` of a run. -/
noncomputable def runEstimate (s : Source ι) (X : α → ℕ → ℝ) (u : ℕ) : Option Θ :=
  M.aptEstimate S s (M.aptHist S e s X (S.epochEnd u)) u

/-- The target `z̄_u` of the epoch `u` of a run. -/
noncomputable def runTarget (s : Source ι) (X : α → ℕ → ℝ) (u : ℕ) (k : α) : ℝ :=
  M.aptTarget S s.1 (M.aptEstimate S s (M.aptHist S e s X (S.epochEnd u))) u k

open Classical in
/-- The **exploration** of the epoch `u ≥ 1` of a run [INC-P018, def:apt]: its rounds in (E1) and
(E3). -/
noncomputable def aptExploration (s : Source ι) (X : α → ℕ → ℝ) (u : ℕ) : Finset ℕ :=
  (Finset.Ico (S.epochEnd (u - 1)) (S.epochEnd u)).filter fun n ↦
    ∃ g, M.aptPhase S s (M.aptHist S e s X n) = .explore g

/-- UCB1 is **played in the epoch** `u ≥ 1` of a run [INC-P018, def:apt, (E4)]. -/
def PlaysUCB (s : Source ι) (X : α → ℕ → ℝ) (u : ℕ) : Prop :=
  ∃ n ∈ Set.Ico (S.epochEnd (u - 1)) (S.epochEnd u), ∃ τ,
    M.aptPhase S s (M.aptHist S e s X n) = .ucb τ

/-! ### Good and safe epochs, close parameters -/

omit [Nonempty α] [Fintype ι] in
/-- The epoch `u` is **good** [INC-P018, def:safe]: the good event `Ω_T` holds at `T = e^{L_u}`, for
the stacks `x'` of the sources and `X` of the arms. -/
def IsGoodEpoch (θ : Θ) (x' : ι → ℕ → ℝ) (X : α → ℕ → ℝ) (u : ℕ) : Prop :=
  let T := S.epochHorizon u
  x' ∈ goodStacks (M.source θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T) ∧
    X ∈ goodStacks (M.target θ) (S.level T) (S.radius T) (initialPulls T) (S.maxPulls T)

omit [Nonempty α] [Fintype ι] in
/-- The epoch `u` is **safe** [INC-P018, def:safe]: all the epochs `v ≤ u` with `L_v ≥ √L_u` are
good. -/
def IsSafeEpoch (θ : Θ) (x' : ι → ℕ → ℝ) (X : α → ℕ → ℝ) (u : ℕ) : Prop :=
  ∀ v ∈ Set.Icc 1 u, √(S.logEpoch u) ≤ S.logEpoch v → M.IsGoodEpoch S θ x' X v

omit [Nonempty α] [Fintype ι] in
/-- The parameter `θ'` is **`v`-close** to `θ` [INC-P018, def:safe], for the sizes `n`: the
divergences and the means of the arms, and the divergences of the sources with `n_j ≥ n_{0,v}`, are
within `η_v = w_v^{-3}` of those of `θ`. -/
structure IsEpochClose (n : ι → ℕ) (v : ℕ) (θ θ' : Θ) : Prop where
  /-- The divergences of the arms. -/
  targetKL : ∀ k ϑ, |(M.targetKL k θ' ϑ).toReal - (M.targetKL k θ ϑ).toReal| ≤
    (S.width (S.epochHorizon v) ^ 3)⁻¹
  /-- The means of the arms. -/
  mean : ∀ k, |(M.target θ' k)[id] - (M.target θ k)[id]| ≤ (S.width (S.epochHorizon v) ^ 3)⁻¹
  /-- The divergences of the sources with enough samples. -/
  sourceKL : ∀ j, initialPulls (S.epochHorizon v) ≤ n j → ∀ ϑ,
    |(M.sourceKL j θ' ϑ).toReal - (M.sourceKL j θ ϑ).toReal| ≤
      (S.width (S.epochHorizon v) ^ 3)⁻¹

open Classical in
/-- The regret `R°_T` of the **late explorations** [INC-P018, lem:epochs] in the first `T` rounds of
a run. With `u_T` the epoch of the last of these rounds and `L = L_{u_T}`, it is the regret of the
explorations of the epochs `u ≤ u_T` with `L_u > √L` if all the epochs `u ≤ u_T` with
`L_u ≥ L^{1/4}` are good (the event `E_T`), and `0` otherwise. -/
noncomputable def aptLateRegret (θ : Θ) (s : Source ι) (x' : ι → ℕ → ℝ) (X : α → ℕ → ℝ) (T : ℕ) :
    ℝ :=
  let L := S.logEpoch (S.epochOf (T - 1))
  if ∀ u ∈ Set.Icc 1 (S.epochOf (T - 1)), L ^ (1 / 4 : ℝ) ≤ S.logEpoch u →
      M.IsGoodEpoch S θ x' X u then
    ∑ u ∈ (Finset.Icc 1 (S.epochOf (T - 1))).filter fun u ↦ √L < S.logEpoch u,
      ∑ n ∈ (M.aptExploration S e s X u).filter fun n ↦ n < T,
        gap (M.target θ) (M.aptArm S e s (M.aptHist S e s X n))
  else 0

end StructuredModel

end Incognita.TransferBandits
