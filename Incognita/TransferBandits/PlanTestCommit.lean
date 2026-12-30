/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.ScreenCorePolicy
public import Incognita.TransferBandits.EvidenceSchedule
public import Incognita.TransferBandits.StructuredGame

/-! # The learner `Plan-Test-Commit`

The learner of [INC-P018, def:ptc, alg:ptc and def:fixed] (paper `P018-structured-prior-data`): it
estimates the parameter from a few pulls, plans the cheapest pulls that would rule out all the
alternatives, makes them, tests, and commits to one arm.

## Conventions

* The exploration is a function of the stacks of the arms: `StructuredModel.ptcState … X i` is the
  state (counts, margin `r`, plan, phase) at the start of the iteration `i` of the loop, from `0`,
  when the arm `k` returns `X k 0, X k 1, …`. It reads the first `n_k` values of each stack only
  (`StructuredModel.ptcStep_congr`).
* The learner plays round by round. At the round `n`, after the history `h`, `ptcArm` computes the
  states from the stacks observed in `h` (`observedStack`), finds the first iteration whose pulls
  are not all made, and pulls an arm with the most pulls left; after the exploration it plays the
  arm of its commitment, or UCB1 on the history that follows the exploration.
* `γ = G z : Θ → EReal` is the prior evidence at the prior data `z` received.
* "By a fixed rule" is `Classical.epsilon`: a choice in the set of the admissible estimates, or
  plans. It depends on this set only, which makes the learner measurable
  (`StructuredModel.measurable_ptcArm`, in the file `PlanTestCommitMeasurable`).

## Main definitions

* `PTCPhase`, `PTCState`, `observedStack`, `PriorDataAlgorithm.ofArms`.
* `StructuredModel.totalEvidence` (`Λ_n`), `StructuredModel.IsSufficient` (eq:plan),
  `StructuredModel.ptcEstimates`, `StructuredModel.ptcPlans`, `StructuredModel.ptcStep` (made of
  `ptcEstimate`, `ptcDecide` and `ptcReplan`), `StructuredModel.ptcState`,
  `StructuredModel.ptcArm`, `StructuredModel.ptcHist`.
* `StructuredModel.planTestCommit`, and `StructuredModel.sourcePlanTestCommit` with the evidence of
  the source data; `StructuredModel.PTCCommits`, `StructuredModel.PTCFallsBack`.

## Main statements

* `StructuredModel.ptcCommits_of_subsingleton` (known case): with one parameter there is nothing to
  test, and the learner commits to an optimal arm without exploring.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits

open scoped ENNReal NNReal

namespace Incognita.TransferBandits

/-- The phase of `Plan-Test-Commit` [INC-P018, alg:ptc]: it explores, has committed to an arm, or
plays UCB1 because no plan is sufficient. -/
inductive PTCPhase (α : Type*) where
  /-- The loop goes on. -/
  | explore
  /-- The test has succeeded: the arm `k` is played until the round `T`. -/
  | commit (k : α)
  /-- No plan is sufficient: UCB1 is played until the round `T`. -/
  | fallback

/-- The state of `Plan-Test-Commit` at the start of an iteration [INC-P018, alg:ptc]. -/
@[ext]
structure PTCState (α : Type*) where
  /-- The numbers `n_k` of pulls of the arms. -/
  counts : α → ℕ
  /-- The number `r` of plans made. -/
  margin : ℕ
  /-- The arm and the numbers of pulls `p` of the current plan, if there is one. -/
  plan : Option (α × (α → ℕ))
  /-- The phase. -/
  phase : PTCPhase α

/-- The stacks of the arms as far as they are observed in the history `h`: the value `j` (from `0`)
of the arm `k` is the reward of its `(j + 1)`-th pull, and `0` if there is none. This is the reward
table `ScreenCore.tableOf` of [INC-P001]. -/
noncomputable def observedStack {α : Type*} [Nonempty α] {n : ℕ} (h : Fin n → α × ℝ) :
    α → ℕ → ℝ := by
  classical
  exact StochasticBandits.ScreenCore.tableOf n
    (fun s ↦ if hs : s < n then (h ⟨s, hs⟩).1 else Classical.arbitrary α)
    fun s ↦ if hs : s < n then (h ⟨s, hs⟩).2 else 0

/-- The deterministic learner whose arm at the round `n` is `f n (z, h)`, for the prior data `z` and
the history `h`. A learner is made of measurable choices [INC-P018, def:game]: where `f n` is not
measurable, the definition returns a fixed arm. -/
noncomputable def PriorDataAlgorithm.ofArms {𝒵 α : Type*} [MeasurableSpace 𝒵] [MeasurableSpace α]
    [Nonempty α] (f : (n : ℕ) → 𝒵 × (Fin n → α × ℝ) → α) : PriorDataAlgorithm 𝒵 α := by
  classical
  exact
    { policy := fun n ↦ if hf : Measurable (f n) then Kernel.deterministic (f n) hf
        else Kernel.const _ (Measure.dirac (Classical.arbitrary α))
      isMarkovKernel_policy := fun n ↦ by split_ifs <;> infer_instance }

/-- For measurable choices, the action of `ofArms f` at the round `n` is `f n`. -/
lemma PriorDataAlgorithm.ofArms_policy {𝒵 α : Type*} [MeasurableSpace 𝒵] [MeasurableSpace α]
    [Nonempty α] {f : (n : ℕ) → 𝒵 × (Fin n → α × ℝ) → α} {n : ℕ} (hf : Measurable (f n))
    (p : 𝒵 × (Fin n → α × ℝ)) : (ofArms f).policy n p = Measure.dirac (f n p) := by
  simp [ofArms, hf, Kernel.deterministic_apply]

namespace StructuredModel

variable {Θ α ι : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSpace ι]
  (M : StructuredModel Θ α ι)

/-- The evidence `Λ_n(ϑ) = ∑_k ℓ_{k, n_k}(ϑ) + γ(ϑ)` of the first `n_k` values of the stacks `X`
and of the prior data [INC-P018, def:ptc], with the cells of level `h`. -/
noncomputable def totalEvidence (h : ℕ) (γ : Θ → EReal) (X : α → ℕ → ℝ) (n : α → ℕ) (ϑ : Θ) :
    EReal :=
  ∑ k, laplaceEvidence h (n k) (X k) (M.target ϑ k) + γ ϑ

/-- The numbers of pulls `p` **suffice** at the level `L` against `𝓑^g_k` for the parameter `θ`
[INC-P018, (eq:plan)]: `∑_a p_a κ_a(θ, ϑ) + γ(ϑ) ≥ L` for every `ϑ ∈ 𝓑^g_k`. -/
def IsSufficient (γ : Θ → EReal) (g L : ℝ) (θ : Θ) (k : α) (p : α → ℝ≥0) : Prop :=
  ∀ ϑ ∈ M.suboptimalBy k g, (L : EReal) ≤ ((∑ a, p a * M.targetKL a θ ϑ : ℝ≥0∞) : EReal) + γ ϑ

/-- The admissible estimates [INC-P018, alg:ptc, *Estimate*]: the `ϑ` with `χ(ϑ) ≤ ρ`, whose laws on
the cells are at `ℓ₁` distance at most `ρ` from the frequencies, and with `Λ_n(ϑ) ≤ 1 + inf Λ_n`,
the infimum being over the same set. -/
def ptcEstimates (h : ℕ) (r : ℝ) (γ : Θ → EReal) (X : α → ℕ → ℝ) (n : α → ℕ) : Set Θ :=
  {ϑ | (∀ k, cellDist (M.target ϑ k) h (X k) (n k) ≤ r) ∧
    M.totalEvidence h γ X n ϑ ≤ 1 + ⨅ ϑ' ∈ {ϑ' | ∀ k, cellDist (M.target ϑ' k) h (X k) (n k) ≤ r},
      M.totalEvidence h γ X n ϑ'}

/-- The admissible plans [INC-P018, alg:ptc, *Plan*]: the integer `p ∈ ∏_k {n_k, …, m}` that
suffice at the level `L`, and whose cost under `θ` is at most `K` plus that of any real
`q ∈ ∏_k [n_k, m]` that suffices, that is, at most `K` plus the infimum of these costs. -/
def ptcPlans (γ : Θ → EReal) (g L : ℝ) (m : ℕ) (n : α → ℕ) (θ : Θ) (k : α) : Set (α → ℕ) :=
  {p | (∀ a, n a ≤ p a ∧ p a ≤ m) ∧ M.IsSufficient γ g L θ k (fun a ↦ p a) ∧
    ∀ q : α → ℝ≥0, (∀ a, n a ≤ q a ∧ q a ≤ m) → M.IsSufficient γ g L θ k q →
      BatchedBandits.allocationCost (fun a ↦ (p a : ℝ≥0)) (M.target θ) ≤
        Fintype.card α + BatchedBandits.allocationCost q (M.target θ)}

variable [Nonempty Θ] [Nonempty α] (e : Fin (Fintype.card α) ≃ α) (S : Schedule α) (g : ℝ) (T : ℕ)
  (γ : Θ → EReal)

/-- The estimate `θ̂` [INC-P018, alg:ptc, *Estimate*]: an admissible one, chosen by a fixed rule, or
an arbitrary parameter if there is none. -/
noncomputable def ptcEstimate (h : ℕ) (r : ℝ) (X : α → ℕ → ℝ) (n : α → ℕ) : Θ :=
  Classical.epsilon (· ∈ M.ptcEstimates h r γ X n)

open Classical in
/-- The replacement of the plan [INC-P018, alg:ptc, *Plan* and *Pull*], for the estimate `θ` and its
first optimal arm `k`: `r` is increased by `1`, an admissible plan `p` at the level
`(1 + r ξ_T) log T` is chosen by a fixed rule, and each arm `a` is pulled `min (p_a - n_a) n_a`
times. If no real numbers of pulls suffice, the learner falls back on UCB1. -/
noncomputable def ptcReplan (θ : Θ) (k : α) (s : PTCState α) : PTCState α :=
  let L : ℝ := (1 + (s.margin + 1) * S.slack T) * Real.log T
  if ∃ q : α → ℝ≥0, (∀ a, s.counts a ≤ q a ∧ q a ≤ S.maxPulls T) ∧ M.IsSufficient γ g L θ k q then
    let p : α → ℕ := Classical.epsilon (· ∈ M.ptcPlans γ g L (S.maxPulls T) s.counts θ k)
    { counts := fun a ↦ min (p a) (2 * s.counts a)
      margin := s.margin + 1
      plan := some (k, p)
      phase := .explore }
  else { s with phase := .fallback }

open Classical in
/-- The part of an iteration that follows the estimate `θ` [INC-P018, alg:ptc]. Let `k` be the first
optimal arm under `θ`, in the order `e`. If `Λ_n ≥ log T` on `𝓑^g_k`, the learner commits to `k`.
Otherwise it keeps its plan `p` if `k` is the arm of the plan, `p ≠ n` and `p` suffices at the level
`(1 + ξ_T / 2) log T`, and pulls each arm `a` `min (p_a - n_a) n_a` times; if not, it replaces the
plan (`ptcReplan`). -/
noncomputable def ptcDecide (X : α → ℕ → ℝ) (s : PTCState α) (θ : Θ) : PTCState α :=
  let k : α := BatchedBandits.firstArgmax e fun a ↦ (M.target θ a)[id]
  if ∀ ϑ ∈ M.suboptimalBy k g,
      (Real.log T : EReal) ≤ M.totalEvidence (S.level T) γ X s.counts ϑ then
    { s with phase := .commit k }
  else match s.plan with
    | some (k', p) =>
      if k' = k ∧ p ≠ s.counts ∧
          M.IsSufficient γ g ((1 + 1 / 2 * S.slack T) * Real.log T) θ k (fun a ↦ p a) then
        { s with counts := fun a ↦ min (p a) (2 * s.counts a) }
      else M.ptcReplan S g T γ θ k s
    | none => M.ptcReplan S g T γ θ k s

/-- One iteration of the loop of `Plan-Test-Commit` [INC-P018, alg:ptc] with the horizon `T`, the
schedule `S`, the tolerance `g` and the prior evidence `γ`, on the stacks `X`: the estimate, then
the test, the plan and the pulls. After the end of the exploration the state does not change. -/
noncomputable def ptcStep (X : α → ℕ → ℝ) (s : PTCState α) : PTCState α :=
  match s.phase with
  | .explore =>
    M.ptcDecide e S g T γ X s (M.ptcEstimate γ (S.level T) (S.radius T) X s.counts)
  | _ => s

/-- The state of `Plan-Test-Commit` at the start of the iteration `i` (from `0`) [INC-P018,
alg:ptc]: at first each arm has been pulled `n_0` times, `r = 0` and there is no plan. After the end
of the exploration the state is constant, and its counts are those of the exploration. -/
noncomputable def ptcState (X : α → ℕ → ℝ) (i : ℕ) : PTCState α :=
  (M.ptcStep e S g T γ X)^[i]
    { counts := fun _ ↦ initialPulls T, margin := 0, plan := none, phase := .explore }

/-- `Plan-Test-Commit` **commits to the arm** `k` on the stacks `X`. -/
def PTCCommits (X : α → ℕ → ℝ) (k : α) : Prop :=
  ∃ i, (M.ptcState e S g T γ X i).phase = .commit k

/-- **Known case**: with one parameter, `Plan-Test-Commit` commits at the first test, after the
`n_0` first pulls of each arm, to an arm which is optimal. -/
lemma ptcCommits_of_subsingleton [Subsingleton Θ] (θ : Θ) (X : α → ℕ → ℝ) :
    ∃ k, gap (M.target θ) k = 0 ∧
      M.ptcState e S g T γ X 1 = ⟨fun _ ↦ initialPulls T, 0, none, .commit k⟩ := by
  set k := BatchedBandits.firstArgmax e fun a ↦ (M.target θ a)[id] with hk
  have h0 : gap (M.target θ) k = 0 := le_antisymm (sub_nonpos.2 (ciSup_le fun a ↦
    BatchedBandits.firstArgmax_spec e (fun a ↦ (M.target θ a)[id]) a)) gap_nonneg
  refine ⟨k, h0, ?_⟩
  change M.ptcDecide e S g T γ X _ (M.ptcEstimate γ (S.level T) (S.radius T) X _) = _
  rw [Subsingleton.elim (M.ptcEstimate γ (S.level T) (S.radius T) X _) θ]
  refine ite_eq_left fun ϑ hϑ ↦ ?_
  have h1 : 0 < gap (M.target ϑ) k := hϑ.1
  rw [Subsingleton.elim ϑ θ, h0] at h1
  exact (lt_irrefl _ h1).elim

/-- `Plan-Test-Commit` ends its exploration by **playing UCB1** on the stacks `X`. -/
def PTCFallsBack (X : α → ℕ → ℝ) : Prop := ∃ i, (M.ptcState e S g T γ X i).phase = .fallback

omit [MeasurableSpace α] in
open Classical in
/-- The arm that `Plan-Test-Commit` pulls after the history `h` in the state `s`: during the
exploration, the first arm, in the order `e`, with the most pulls left; then the arm of the
commitment, or that of UCB1 on the history that follows the exploration. -/
noncomputable def ptcPlay (s : PTCState α) {n : ℕ} (h : Fin n → α × ℝ) : α :=
  match s.phase with
  | .explore => BatchedBandits.firstArgmax e fun k ↦ (s.counts k : ℝ) - onlineCount k h
  | .commit k => k
  | .fallback => BatchedBandits.ucbArm e (n - ∑ k, s.counts k)
      (pairsHist fun j ↦ h ⟨∑ k, s.counts k + j, by omega⟩)

open Classical in
/-- The arm of `Plan-Test-Commit` at the round `n` (from `0`) after the history `h`
[INC-P018, alg:ptc]: UCB1 if `T < T_0`; otherwise `ptcPlay` in the state of the first iteration that
ends the exploration or whose pulls are not all made. If there is none, an arbitrary arm: this has
probability `0` before the round `T` [INC-P018, lem:risk]. -/
noncomputable def ptcArm {n : ℕ} (h : Fin n → α × ℝ) : α :=
  if T < S.start then BatchedBandits.ucbArm e n (pairsHist h)
  else if hi : ∃ i, (M.ptcState e S g T γ (observedStack h) i).phase ≠ .explore ∨
      ∃ k, onlineCount k h < (M.ptcState e S g T γ (observedStack h) i).counts k then
    ptcPlay e (M.ptcState e S g T γ (observedStack h) (Nat.find hi)) h
  else Classical.arbitrary α

/-- The history of the `T` rounds of `Plan-Test-Commit` in the stack model, on the stacks `X`: the
pull of the arm `k` that follows `u` earlier pulls of `k` returns `X k u`. -/
noncomputable def ptcHist (X : α → ℕ → ℝ) : Fin T → α × ℝ :=
  stackHist (fun _ h ↦ M.ptcArm e S g T γ h) X T

/-- Known case: `ptcHist` is the history of the stack model with prior data of [INC-P016], for the
choices `ptcArm`; these do not read the randomisation. -/
lemma priorStackHist_ptcArm {𝒵 𝒱 : Type*} (G : 𝒵 → Θ → EReal) (x : 𝒵 × 𝒱 × (α → ℕ → ℝ)) :
    priorStackHist (fun _ y ↦ M.ptcArm e S g T (G y.1) y.2.2) T x =
      M.ptcHist e S g T (G x.1) x.2.2 := rfl

/-- The learner **`Plan-Test-Commit`** [INC-P018, def:ptc], for the order `e` of the arms, the
schedule `S`, the tolerances `g T` and the prior evidence `G T`. -/
noncomputable def planTestCommit {𝒵 : ℕ → Type*} [∀ T, MeasurableSpace (𝒵 T)] (g : ℕ → ℝ)
    (G : (T : ℕ) → 𝒵 T → Θ → EReal) (T : ℕ) : PriorDataAlgorithm (𝒵 T) α :=
  PriorDataAlgorithm.ofArms fun _ p ↦ M.ptcArm e S (g T) T (G T p.1) p.2

/-- `Plan-Test-Commit` with the **evidence of the source data** [INC-P018, def:evidence and
def:ptc], the default of the paper. It depends neither on the parameter nor on the size rule. -/
noncomputable def sourcePlanTestCommit [Fintype ι] (g : ℕ → ℝ) :
    ℕ → PriorDataAlgorithm (Source ι) α :=
  M.planTestCommit e S g fun T ↦ M.sourceEvidence (S.level T) (S.maxPulls T)

end StructuredModel

end Incognita.TransferBandits
