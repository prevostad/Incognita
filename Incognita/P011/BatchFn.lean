/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForLML.Probability.HasCondDistrib
public import Incognita.ForMathlib.Probability.Kernel.Pi
public import Incognita.P011.Prefix
public import LMLExplore.Probability.Kernel.Composition.KernelLemmas
public import LeanMachineLearning.SequentialLearning.Deterministic
public import LeanMachineLearning.SequentialLearning.IonescuTulceaSpace
public import LeanMachineLearning.SequentialLearning.StationaryEnv
public import Mathlib.Probability.Kernel.CondDistrib

/-! # P011, `lem:batchfn`: a deterministic batched learner fixes the actions of a batch at its start

[INC-P011, Lemma `lem:batchfn`]: a deterministic learner `π` batched on a grid `κ` computes, at the
start `s = κ.t k` of the batch `k + 1`, all its actions of the batch, by feeding itself dummy
rewards `0` (Step 1 of the paper's proof); given the history `H_s`, the rewards of the batch are
then independent with the laws of these actions. In `𝓜_0`, the functions of two grids with the
same first `k` ends coincide.

The functions `σ_t` of the paper are built from the **virtual histories** `T f m j v`: the history
`v` of the first `m` rounds, continued for `j` rounds by the actions `f n` of the learner, with the
reward `0` at each added round (`exists_virtualHist`). The rounds are those of LML, from `0`.

## Main statements

* `Incognita.P011.virtualHist_agree`: on a trajectory whose actions are those of `f`, the virtual
  history of the batch has the true actions, and the true rewards before its start (Steps 1–2).
* `Incognita.P011.action_ae_eq_batch`: item (i), `A_n = σ_n(H_s)` almost surely.
* `Incognita.P011.hasCondDistrib_batch_rewards`: item (ii), as a conditional distribution
  (Step 3, by induction on the number of rewards).
* `Incognita.P011.batch_actions`: the frozen statement `Incognita.Statements.P011.batch_actions`.
* `Incognita.P011.batch_actions_model`: the frozen statement
  `Incognita.Statements.P011.batch_actions_model` (Step 4).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

namespace Incognita.P011

open Incognita.BatchedBandits

section Lemmas

variable {α : Type*} [MeasurableSpace α]

/-! ### Virtual histories -/

omit [MeasurableSpace α] in
/-- [INC-P011, proof of Lemma `lem:batchfn`, Step 1] The **virtual histories**: for action
functions `f n` (one per round `n`), a length `m` and `j` further rounds, a map `T f m j` from the
histories of the rounds `< m` to those of the rounds `< m + j`, which continues the history by the
actions `f n` at the rounds `m ≤ n < m + j`, each with the reward `0`. -/
lemma exists_virtualHist :
    ∃ T : ((n : ℕ) → Hist Unit α ℝ n × Unit → α) → (m j : ℕ) → Hist Unit α ℝ m →
        Hist Unit α ℝ (m + j),
      (∀ f m v, T f m 0 v = v) ∧
      ∀ f m j v, T f m (j + 1) v =
        Fin.snoc (α := fun _ ↦ Round Unit α ℝ) (T f m j v) ((), f (m + j) (T f m j v, ()), 0) :=
  ⟨fun f m j ↦ Nat.rec (motive := fun j ↦ Hist Unit α ℝ m → Hist Unit α ℝ (m + j)) id
    (fun j ih v ↦ Fin.snoc (α := fun _ ↦ Round Unit α ℝ) (ih v) ((), f (m + j) (ih v, ()), 0)) j,
    fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

section Virtual

variable {T : ((n : ℕ) → Hist Unit α ℝ n × Unit → α) → (m j : ℕ) → Hist Unit α ℝ m →
    Hist Unit α ℝ (m + j)}
  (hT0 : ∀ f m v, T f m 0 v = v)
  (hT1 : ∀ f m j v, T f m (j + 1) v =
    Fin.snoc (α := fun _ ↦ Round Unit α ℝ) (T f m j v) ((), f (m + j) (T f m j v, ()), 0))
include hT0 hT1

/-- The virtual histories of measurable action functions are measurable. -/
lemma measurable_virtualHist {f : (n : ℕ) → Hist Unit α ℝ n × Unit → α}
    (hf : ∀ n, Measurable (f n)) (m j : ℕ) : Measurable (T f m j) := by
  induction j with
  | zero =>
    have h : T f m 0 = id := funext (hT0 f m)
    rw [h]
    exact measurable_id
  | succ j ih =>
    have h : T f m (j + 1) = fun v ↦ Fin.snoc (α := fun _ ↦ Round Unit α ℝ) (T f m j v)
        ((), f (m + j) (T f m j v, ()), 0) := funext (hT1 f m j)
    rw [h]
    refine Measurable.of_eval fun i ↦ ?_
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact measurable_const.prodMk (((hf _).comp (ih.prodMk measurable_const)).prodMk
        measurable_const)
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp ih

omit [MeasurableSpace α] in
/-- [INC-P011, proof of Lemma `lem:batchfn`, Step 4] The virtual histories of the first `J` rounds
after `m` read the action functions only at these rounds. -/
lemma virtualHist_congr {f f' : (n : ℕ) → Hist Unit α ℝ n × Unit → α} {m J : ℕ}
    (hff' : ∀ n, m ≤ n → n < m + J → f n = f' n) {j : ℕ} (hj : j ≤ J) :
    T f m j = T f' m j := by
  induction j with
  | zero => exact funext fun v ↦ (hT0 f m v).trans (hT0 f' m v).symm
  | succ j ih =>
    funext v
    rw [hT1, hT1, ih (by omega), hff' (m + j) (by omega) (by omega)]

omit [MeasurableSpace α] in
/-- [INC-P011, proof of Lemma `lem:batchfn`, Steps 1–2] Let the action functions `f n` read, at the
rounds `m ≤ n < e`, only the actions and the rewards of the rounds `< m`, and let `ω` be a
trajectory whose actions are those of `f`. Then, up to the round `e`, the virtual history of the
history of the first `m` rounds of `ω` has the actions of `ω`, and its rewards before `m`. -/
lemma virtualHist_agree {f : (n : ℕ) → Hist Unit α ℝ n × Unit → α} {m e : ℕ}
    (hf : ∀ n, m ≤ n → n < e → ∀ h h' : Hist Unit α ℝ n, (∀ i, (h i).action = (h' i).action) →
      (∀ i : Fin n, (i : ℕ) < m → (h i).feedback = (h' i).feedback) → f n (h, ()) = f n (h', ()))
    {ω : ℕ → Round Unit α ℝ} (hω : ∀ n, (ω n).action = f n (IT.hist n ω, ())) :
    ∀ j, m + j ≤ e → ∀ i : Fin (m + j), (T f m j (IT.hist m ω) i).action = (ω i).action ∧
      ((i : ℕ) < m → (T f m j (IT.hist m ω) i).feedback = (ω i).feedback) := by
  intro j
  induction j with
  | zero =>
    intro _ i
    rw [hT0]
    exact ⟨rfl, fun _ ↦ rfl⟩
  | succ j ih =>
    intro hj i
    rw [hT1]
    obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last (n := m + j) i
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      exact ih (by omega) i
    · simp only [Fin.snoc_last, Fin.val_last]
      refine ⟨?_, fun h ↦ by omega⟩
      change f (m + j) (T f m j (IT.hist m ω), ()) = (ω (m + j)).action
      rw [hω]
      exact hf (m + j) (by omega) (by omega) _ _ (fun i ↦ (ih (by omega) i).1)
        (fun i hi ↦ (ih (by omega) i).2 hi)

end Virtual

/-! ### Deterministic learners -/

variable [MeasurableSingletonClass α]

/-- The action function of a deterministic learner batched on `κ` reads, during the batch `k + 1`,
only the actions and the rewards of the rounds `< κ.t k`. -/
lemma nextAction_eq_of_isBatched {K : ℕ} {π : Algorithm Unit α ℝ} [π.IsDeterministic]
    {κ : Grid K} (hπ : IsBatched π κ) {k n : ℕ} (h1 : κ.t k ≤ n) (h2 : n < κ.t (k + 1))
    (h h' : Hist Unit α ℝ n) (ha : ∀ i, (h i).action = (h' i).action)
    (hy : ∀ i : Fin n, (i : ℕ) < κ.t k → (h i).feedback = (h' i).feedback) :
    π.nextAction n (h, ()) = π.nextAction n (h', ()) := by
  have := isBatched_iff.mp hπ k n h1 h2 h h' ha hy
  rw [π.policy_eq_deterministic n, Kernel.deterministic_apply, Kernel.deterministic_apply] at this
  exact dirac_eq_dirac_iff.mp this

/-- Two deterministic learners with the same policy at the round `n` have the same action function
at `n` (a Dirac mass determines its point). -/
lemma nextAction_eq_of_policy_eq {π π' : Algorithm Unit α ℝ} [π.IsDeterministic]
    [π'.IsDeterministic] {n : ℕ} (h : π.policy n = π'.policy n) :
    π.nextAction n = π'.nextAction n := by
  funext x
  have h' := congrArg (fun η ↦ η x) h
  simp only [π.policy_eq_deterministic n, π'.policy_eq_deterministic n,
    Kernel.deterministic_apply] at h'
  exact dirac_eq_dirac_iff.mp h'

/-! ### Items (i) and (ii) -/

section Batch

variable [Countable α]

/-- [INC-P011, Lemma `lem:batchfn`(i)] For a deterministic learner `π` batched on `κ` and a round
`n` of the batch `k + 1` (`κ.t k ≤ n < κ.t (k + 1)`, rounds from `0`), the action `A_n` is almost
surely the action of the round `n` in the virtual history of `H_(κ.t k)`, in every environment
`ν`. -/
lemma action_ae_eq_batch
    {T : ((n : ℕ) → Hist Unit α ℝ n × Unit → α) → (m j : ℕ) → Hist Unit α ℝ m →
      Hist Unit α ℝ (m + j)}
    (hT0 : ∀ f m v, T f m 0 v = v)
    (hT1 : ∀ f m j v, T f m (j + 1) v =
      Fin.snoc (α := fun _ ↦ Round Unit α ℝ) (T f m j v) ((), f (m + j) (T f m j v, ()), 0))
    {K : ℕ} {κ : Grid K} {π : Algorithm Unit α ℝ} [π.IsDeterministic] (hπ : IsBatched π κ)
    (k : ℕ) (ν : Kernel α ℝ) [IsMarkovKernel ν] {n : ℕ} (h1 : κ.t k ≤ n) (h2 : n < κ.t (k + 1)) :
    ∀ᵐ ω ∂(trajMeasure π (Environment.bandit ν)), IT.action n ω =
      (T π.nextAction (κ.t k) (n + 1 - κ.t k) (IT.hist (κ.t k) ω) ⟨n, by omega⟩).action := by
  filter_upwards [(IT.isAlgEnvSeq_trajMeasure π
    (Environment.bandit ν)).action_ae_all_eq_nextAction] with ω hω
  exact ((virtualHist_agree hT0 hT1 (f := π.nextAction) (e := κ.t (k + 1))
    (fun _ h1 h2 ↦ nextAction_eq_of_isBatched hπ h1 h2) (fun n ↦ hω n) (n + 1 - κ.t k)
    (by omega) ⟨n, by omega⟩).1).symm

omit [MeasurableSingletonClass α] [Countable α] in
/-- [INC-P011, Lemma `lem:batchfn`(ii), proof, Step 3] Let `σ n` be measurable functions of the
history `H_s` of the first `s` rounds with `A_n = σ n (H_s)` almost surely at the rounds
`s ≤ n < e`. Then, for `s + m ≤ e`, given `H_s`, the rewards of the rounds `s, …, s + m - 1` are
independent with the laws `ν (σ n (H_s))`: their conditional distribution is the product kernel. By
induction on `m`: given `H_s` and the first `m` rewards, the reward of the round `s + m` has the
law `ν (A_(s+m)) = ν (σ (s + m) (H_s))`. -/
lemma hasCondDistrib_batch_rewards (ν : Kernel α ℝ) [IsMarkovKernel ν] (π : Algorithm Unit α ℝ)
    {s e : ℕ} (σ : ℕ → Hist Unit α ℝ s → α) (hσm : ∀ n, Measurable (σ n))
    (hA : ∀ n, s ≤ n → n < e → ∀ᵐ ω ∂(trajMeasure π (Environment.bandit ν)),
      IT.action n ω = σ n (IT.hist s ω)) :
    ∀ m, s + m ≤ e → ∀ η : Kernel (Hist Unit α ℝ s) (Fin m → ℝ), IsMarkovKernel η →
      (∀ v, η v = Measure.pi fun i : Fin m ↦ ν (σ (s + i) v)) →
      HasCondDistrib (fun ω (i : Fin m) ↦ IT.feedback (s + i) ω) (IT.hist s) η
        (trajMeasure π (Environment.bandit ν)) := by
  intro m
  induction m with
  | zero =>
    intro _ η _ hη
    have hc : (fun (ω : ℕ → Round Unit α ℝ) (i : Fin 0) ↦ IT.feedback (s + i) ω) =
        fun _ ↦ (Fin.elim0 : Fin 0 → ℝ) := by
      funext ω i
      exact i.elim0
    have hη' : η = Kernel.const _ (Measure.dirac (Fin.elim0 : Fin 0 → ℝ)) := by
      ext1 v
      rw [hη, Kernel.const_apply, Measure.pi_of_empty]
      exact congrArg _ (Subsingleton.elim _ _)
    rw [hc, hη']
    exact Incognita.hasCondDistrib_const_dirac (IT.measurable_hist s) _
  | succ m ih =>
    intro hm η' _ hη'
    obtain ⟨η, hηm, hη⟩ := exists_kernel_pi (fun i : Fin m ↦ ν.comap (σ (s + i)) (hσm _))
    have h1 := ih (by omega) η hηm fun v ↦ hη v
    have hfb := IT.hasCondDistrib_feedback π (Environment.bandit ν) (s + m)
    let G : (Hist Unit α ℝ (s + m) × Unit) × α → (Hist Unit α ℝ s × (Fin m → ℝ)) × α :=
      fun x ↦ ((fun i ↦ x.1.1 (Fin.castLE (by omega) i),
        fun i ↦ (x.1.1 ⟨s + i, by omega⟩).feedback), x.2)
    have hG : Measurable G := by
      refine (Measurable.prodMk (Measurable.prodMk ?_ ?_) measurable_snd)
      · exact Measurable.of_eval fun i ↦
          (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
      · exact Measurable.of_eval fun i ↦ Round.measurable_feedback.comp
          ((measurable_pi_apply _).comp (measurable_fst.comp measurable_fst))
    have hfb' : HasCondDistrib (IT.feedback (s + m))
        (fun ω ↦ ((IT.hist (s + m) ω, IT.obs (s + m) ω), IT.action (s + m) ω))
        ((ν.prodMkLeft (Hist Unit α ℝ s × (Fin m → ℝ))).comap G hG)
        (trajMeasure π (Environment.bandit ν)) := by
      convert hfb using 1
      ext1 x
      rfl
    have h3 := hfb'.comp_right
    have h4 : HasCondDistrib (IT.feedback (s + m))
        (fun ω ↦ ((IT.hist s ω, fun i : Fin m ↦ IT.feedback (s + i) ω), σ (s + m) (IT.hist s ω)))
        (ν.prodMkLeft (Hist Unit α ℝ s × (Fin m → ℝ))) (trajMeasure π (Environment.bandit ν)) := by
      refine h3.congr ?_ (ae_eq_refl _)
      filter_upwards [hA (s + m) (by omega) (by omega)] with ω hω
      rw [← hω]
      rfl
    have h5 : HasCondDistrib (IT.feedback (s + m))
        (fun ω ↦ (IT.hist s ω, fun i : Fin m ↦ IT.feedback (s + i) ω))
        ((ν.comap (σ (s + m)) (hσm _)).prodMkRight (Fin m → ℝ))
        (trajMeasure π (Environment.bandit ν)) := by
      convert Incognita.HasCondDistrib.of_prodMk_comp ((hσm (s + m)).comp measurable_fst) h4
        using 1
      ext1 x
      rfl
    have h6 := h1.compProd h5
    rw [Kernel.compProd_prodMkRight_eq_prod] at h6
    have h7 := h6.comp_left measurable_snoc
    have hY : (fun (ω : ℕ → Round Unit α ℝ) (i : Fin (m + 1)) ↦ IT.feedback (s + i) ω) =
        (fun p : (Fin m → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2) ∘
          (fun (ω : ℕ → Round Unit α ℝ) ↦
            (fun i : Fin m ↦ IT.feedback (s + i) ω, IT.feedback (s + m) ω)) := by
      funext ω i
      obtain ⟨i, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
      · simp [Fin.snoc_castSucc]
      · simp [Fin.snoc_last]
    have hK : η' = (η ×ₖ ν.comap (σ (s + m)) (hσm _)).map
        (fun p : (Fin m → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) p.1 p.2) := by
      ext1 v
      rw [hη', Kernel.map_apply _ measurable_snoc, Kernel.prod_apply, hη, Kernel.comap_apply]
      have := map_snoc_prod_pi (fun i : Fin (m + 1) ↦ ν (σ (s + i) v))
      simp only [Fin.val_castSucc, Fin.val_last] at this
      exact this.symm
    rw [hK]
    convert h7 using 2

/-- [INC-P011, Lemma `lem:batchfn`, items (i)–(ii)] For a deterministic learner `π` batched on `κ`
and the batch `k + 1`, the functions `σ n`, the actions of the virtual history of `H_(κ.t k)`
(Step 1), are measurable, give the actions of the batch (i), and, given `H_(κ.t k)`, the rewards of
the batch are independent with the laws `ν (σ n (H_(κ.t k)))` (ii), for every instance `ν`. -/
theorem batch_core
    {T : ((n : ℕ) → Hist Unit α ℝ n × Unit → α) → (m j : ℕ) → Hist Unit α ℝ m →
      Hist Unit α ℝ (m + j)}
    (hT0 : ∀ f m v, T f m 0 v = v)
    (hT1 : ∀ f m j v, T f m (j + 1) v =
      Fin.snoc (α := fun _ ↦ Round Unit α ℝ) (T f m j v) ((), f (m + j) (T f m j v, ()), 0))
    {K : ℕ} (κ : Grid K) (π : Algorithm Unit α ℝ) [π.IsDeterministic] (hπ : IsBatched π κ)
    (k : ℕ) (σ : ℕ → Hist Unit α ℝ (κ.t k) → α)
    (hσ : ∀ n v, σ n v = (T π.nextAction (κ.t k) (n + 1 - κ.t k) v ⟨n, by omega⟩).action) :
    (∀ n, Measurable (σ n)) ∧
      ∀ (ν : Kernel α ℝ) [IsMarkovKernel ν],
        (∀ n : ℕ, κ.t k ≤ n → n < κ.t (k + 1) →
          ∀ᵐ ω ∂(trajMeasure π (Environment.bandit ν)),
            IT.action n ω = σ n (IT.hist (κ.t k) ω)) ∧
        ∀ᵐ h ∂((trajMeasure π (Environment.bandit ν)).map (IT.hist (κ.t k))),
          condDistrib (fun ω (i : Fin (κ.t (k + 1) - κ.t k)) ↦ IT.feedback (κ.t k + i) ω)
              (IT.hist (κ.t k)) (trajMeasure π (Environment.bandit ν)) h =
            Measure.pi (fun i : Fin (κ.t (k + 1) - κ.t k) ↦ ν (σ (κ.t k + i) h)) := by
  have hσm : ∀ n, Measurable (σ n) := fun n ↦ by
    have h : σ n = fun v ↦
        (T π.nextAction (κ.t k) (n + 1 - κ.t k) v ⟨n, by omega⟩).action := funext (hσ n)
    rw [h]
    exact Round.measurable_action.comp ((measurable_pi_apply _).comp
      (measurable_virtualHist hT0 hT1 π.measurable_nextAction _ _))
  refine ⟨hσm, fun ν _ ↦ ?_⟩
  have hA : ∀ n, κ.t k ≤ n → n < κ.t (k + 1) → ∀ᵐ ω ∂(trajMeasure π (Environment.bandit ν)),
      IT.action n ω = σ n (IT.hist (κ.t k) ω) := fun n h1 h2 ↦ by
    filter_upwards [action_ae_eq_batch hT0 hT1 hπ k ν h1 h2] with ω hω
    rw [hω, hσ]
  refine ⟨hA, ?_⟩
  obtain ⟨η, hηm, hη⟩ := exists_kernel_pi
    (fun i : Fin (κ.t (k + 1) - κ.t k) ↦ ν.comap (σ (κ.t k + i)) (hσm _))
  have hκ : κ.t k < κ.t (k + 1) := κ.strictMono (by omega)
  have h := hasCondDistrib_batch_rewards ν π σ hσm hA _ (by omega) η hηm fun v ↦ hη v
  filter_upwards [h.condDistrib_ae_eq] with x hx
  rw [hx, hη]
  rfl

end Batch

end Lemmas

/-- [INC-P011, Lemma `lem:batchfn`, items (i) and (ii)] Let `κ = (s_k)_k` be a grid, `π` a
deterministic learner batched on `κ`, and `k ≥ 0`. For every round `t` with `s_k < t ≤ s_(k+1)`
there is a function `σ_t` from the histories of length `s_k` to the arms such that, for every
instance `ν`, (i) `A_t = σ_t(H_(s_k))` almost surely, and (ii) conditionally on `H_(s_k)`, the
rewards `Y_t`, `s_k < t ≤ s_(k+1)`, are independent and `Y_t` has the law `ν_(σ_t(H_(s_k)))`.
Rounds from `0` (LML); the hypothesis `K ≥ 2` is not used. -/
theorem batch_actions {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α) (κ : Incognita.BatchedBandits.Grid (Fintype.card α))
    (π : Learning.Algorithm Unit α ℝ) (hdet : π.IsDeterministic)
    (hπ : Incognita.BatchedBandits.IsBatched π κ) (k : ℕ) :
    ∃ σ : ℕ → Learning.Hist Unit α ℝ (κ.t k) → α, (∀ n, Measurable (σ n)) ∧
      ∀ (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν],
        (∀ n : ℕ, κ.t k ≤ n → n < κ.t (k + 1) →
          ∀ᵐ ω ∂(Learning.trajMeasure π (Learning.Environment.bandit ν)),
            Learning.IT.action n ω = σ n (Learning.IT.hist (κ.t k) ω)) ∧
        ∀ᵐ h ∂((Learning.trajMeasure π (Learning.Environment.bandit ν)).map
            (Learning.IT.hist (κ.t k))),
          ProbabilityTheory.condDistrib
              (fun ω (i : Fin (κ.t (k + 1) - κ.t k)) ↦ Learning.IT.feedback (κ.t k + i) ω)
              (Learning.IT.hist (κ.t k))
              (Learning.trajMeasure π (Learning.Environment.bandit ν)) h =
            MeasureTheory.Measure.pi
              (fun i : Fin (κ.t (k + 1) - κ.t k) ↦ ν (σ (κ.t k + i) h)) := by
  obtain ⟨T, hT0, hT1⟩ := exists_virtualHist (α := α)
  exact ⟨_, batch_core hT0 hT1 κ π hπ k _ fun _ _ ↦ rfl⟩

/-- [INC-P011, Lemma `lem:batchfn`, last claim] Let `Π = (π^κ)_κ` be a deterministic learner of
`𝓜_0`. The functions `σ_t` of items (i)–(ii), for `π^κ` on `κ`, can be chosen so that, if `κ'` is a
grid with the same first `k` ends as `κ` and `t ≤ s'_(k+1)`, the functions `σ_t` of `π^κ` and of
`π^(κ')` coincide (Step 4: the policies of the rounds of the batch coincide, and the virtual
histories read only them). Rounds from `0`; the hypothesis `K ≥ 2` is not used. -/
theorem batch_actions_model {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (_hK : 2 ≤ Fintype.card α)
    (π : Incognita.BatchedBandits.Grid (Fintype.card α) → Learning.Algorithm Unit α ℝ)
    (hdet : ∀ κ, (π κ).IsDeterministic) (hπ : Incognita.BatchedBandits.InfoModel (0 : ℕ∞) π) :
    ∃ σ : Incognita.BatchedBandits.Grid (Fintype.card α) → (m : ℕ) → ℕ →
        Learning.Hist Unit α ℝ m → α,
      (∀ κ m n, Measurable (σ κ m n)) ∧
      (∀ (κ : Incognita.BatchedBandits.Grid (Fintype.card α)) (k : ℕ)
          (ν : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ν],
        (∀ n : ℕ, κ.t k ≤ n → n < κ.t (k + 1) →
          ∀ᵐ ω ∂(Learning.trajMeasure (π κ) (Learning.Environment.bandit ν)),
            Learning.IT.action n ω = σ κ (κ.t k) n (Learning.IT.hist (κ.t k) ω)) ∧
        ∀ᵐ h ∂((Learning.trajMeasure (π κ) (Learning.Environment.bandit ν)).map
            (Learning.IT.hist (κ.t k))),
          ProbabilityTheory.condDistrib
              (fun ω (i : Fin (κ.t (k + 1) - κ.t k)) ↦ Learning.IT.feedback (κ.t k + i) ω)
              (Learning.IT.hist (κ.t k))
              (Learning.trajMeasure (π κ) (Learning.Environment.bandit ν)) h =
            MeasureTheory.Measure.pi
              (fun i : Fin (κ.t (k + 1) - κ.t k) ↦ ν (σ κ (κ.t k) (κ.t k + i) h))) ∧
      ∀ (κ κ' : Incognita.BatchedBandits.Grid (Fintype.card α)) (k n : ℕ),
        (∀ j : ℕ, 1 ≤ j → j ≤ k → κ.t j = κ'.t j) →
        κ.t k ≤ n → n < κ.t (k + 1) → n < κ'.t (k + 1) →
        σ κ (κ.t k) n = σ κ' (κ.t k) n := by
  obtain ⟨T, hT0, hT1⟩ := exists_virtualHist (α := α)
  refine ⟨fun κ m n v ↦ (T (Algorithm.nextAction (π κ) (h_det := hdet κ)) m (n + 1 - m) v
    ⟨n, by omega⟩).action, fun κ m n ↦ ?_, fun κ k ν _ ↦ ?_,
    fun κ κ' k n hκκ' h1 h2 h3 ↦ ?_⟩
  · have := hdet κ
    exact Round.measurable_action.comp ((measurable_pi_apply _).comp
      (measurable_virtualHist hT0 hT1 (π κ).measurable_nextAction _ _))
  · have := hdet κ
    exact (batch_core hT0 hT1 κ (π κ) (hπ.isBatched κ) k _ fun _ _ ↦ rfl).2 ν
  · have := hdet κ
    have := hdet κ'
    have hpol := policy_eq_of_t_eq hπ (g := κ) (g' := κ') (ℓ := k) hκκ' (t := n + 1)
      (le_min h2 h3)
    funext v
    beta_reduce
    rw [virtualHist_congr hT0 hT1 (f := (π κ).nextAction) (f' := (π κ').nextAction)
      (J := n + 1 - κ.t k)
      (fun n' _ hn' ↦ nextAction_eq_of_policy_eq (hpol n' (by omega))) le_rfl]

end Incognita.P011
