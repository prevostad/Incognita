/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.StackRun
public import Incognita.TransferBandits.BlockCappedUCB
public import Incognita.TransferBandits.OnlineKL
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi

/-! # P010, `lem:stack`: the stack model has the law of the game

Proof of [INC-P010, Lemma `lem:stack`]. The paper proves it round by round: given the history, the
event "the arm `k` is pulled after `j` earlier pulls of `k`" reads only the other values of the
stacks, so it is independent of `X_{k,j}`, the reward it receives. That argument is
[INC-P000, Lemma `lem:stacks`(i)], formalised as `Incognita.P000.isAlgEnvSeq_stackRun`: a strategy
of a prior bandit game played on LML's reward array is a run of the algorithm. The proof here
uses it for the strategy that ignores its randomisation and plays the choices `f`:

1. the choice functions `f n` are measurable, since `π` is a kernel
   (`measurable_of_policy_eq_dirac`);
2. the history of that strategy is the stack model (`state_snd_eq_stackHist`);
3. its run on the array is a run of the deterministic algorithm of `f` against `ν`, so its law is
   `onlineKernel π ν T s` (`onlineKernel_apply_eq_map_stackHist`);
4. independent stacks `X k u ∼ ν k` on any probability space have the law of the array, the
   product `⊗_k ⊗_u ν k` (`map_stacks_eq_infinitePi`).

## Main statements

* `Incognita.P010.stack_model`: the frozen statement `Incognita.Statements.P010.stack_model`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Incognita.TransferBandits

open scoped unitInterval

namespace Incognita.P010

section Steps

variable {α : Type*} [MeasurableSpace α]

/-- The choice functions of a learner whose kernels at the source data `s` are the Dirac masses at
`f n h` are measurable: `h ↦ δ_{f n h}` is the section at `s` of a kernel, and `f n h = a` exactly
when `δ_{f n h}({a}) = 1`. -/
lemma measurable_of_policy_eq_dirac [Countable α] [MeasurableSingletonClass α]
    {π : TransferAlgorithm α} {s : Source α} {f : (n : ℕ) → (Fin n → α × ℝ) → α}
    (hπ : ∀ n h, π.policy n (s, h) = Measure.dirac (f n h)) (n : ℕ) : Measurable (f n) := by
  have hm : Measurable fun h : Fin n → α × ℝ ↦ Measure.dirac (f n h) := by
    have h_eq : (fun h : Fin n → α × ℝ ↦ Measure.dirac (f n h)) =
        fun h ↦ π.policy n (s, h) := funext fun h ↦ (hπ n h).symm
    rw [h_eq]
    exact (π.policy n).measurable.comp measurable_prodMk_left
  refine measurable_to_countable' fun a ↦ ?_
  have h_pre : f n ⁻¹' {a} = (fun h ↦ Measure.dirac (f n h) {a}) ⁻¹' {1} := by
    ext h
    by_cases hfa : f n h = a
    · simp [hfa, Measure.dirac_apply' _ (measurableSet_singleton a)]
    · simp [hfa, Measure.dirac_apply' _ (measurableSet_singleton a)]
  rw [h_pre]
  exact (Measure.measurable_coe (measurableSet_singleton a)).comp hm (measurableSet_singleton 1)

/-- The history of a prior game whose strategy plays the choices `f` of the previous rounds
(ignoring the randomisation) is the stack model of `f` on its stacks. -/
lemma state_snd_eq_stackHist [DecidableEq α] (g : PriorStrategy α)
    (f : (n : ℕ) → (Fin n → α × ℝ) → α) (hg : ∀ r p, g.act r p = f r p.2) (ω : SourceSpace α) :
    ∀ n, (g.state ω n).2 = stackHist f ω.2 n
  | 0 => funext fun i ↦ i.elim0
  | n + 1 => by
    have ih := state_snd_eq_stackHist g f hg ω n
    have hc : ∀ a, (g.state ω n).1 a = onlineCount a (stackHist f ω.2 n) := by
      intro a
      rw [PriorStrategy.state_fst_eq_card, ih, onlineCount]
      congr
    rw [PriorStrategy.state_succ, stackHist_succ]
    simp only [MeasurableEquiv.finSuccProd_symm_apply]
    rw [hg, ih, hc]

/-- The stack model of measurable choice functions is measurable in the stacks. -/
lemma measurable_stackHist [Finite α] [MeasurableSingletonClass α]
    {f : (n : ℕ) → (Fin n → α × ℝ) → α} (hfm : ∀ n, Measurable (f n)) (T : ℕ) :
    Measurable fun x : α → ℕ → ℝ ↦ stackHist f x T := by
  classical
  let g : PriorStrategy α := ⟨fun r p ↦ f r p.2, fun r ↦ (hfm r).comp measurable_snd⟩
  have h_eq : (fun x : α → ℕ → ℝ ↦ stackHist f x T) =
      fun x ↦ (g.state ((fun _ ↦ 0 : ℕ → I), x) T).2 :=
    funext fun x ↦ (state_snd_eq_stackHist g f (fun _ _ ↦ rfl) ((fun _ ↦ 0 : ℕ → I), x) T).symm
  rw [h_eq]
  exact ((g.measurable_state T).comp (measurable_const.prodMk measurable_id)).snd

/-- **The law of the stack model on the product space.** For a learner whose kernels at the
source data `s` are the Dirac masses at measurable choices `f n h`, the stack model over `T`
rounds, with stacks of law `⊗_k ⊗_u ν k`, has the law `onlineKernel π ν T s`: on LML's array model
the strategy that plays `f` is a run of the deterministic algorithm of `f`
(`Incognita.P000.isAlgEnvSeq_stackRun`). -/
lemma onlineKernel_apply_eq_map_stackHist [Finite α] [MeasurableSingletonClass α]
    {π : TransferAlgorithm α} {s : Source α} {f : (n : ℕ) → (Fin n → α × ℝ) → α}
    (hfm : ∀ n, Measurable (f n)) (hπ : ∀ n h, π.policy n (s, h) = Measure.dirac (f n h))
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ) :
    onlineKernel π ν T s = (Measure.infinitePi fun a : α ↦ Measure.infinitePi fun _ : ℕ ↦ ν a).map
      (fun x ↦ stackHist f x T) := by
  classical
  have : Countable α := Finite.to_countable
  let alg : Algorithm Unit α ℝ := Algorithm.deterministic (fun n p ↦ f n (histPairs p.1))
    fun n ↦ (hfm n).comp ((measurable_histPairs n).comp measurable_fst)
  have halg : ∀ n (x : Fin n → α × ℝ), alg.policy n (pairsHist x, ()) = π.policy n (s, x) := by
    intro n x
    rw [hπ]
    simp [alg, Kernel.deterministic_apply]
  let g : PriorStrategy α := ⟨fun r p ↦ f r p.2, fun r ↦ (hfm r).comp measurable_snd⟩
  let e : α ≃ α := Equiv.refl α
  let A : ℕ → Bandits.ArrayModel.ProbSpace α ℝ → α :=
    fun n ω ↦ g.act n (ω.1, (g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).2)
  let R : ℕ → Bandits.ArrayModel.ProbSpace α ℝ → ℝ :=
    fun n ω ↦ ω.2 ((g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).1 (A n ω)) (e (A n ω))
  have hA : ∀ n ω, A n ω = g.act n (ω.1, (g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).2) :=
    fun _ _ ↦ rfl
  have hR : ∀ n ω,
      R n ω = ω.2 ((g.state (ω.1, fun a j ↦ ω.2 j (e a)) n).1 (A n ω)) (e (A n ω)) :=
    fun _ _ ↦ rfl
  have hg : ∀ (r : ℕ) (h : Fin r → α × ℝ), ∃ f' : I → α,
      (∀ u : ℕ → I, g.act r (u, h) = f' (u r)) ∧
        (volume : Measure I).map f' = alg.policy r (pairsHist h, ()) := by
    intro r h
    refine ⟨fun _ ↦ f r h, fun _ ↦ rfl, ?_⟩
    rw [halg, hπ, Measure.map_const, measure_univ, one_smul]
  have hseq := Incognita.P000.isAlgEnvSeq_stackRun (e := e) alg ν ν (fun _ ↦ rfl) hg hA hR
  have hT : Measurable fun (z : ℕ → α → ℝ) (a : α) (j : ℕ) ↦ z j a := by fun_prop
  have hsm := measurable_stackHist hfm T
  have h_hist : (fun ω ↦ histPairs (history (noObs _) A R T ω)) =
      ((fun x ↦ stackHist f x T) ∘ Prod.snd) ∘
        Prod.map id (fun (z : ℕ → α → ℝ) (a : α) (j : ℕ) ↦ z j a) := by
    funext ω
    rw [Incognita.P000.history_stackRun hA hR, histPairs_pairsHist,
      state_snd_eq_stackHist g f (fun _ _ ↦ rfl)]
    rfl
  rw [onlineKernel_apply_congr (π' := TransferAlgorithm.ofAlgorithm alg) ν
      (fun n x ↦ (halg n x).symm) T,
    onlineKernel_ofAlgorithm_apply hseq T s, h_hist,
    ← Measure.map_map (hsm.comp measurable_snd) (measurable_id.prodMap hT),
    ← sourceMeasure_eq_map_arrayMeasure, ← Measure.map_map hsm measurable_snd, sourceMeasure,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- **Independent stacks have the law of the array.** Measurable random variables `X k u`,
independent over `(k, u)` with `X k u ∼ ν k`, have the joint law `⊗_k ⊗_u ν k`. -/
lemma map_stacks_eq_infinitePi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Kernel α ℝ} [IsMarkovKernel ν] {X : α → ℕ → Ω → ℝ} (hXm : ∀ k u, Measurable (X k u))
    (hind : iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P) (hlaw : ∀ k u, HasLaw (X k u) (ν k) P) :
    P.map (fun ω k u ↦ X k u ω) =
      Measure.infinitePi fun a : α ↦ Measure.infinitePi fun _ : ℕ ↦ ν a := by
  have h_eq : (fun ω k u ↦ X k u ω) =
      MeasurableEquiv.curry α ℕ ℝ ∘ fun ω (p : α × ℕ) ↦ X p.1 p.2 ω := rfl
  have hX : Measurable fun ω (p : α × ℕ) ↦ X p.1 p.2 ω :=
    measurable_pi_iff.mpr fun p ↦ hXm p.1 p.2
  have h1 : P.map (fun ω (p : α × ℕ) ↦ X p.1 p.2 ω) =
      Measure.infinitePi fun p : α × ℕ ↦ ν p.1 := by
    refine (hind.map_fun_eq_infinitePi_map fun (p : α × ℕ) ↦ hXm p.1 p.2).trans ?_
    congr 1
    funext p
    exact (hlaw p.1 p.2).map_eq
  rw [h_eq, ← Measure.map_map (MeasurableEquiv.measurable _) hX, h1]
  exact Measure.infinitePi_map_curry (fun (a : α) (_ : ℕ) ↦ ν a)

end Steps

/-- [INC-P010, Lemma `lem:stack`] Let `σ` be a deterministic bandit algorithm and `ν ∈ 𝒫^K`. In the
stack model (the rewards of the arm `k` are the successive values of an i.i.d. sequence of law
`ν_k`, the sequences being independent across arms), the history of the first `T` rounds has the
law `Q^T_{σ,ν}`.

The proof transports the stacks to the product space (`map_stacks_eq_infinitePi`), where the
stack model is a run of the deterministic algorithm (`onlineKernel_apply_eq_map_stackHist`, from
[INC-P000, Lemma `lem:stacks`(i)]). The hypothesis `_hK` (at least two arms), the support of `ν`
in `[0, 1]` (`ν` need only be a Markov kernel) and the instance `IsProbabilityMeasure P` (it follows
from the laws of the `X k u`) are not used (`nolint unusedArguments`: the signature is fixed by the
frozen statement). -/
@[nolint unusedArguments]
theorem stack_model {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) (π : TransferAlgorithm α)
    (s : Source α) (f : (n : ℕ) → (Fin n → α × ℝ) → α)
    (hπ : ∀ n h, π.policy n (s, h) = Measure.dirac (f n h)) (ν : Kernel α ℝ)
    (hν : ν ∈ unitBandits α)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : α → ℕ → Ω → ℝ) (hXm : ∀ k u, Measurable (X k u))
    (hind : iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P) (hlaw : ∀ k u, HasLaw (X k u) (ν k) P)
    (T : ℕ) :
    P.map (fun ω ↦ stackHist f (fun k u ↦ X k u ω) T) = onlineKernel π ν T s := by
  have := hν.1
  have hfm := measurable_of_policy_eq_dirac hπ
  have hXm' : Measurable fun ω k u ↦ X k u ω :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun u ↦ hXm k u
  have h_eq : (fun ω ↦ stackHist f (fun k u ↦ X k u ω) T) =
      (fun x ↦ stackHist f x T) ∘ fun ω k u ↦ X k u ω := rfl
  rw [h_eq, ← Measure.map_map (measurable_stackHist hfm T) hXm',
    map_stacks_eq_infinitePi hXm hind hlaw, onlineKernel_apply_eq_map_stackHist hfm hπ ν T]

end Incognita.P010
