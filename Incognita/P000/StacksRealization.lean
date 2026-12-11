/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Consistency
public import Incognita.BatchedBandits.Instances
public import Incognita.BatchedBandits.MaskedHistory
public import Incognita.P000.StackRun
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-! # P000, `lem:stacks`(i), (iii): every batched learner runs on the reward stacks

Proof of the frozen statement `Incognita.Statements.P000.stacks_realization`
([INC-P000, Lemma `lem:stacks`(i), (iii)]), with exactly the frozen type.

The realization follows the paper's proof of (iii). The space is LML's array space
`(ℕ → [0, 1]) × (ℕ → Fin K → ℝ)` (`Fin K`, `K` the number of arms, keeps it in `Type`) under
`arrayMeasure`. The stack of the arm `c` is the column `e c` of the array, clamped to `[0, 1]`.
At round `n` of batch `ℓ + 1` the learner draws its action from `U n` with LML's
`algFunction alg n`, read on the history whose rewards of the rounds `≥ t_ℓ` are masked. As the
learner is batched, this has the law of the policy (`hg`). The run is then a run of the learner
(`isAlgEnvSeq_stackRun`), and its actions read the stack of `a` only up to its count
(`act_eq_of_agree_batched`).

## Main statements

* `act_eq_of_agree_batched`: a batched strategy gives the same actions up to `t_(ℓ+1)` on two
  source points whose stacks agree except for the values of index `≥ N_a(t_ℓ)` of one arm `a`.
* `stacks_realization`: the frozen statement.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning

open scoped unitInterval

namespace Incognita.P000

open Incognita.TransferBandits Incognita.BatchedBandits

section Helpers

variable {α : Type*} [DecidableEq α] [MeasurableSpace α]

/-- The `i`-th pair of the history after `n` rounds of a prior game is the last pair of the
history after `i + 1` rounds. -/
lemma state_snd_eq_last (g : PriorStrategy α) (ω : SourceSpace α) {n : ℕ} (i : Fin n) :
    (g.state ω n).2 i = (g.state ω (i + 1)).2 (Fin.last i) := by
  rw [state_snd_apply, state_snd_apply]
  rfl

/-- [INC-P000, Lemma `lem:stacks`(iii), the actions] Let `g` be a strategy whose action at round
`r` reads the actions of its history and its rewards of the rounds `< t_(b - 1)` only, `b` the
batch of `r` (a batched strategy). On two source points with the same randomization, whose
stacks agree except for the values of index `≥ N_a(t_ℓ)` of the arm `a` (the count on the first
point), `g` takes the same actions at every round `n < t_(ℓ+1)`. -/
lemma act_eq_of_agree_batched {K : ℕ} (gr : Grid K) (g : PriorStrategy α)
    (hgb : ∀ r u (h h' : Fin r → α × ℝ), (∀ i, (h i).1 = (h' i).1) →
      (∀ i : Fin r, (i : ℕ) < gr.t (gr.batchOf r - 1) → (h i).2 = (h' i).2) →
        g.act r (u, h) = g.act r (u, h'))
    {ω ω' : SourceSpace α} (a : α) (ℓ : ℕ) (h1 : ω.1 = ω'.1)
    (h2 : ∀ c j, (c ≠ a ∨ j < (g.state ω (gr.t ℓ)).1 a) → ω.2 c j = ω'.2 c j) :
    ∀ n < gr.t (ℓ + 1), g.act n (ω.1, (g.state ω n).2) = g.act n (ω'.1, (g.state ω' n).2) := by
  have hst : ∀ r ≤ gr.t ℓ, g.state ω r = g.state ω' r := fun r hr ↦
    state_eq_of_agree g a h1 h2 (g.state_fst_mono ω hr a)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hlt : n < gr.t ℓ
    · rw [hst n hlt.le, h1]
    have hb : gr.batchOf n = ℓ + 1 := gr.batchOf_eq_iff.2 ⟨by omega, hn⟩
    rw [h1]
    refine hgb n ω'.1 _ _ (fun i ↦ ?_) fun i hi ↦ ?_
    · rw [state_snd_apply, state_snd_apply, h1]
      exact h1 ▸ ih i i.isLt (by omega)
    · rw [hb, Nat.add_sub_cancel] at hi
      rw [state_snd_eq_last g ω i, state_snd_eq_last g ω' i, hst (i + 1) (by omega)]

omit [DecidableEq α] in
/-- [INC-P000, proof of Lemma `lem:stacks`(iii)] **A batched learner is realized by a batched
strategy.** At round `r` of batch `b`, the strategy draws its action from `U r` with LML's
`algFunction alg r`, read on the history whose rewards of the rounds `≥ t_(b-1)` are replaced by
`0`. It sends the uniform law to the policy (`alg` is batched), and it reads the actions of its
history and its rewards of the rounds `< t_(b-1)` only. -/
lemma exists_batched_priorStrategy [Nonempty α] [StandardBorelSpace α] {K : ℕ} (gr : Grid K)
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg gr) :
    ∃ g : PriorStrategy α,
      (∀ (r : ℕ) (h : Fin r → α × ℝ), ∃ f : I → α, (∀ u : ℕ → I, g.act r (u, h) = f (u r)) ∧
        (volume : Measure I).map f = alg.policy r (pairsHist h, ())) ∧
      ∀ r u (h h' : Fin r → α × ℝ), (∀ i, (h i).1 = (h' i).1) →
        (∀ i : Fin r, (i : ℕ) < gr.t (gr.batchOf r - 1) → (h i).2 = (h' i).2) →
          g.act r (u, h) = g.act r (u, h') := by
  let mask : (r : ℕ) → Hist Unit α ℝ r → Hist Unit α ℝ r := fun r h i ↦
    if (i : ℕ) < gr.t (gr.batchOf r - 1) then h i else ((), (h i).action, 0)
  have hmask : ∀ r (h h' : Fin r → α × ℝ), (∀ i, (h i).1 = (h' i).1) →
      (∀ i : Fin r, (i : ℕ) < gr.t (gr.batchOf r - 1) → (h i).2 = (h' i).2) →
        mask r (pairsHist h) = mask r (pairsHist h') := by
    intro r h h' ha hy
    funext i
    by_cases hi : (i : ℕ) < gr.t (gr.batchOf r - 1)
    · simp [mask, hi, pairsHist, ha i, hy i hi]
    · simp [mask, hi, pairsHist, Round.action, ha i]
  let g : PriorStrategy α :=
    ⟨fun r p ↦ Bandits.ArrayModel.algFunction alg r (mask r (pairsHist p.2)) (p.1 r), fun r ↦
      (Bandits.ArrayModel.measurable_algFunction alg r).comp
        (((measurable_hist_ite_lt _ r 0).comp ((measurable_pairsHist r).comp measurable_snd)).prodMk
          ((measurable_pi_apply r).comp measurable_fst))⟩
  refine ⟨g, fun r h ↦ ⟨Bandits.ArrayModel.algFunction alg r (mask r (pairsHist h)),
    fun _ ↦ rfl, ?_⟩, fun r u h h' ha hy ↦ ?_⟩
  · rw [Bandits.ArrayModel.algFunction_map]
    exact hb r _ _ (fun i ↦ by by_cases hi : (i : ℕ) < gr.t (gr.batchOf r - 1) <;>
      simp [mask, hi, Round.action]) fun i hi ↦ by simp [mask, hi]
  · change Bandits.ArrayModel.algFunction alg r (mask r (pairsHist h)) (u r) =
      Bandits.ArrayModel.algFunction alg r (mask r (pairsHist h')) (u r)
    rw [hmask r h h' ha hy]

/-- [INC-P000, Lemma `lem:stacks`(iii)] For a batched strategy `g` and every source point `x`,
the actions up to `t_(ℓ+1)` are a measurable function `F` of the randomization and of the stacks
in which the values of `a` of index `≥ N_a(t_ℓ)` are replaced by `0`, and the event
`{N_a(t_ℓ) = n}` is the preimage of a measurable set by the randomization and the stacks masked
from the index `n` on. -/
lemma stacks_masked [Finite α] [MeasurableSingletonClass α] {K : ℕ} (gr : Grid K)
    (g : PriorStrategy α)
    (hgb : ∀ r u (h h' : Fin r → α × ℝ), (∀ i, (h i).1 = (h' i).1) →
      (∀ i : Fin r, (i : ℕ) < gr.t (gr.batchOf r - 1) → (h i).2 = (h' i).2) →
        g.act r (u, h) = g.act r (u, h'))
    (a : α) (ℓ : ℕ) :
    (∃ F : SourceSpace α → ℕ → α, Measurable F ∧ ∀ x : SourceSpace α, ∀ n < gr.t (ℓ + 1),
      g.act n (x.1, (g.state x n).2) = F ((fun m ↦ x.1 m),
        fun c k ↦ if c = a ∧ (g.state x (gr.t ℓ)).1 a ≤ k then 0 else x.2 c k) n) ∧
    ∀ n : ℕ, ∃ S : Set (SourceSpace α), MeasurableSet S ∧ ∀ x : SourceSpace α,
      (g.state x (gr.t ℓ)).1 a = n ↔
        ((fun m ↦ x.1 m), fun c k ↦ if c = a ∧ n ≤ k then 0 else x.2 c k) ∈ S := by
  -- the masked point agrees with `x` off the values of `a` of index `≥ n`
  have hag : ∀ (x : SourceSpace α) (n : ℕ) c j, (c ≠ a ∨ j < n) →
      x.2 c j = (if c = a ∧ n ≤ j then 0 else x.2 c j) := by
    intro x n c j h
    by_cases h' : c = a ∧ n ≤ j
    · rcases h with h | h
      · exact absurd h'.1 h
      · omega
    · simp [h']
  refine ⟨⟨fun p n ↦ g.act n (p.1, (g.state p n).2),
    measurable_pi_iff.mpr fun n ↦ (g.measurable_act n).comp
      (measurable_fst.prodMk (g.measurable_state n).snd), fun x n hn ↦ ?_⟩,
    fun n ↦ ⟨{p | (g.state p (gr.t ℓ)).1 a = n},
      ((measurable_pi_apply a).comp (g.measurable_state (gr.t ℓ)).fst) (measurableSet_singleton n),
      fun x ↦ ?_⟩⟩
  · exact act_eq_of_agree_batched gr g hgb a ℓ (ω := x) (ω' := ((fun m ↦ x.1 m),
      fun c k ↦ if c = a ∧ (g.state x (gr.t ℓ)).1 a ≤ k then 0 else x.2 c k)) rfl (hag x _) n hn
  · constructor
    · intro h
      have hst := state_eq_of_agree g a (ω := x) (ω' := ((fun m ↦ x.1 m),
        fun c k ↦ if c = a ∧ n ≤ k then 0 else x.2 c k)) (n := gr.t ℓ) rfl (hag x n) h.le
      simp only [Set.mem_ofPred_eq]
      rw [← hst, h]
    · intro h
      simp only [Set.mem_ofPred_eq] at h
      have hst := state_eq_of_agree g a (ω' := x) (ω := ((fun m ↦ x.1 m),
        fun c k ↦ if c = a ∧ n ≤ k then 0 else x.2 c k)) (n := gr.t ℓ) rfl
        (fun c j hcj ↦ (hag x n c j hcj).symm) h.le
      rw [← hst, h]

end Helpers

/-- [INC-P000, Lemma `lem:stacks`(i), (iii)] For every grid, every batched learner and every
`ν ∈ 𝒫`, the run of the learner on `ν` is realized on independent reward stacks `X_(c,k) ∼ ν_c`
with values in `[0, 1]` and an independent uniform randomization `U`. The pulls read the stacks,
the run has the law of the run of the learner, the actions up to `t_(ℓ+1)` are a measurable
function of `U` and of the stacks masked after `N_a(t_ℓ)` values of `a`, and `{N_a(t_ℓ) = n}`
is read on `U` and the stacks masked after `n` values of `a`.

The space is LML's array space over `Fin K` under `arrayMeasure`, with the stacks clamped to
`[0, 1]` (which changes them on a null set only); the learner is the batched strategy of
`exists_batched_priorStrategy`, whose run is a run of `alg` (`isAlgEnvSeq_stackRun`). -/
theorem stacks_realization {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Incognita.BatchedBandits.Grid (Fintype.card α))
    (alg : Learning.Algorithm Unit α ℝ) (hb : Incognita.BatchedBandits.IsBatched alg g)
    (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν] (hν : ν ∈ Incognita.BatchedBandits.unitBandits α) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure P) (U : ℕ → Ω → unitInterval)
      (X : α → ℕ → Ω → ℝ) (A : ℕ → Ω → α),
      -- (i) the stacks: independent, `X_(c,k) ∼ ν_c`, values in `[0, 1]`
      ProbabilityTheory.iIndepFun (fun p : α × ℕ ↦ X p.1 p.2) P ∧
      (∀ c k, ProbabilityTheory.HasLaw (X c k) (ν c) P) ∧
      (∀ c k ω, X c k ω ∈ Set.Icc (0 : ℝ) 1) ∧
      -- (iii) the internal randomization: independent, uniform, independent of the stacks
      ProbabilityTheory.iIndepFun U P ∧
      (∀ n, ProbabilityTheory.HasLaw (U n) MeasureTheory.volume P) ∧
      ProbabilityTheory.IndepFun (fun ω n ↦ U n ω) (fun ω c k ↦ X c k ω) P ∧
      -- (i) the pulls read the stacks, and the run has the law of the run of `alg` on `ν`
      P.map (fun ω n ↦ (A n ω, X (A n ω) (Learning.pullCount A (A n ω) n ω) ω)) =
        (Learning.trajMeasure alg (Learning.Environment.bandit ν)).map
          (fun ω n ↦ (Learning.IT.action n ω, Learning.IT.feedback n ω)) ∧
      -- (iii) what the actions up to `t_(ℓ+1)` and the event `{N_a(t_ℓ) = n}` depend on
      ∀ (a : α) (ℓ : ℕ),
        (∃ F : (ℕ → unitInterval) × (α → ℕ → ℝ) → ℕ → α, Measurable F ∧
          ∀ ω, ∀ n < g.t (ℓ + 1), A n ω = F ((fun m ↦ U m ω),
            fun c k ↦ if c = a ∧ Learning.pullCount A a (g.t ℓ) ω ≤ k then 0 else X c k ω) n) ∧
        ∀ n : ℕ, ∃ S : Set ((ℕ → unitInterval) × (α → ℕ → ℝ)), MeasurableSet S ∧
          ∀ ω, Learning.pullCount A a (g.t ℓ) ω = n ↔
            ((fun m ↦ U m ω), fun c k ↦ if c = a ∧ n ≤ k then 0 else X c k ω) ∈ S := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨st, hg, hgb⟩ := exists_batched_priorStrategy g alg hb
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let ν' : Kernel (Fin (Fintype.card α)) ℝ := ν.comap e.symm (measurable_of_countable _)
  have hνν' : ∀ a, ν' (e a) = ν a := fun a ↦ by simp [ν']
  let P := Bandits.ArrayModel.arrayMeasure ν'
  -- the clamp to `[0, 1]`, the identity on the support of the laws
  let cl : ℝ → ℝ := fun y ↦ max 0 (min 1 y)
  have hcl : Measurable cl := measurable_const.max (measurable_const.min measurable_id)
  have hcl_mem : ∀ y, cl y ∈ Set.Icc (0 : ℝ) 1 :=
    fun y ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl_eq : ∀ y ∈ Set.Icc (0 : ℝ) 1, cl y = y := fun y hy ↦ by
    simp only [cl, min_eq_right hy.2, max_eq_right hy.1]
  let κ : Bandits.ArrayModel.ProbSpace (Fin (Fintype.card α)) ℝ →
      Bandits.ArrayModel.ProbSpace (Fin (Fintype.card α)) ℝ := fun ω ↦ (ω.1, fun k b ↦ cl (ω.2 k b))
  have hκ : κ =ᵐ[P] id := by
    have hall : ∀ᵐ ω ∂P, ∀ k b, ω.2 k b ∈ Set.Icc (0 : ℝ) 1 := by
      refine ae_all_iff.2 fun k ↦ ae_all_iff.2 fun b ↦ ?_
      refine ae_of_ae_map (f := fun ω : Bandits.ArrayModel.ProbSpace _ ℝ ↦ ω.2 k b)
        (by fun_prop) ?_
      rw [Bandits.ArrayModel.map_snd_apply_arrayMeasure k b]
      exact (hν.1 (e.symm b)).2
    filter_upwards [hall] with ω hω
    exact Prod.ext rfl (funext fun k ↦ funext fun b ↦ hcl_eq _ (hω k b))
  -- the run of the strategy on the array, and its realization on the clamped array
  let A₀ : ℕ → Bandits.ArrayModel.ProbSpace (Fin (Fintype.card α)) ℝ → α := fun n ω ↦
    st.act n (ω.1, (st.state (ω.1, fun a j ↦ ω.2 j (e a)) n).2)
  let R₀ : ℕ → Bandits.ArrayModel.ProbSpace (Fin (Fintype.card α)) ℝ → ℝ := fun n ω ↦
    ω.2 ((st.state (ω.1, fun a j ↦ ω.2 j (e a)) n).1 (A₀ n ω)) (e (A₀ n ω))
  have hseq : IsAlgEnvSeq (noObs _) A₀ R₀ alg (Environment.bandit ν) P :=
    isAlgEnvSeq_stackRun alg ν ν' hνν' hg (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hpc : ∀ a n ω, pullCount (fun n ω ↦ A₀ n (κ ω)) a n ω =
      (st.state (ω.1, fun c k ↦ cl (ω.2 k (e c))) n).1 a := fun a n ω ↦
    pullCount_stackRun (A := A₀) (R := R₀) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) a n (κ ω)
  refine ⟨_, inferInstance, P, inferInstance, fun n ω ↦ ω.1 n, fun c k ω ↦ cl (ω.2 k (e c)),
    fun n ω ↦ A₀ n (κ ω), ?_, fun c k ↦ ⟨by fun_prop, ?_⟩, fun c k ω ↦ hcl_mem _, ?_,
    fun n ↦ Bandits.ArrayModel.hasLaw_fst_apply_arrayMeasure ν' n,
    ?_, ?_, fun a ℓ ↦ ?_⟩
  · -- the stacks are independent
    refine ((Bandits.iIndepFun_snd_apply_prod_streamMeasure _ ν').precomp
      (g := fun p : α × ℕ ↦ (p.2, e p.1)) fun p q h ↦ ?_).comp (fun _ ↦ cl) fun _ ↦ hcl
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.2 h.1
  · -- `X c k ∼ ν c`
    have hc : cl =ᵐ[ν c] id := by
      filter_upwards [(hν.1 c).2] with y hy using hcl_eq y hy
    change P.map (cl ∘ fun ω ↦ ω.2 k (e c)) = ν c
    rw [← Measure.map_map hcl (by fun_prop), Bandits.ArrayModel.map_snd_apply_arrayMeasure,
      hνν', Measure.map_congr hc, Measure.map_id]
  · -- the randomization is i.i.d. uniform
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n ↦ by fun_prop)]
    have h1 : (fun n ↦ P.map fun ω ↦ ω.1 n) = fun _ ↦ (volume : Measure I) :=
      funext fun n ↦ (Bandits.ArrayModel.hasLaw_fst_apply_arrayMeasure ν' n).map_eq
    rw [h1]
    change ((Measure.infinitePi fun _ ↦ (volume : Measure I)).prod
      (Bandits.streamMeasure ν')).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  · -- the randomization is independent of the stacks
    exact (Bandits.ArrayModel.indepFun_fst_snd ν').comp (φ := id)
      (ψ := fun z c k ↦ cl (z k (e c))) measurable_id
      (measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun k ↦ hcl.comp (by fun_prop))
  · -- the law of the run
    have h1 : (fun ω n ↦ (A₀ n (κ ω), cl (ω.2 (pullCount (fun n ω ↦ A₀ n (κ ω)) (A₀ n (κ ω)) n ω)
        (e (A₀ n (κ ω)))))) = ((fun h n ↦ ((h n).2.1, (h n).2.2)) ∘
          trajectory (noObs _) A₀ R₀) ∘ κ := by
      funext ω n
      simp only [Function.comp_apply, trajectory, hpc]
      rfl
    have hψ : Measurable fun (h : ℕ → Round Unit α ℝ) n ↦ ((h n).2.1, (h n).2.2) :=
      measurable_pi_iff.mpr fun n ↦ by fun_prop
    rw [h1, Measure.map_congr (hκ.fun_comp _), Function.comp_id,
      ← Measure.map_map hψ (measurable_trajectory (by fun_prop) hseq.measurable_action
        hseq.measurable_feedback), hseq.map_trajectory]
    rfl
  · -- what the actions and the counts depend on
    obtain ⟨⟨F, hF, hFeq⟩, hS⟩ := stacks_masked g st hgb a ℓ
    refine ⟨⟨F, hF, fun ω n hn ↦ ?_⟩, fun n ↦ ?_⟩
    · rw [hpc]
      exact hFeq (ω.1, fun c k ↦ cl (ω.2 k (e c))) n hn
    · obtain ⟨S, hSm, hSeq⟩ := hS n
      exact ⟨S, hSm, fun ω ↦ by rw [hpc]; exact hSeq (ω.1, fun c k ↦ cl (ω.2 k (e c)))⟩

end Incognita.P000
