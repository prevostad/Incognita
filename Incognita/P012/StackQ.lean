/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.TiltedMeasure
public import Incognita.P000.StackRun
public import Incognita.P000.Stacks

/-! # P012, Lemma `lem:stackQ`: reward stacks under the tilted measure

Proof of the frozen statement `Incognita.Statements.P012.exists_stacks_tiltedMeasure`
[INC-P012, Lemma `lem:stackQ`], with exactly its type.

The two families of stacks are the stacks of one bandit with the arms `α × Bool`: `(c, false)` has
the law `θ_c` and `(c, true)` the law `λ⁰_c`. The learner is played on this bandit with its actions
marked by `false` before the round `r₀ = t_{ℓ-1}` and by `true` from `r₀` on, so that P000's
realization on one family of stacks (`Incognita.P000.isAlgEnvSeq_stackRun`) applies. Forgetting the
marks gives a run of the learner against the rewards of the tilted measure
(`exists_isAlgEnvSeq_markedStacks`), and the counts of the marked arms are the counts of the pulls
before and after `r₀` (`pullCount_marked_false`, `pullCount_marked_true`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning
open Incognita.BatchedBandits Incognita.TransferBandits

open scoped ENNReal NNReal unitInterval

namespace Incognita.P012

section Counts

variable {α Ω : Type*} [DecidableEq α] {A : ℕ → Ω → α} {r₀ : ℕ}

/-- Up to `r₀`, the pulls of the marked arm `(c, false)` are the pulls of `c`. -/
lemma pullCount_marked_false (c : α) {n : ℕ} (hn : n ≤ r₀) (ω : Ω) :
    pullCount (fun n ω ↦ (A n ω, decide (r₀ ≤ n))) (c, false) n ω = pullCount A c n ω := by
  unfold pullCount
  congr 1
  refine Finset.filter_congr fun s hs ↦ ?_
  have : ¬ r₀ ≤ s := by have := Finset.mem_range.1 hs; omega
  simp [this]

/-- From `r₀` on, the pulls of the marked arm `(c, true)` are the pulls of `c` at the rounds
`≥ r₀`. -/
lemma pullCount_marked_true (c : α) {n : ℕ} (hn : r₀ ≤ n) (ω : Ω) :
    pullCount (fun n ω ↦ (A n ω, decide (r₀ ≤ n))) (c, true) n ω =
      pullCount A c n ω - pullCount A c r₀ ω := by
  refine Nat.eq_sub_of_add_eq ?_
  unfold pullCount
  simp only [Finset.card_filter]
  rw [← Finset.sum_range_add_sum_Ico _ hn, ← Finset.sum_range_add_sum_Ico _ hn,
    Finset.sum_eq_zero (s := Finset.range r₀), zero_add, add_comm]
  · congr 1
    exact Finset.sum_congr rfl fun s hs ↦ by simp [(Finset.mem_Ico.1 hs).1]
  · intro s hs
    have : ¬ r₀ ≤ s := by have := Finset.mem_range.1 hs; omega
    simp [this]

end Counts

/-- **The learner on two families of stacks.** For every learner `alg`, every `θ`, `l0` and every
round `r₀`, there are independent stacks `Z (c, false) k ∼ θ_c`, `Z (c, true) k ∼ λ⁰_c` and a run of
`alg` against the rewards of law `θ` at the rounds `< r₀` and `λ⁰` from `r₀` on, whose rewards are
read on the stack `(c, false)` before `r₀` and `(c, true)` from `r₀` on, each in its order. -/
lemma exists_isAlgEnvSeq_markedStacks {α : Type*} [Finite α] [Nonempty α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (alg : Algorithm Unit α ℝ)
    (θ l0 : Kernel α ℝ) [IsMarkovKernel θ] [IsMarkovKernel l0] (r₀ : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : α × Bool → ℕ → Ω → ℝ) (A : ℕ → Ω → α) (Y : ℕ → Ω → ℝ),
      iIndepFun (fun p : (α × Bool) × ℕ ↦ Z p.1 p.2) P ∧
      (∀ c k, HasLaw (Z (c, false) k) (θ c) P) ∧ (∀ c k, HasLaw (Z (c, true) k) (l0 c) P) ∧
      IsAlgEnvSeq (noObs Ω) A Y alg
        (Environment.banditSeq fun n ↦ if n < r₀ then θ else l0) P ∧
      ∀ ω n, Y n ω = Z (A n ω, decide (r₀ ≤ n))
        (pullCount (fun n ω ↦ (A n ω, decide (r₀ ≤ n))) (A n ω, decide (r₀ ≤ n)) n ω) ω := by
  have := Fintype.ofFinite α
  -- the bandit with the marked arms
  let ν : Kernel (α × Bool) ℝ := ⟨fun p ↦ if p.2 then l0 p.1 else θ p.1, measurable_of_countable _⟩
  have hν (p : α × Bool) : ν p = if p.2 then l0 p.1 else θ p.1 := rfl
  have : IsMarkovKernel ν := ⟨fun p ↦ by rw [hν]; split_ifs <;> infer_instance⟩
  let e : α × Bool ≃ Fin (Fintype.card α) × Bool :=
    (Fintype.equivFin α).prodCongr (Equiv.refl Bool)
  let ν' : Kernel (Fin (Fintype.card α) × Bool) ℝ := ν.comap e.symm (measurable_of_countable _)
  have hνν' : ∀ a, ν' (e a) = ν a := fun a ↦ by simp [ν']
  -- the learner with marked actions
  let pr : (n : ℕ) → Hist Unit (α × Bool) ℝ n → Hist Unit α ℝ n :=
    fun n h i ↦ ((), (h i).action.1, (h i).feedback)
  have hpr : ∀ n, Measurable (pr n) := fun n ↦ by fun_prop
  have hmark : ∀ n, Measurable fun c : α ↦ (c, decide (r₀ ≤ n)) := fun n ↦ by fun_prop
  let alg' : Algorithm Unit (α × Bool) ℝ :=
    { policy := fun n ↦ ((alg.policy n).comap
          (fun p : Hist Unit (α × Bool) ℝ n × Unit ↦ (pr n p.1, ())) (by fun_prop)).map
        fun c ↦ (c, decide (r₀ ≤ n))
      isMarkovKernel_policy := fun n ↦ Kernel.IsMarkovKernel.map _ (hmark n) }
  let st : PriorStrategy (α × Bool) :=
    ⟨fun n p ↦ (Bandits.ArrayModel.algFunction alg n (pr n (pairsHist p.2)) (p.1 n),
      decide (r₀ ≤ n)), fun n ↦ (hmark n).comp
        ((Bandits.ArrayModel.measurable_algFunction alg n).comp
          (((hpr n).comp ((measurable_pairsHist n).comp measurable_snd)).prodMk
            ((measurable_pi_apply n).comp measurable_fst)))⟩
  have hst : ∀ (n : ℕ) (h : Fin n → (α × Bool) × ℝ), ∃ f : I → α × Bool,
      (∀ u : ℕ → I, st.act n (u, h) = f (u n)) ∧
        (volume : Measure I).map f = alg'.policy n (pairsHist h, ()) := fun n h ↦ by
    have hm : Measurable (Bandits.ArrayModel.algFunction alg n (pr n (pairsHist h))) :=
      (Bandits.ArrayModel.measurable_algFunction alg n).comp measurable_prodMk_left
    refine ⟨fun x ↦ (Bandits.ArrayModel.algFunction alg n (pr n (pairsHist h)) x,
      decide (r₀ ≤ n)), fun _ ↦ rfl, ?_⟩
    change _ = (((alg.policy n).comap
      (fun p : Hist Unit (α × Bool) ℝ n × Unit ↦ (pr n p.1, ())) _).map _) _
    rw [Kernel.map_apply _ (hmark n), Kernel.comap_apply, ← Bandits.ArrayModel.algFunction_map,
      Measure.map_map (hmark n) hm]
    rfl
  -- its run on the stacks
  let P := Bandits.ArrayModel.arrayMeasure ν'
  let A' : ℕ → Bandits.ArrayModel.ProbSpace (Fin (Fintype.card α) × Bool) ℝ → α × Bool :=
    fun n ω ↦ st.act n (ω.1, (st.state (ω.1, fun a j ↦ ω.2 j (e a)) n).2)
  let Y : ℕ → Bandits.ArrayModel.ProbSpace (Fin (Fintype.card α) × Bool) ℝ → ℝ := fun n ω ↦
    ω.2 ((st.state (ω.1, fun a j ↦ ω.2 j (e a)) n).1 (A' n ω)) (e (A' n ω))
  have hseq : IsAlgEnvSeq (noObs _) A' Y alg' (Environment.bandit ν) P :=
    P000.isAlgEnvSeq_stackRun alg' ν ν' hνν' hst (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hA'm := hseq.measurable_action
  have hYm := hseq.measurable_feedback
  have hA' : ∀ n ω, A' n ω = ((A' n ω).1, decide (r₀ ≤ n)) := fun _ _ ↦ rfl
  have hH' : ∀ n, Measurable (history (noObs _) A' Y n) :=
    measurable_history (fun _ ↦ measurable_const) hA'm hYm
  refine ⟨_, inferInstance, P, inferInstance, fun p k ω ↦ ω.2 k (e p), fun n ω ↦ (A' n ω).1, Y,
    ?_, fun c k ↦ ?_, fun c k ↦ ?_, ?_, fun ω n ↦ ?_⟩
  · refine (Bandits.iIndepFun_snd_apply_prod_streamMeasure _ ν').precomp
      (g := fun p : (α × Bool) × ℕ ↦ (p.2, e p.1)) fun p q h ↦ ?_
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.2 h.1
  · have h := Bandits.ArrayModel.hasLaw_snd_apply_arrayMeasure ν' k (e (c, false))
    rwa [hνν', hν] at h
  · have h := Bandits.ArrayModel.hasLaw_snd_apply_arrayMeasure ν' k (e (c, true))
    rwa [hνν', hν] at h
  · -- forgetting the marks gives a run of `alg`
    refine
      { measurable_action := fun n ↦ (hA'm n).fst
        measurable_feedback := hYm
        hasCondDistrib_obs := fun n ↦ hasCondDistrib_unit (measurable_history
          (fun _ ↦ measurable_const) (fun n ↦ (hA'm n).fst) hYm n).aemeasurable _ _
        hasCondDistrib_action := fun n ↦ ?_
        hasCondDistrib_feedback := fun n ↦ ?_ }
    · have h := (hseq.hasCondDistrib_action n).comp_left measurable_fst
      have hk : (alg'.policy n).map Prod.fst =
          (alg.policy n).comap (fun p : Hist Unit (α × Bool) ℝ n × Unit ↦ (pr n p.1, p.2))
            (by fun_prop) := by
        change (((alg.policy n).comap
          (fun p : Hist Unit (α × Bool) ℝ n × Unit ↦ (pr n p.1, ())) _).map _).map _ = _
        rw [← Kernel.map_comp_right _ (hmark n) measurable_fst]
        exact Kernel.map_id _
      rw [hk] at h
      exact h.comp_right
    · -- the mark of the action at round `n` is `decide (r₀ ≤ n)`
      let φ : (Hist Unit (α × Bool) ℝ n × Unit) × (α × Bool) → (Hist Unit α ℝ n × Unit) × α :=
        fun p ↦ ((pr n p.1.1, p.1.2), p.2.1)
      have hφ : Measurable φ := by fun_prop
      have h := hseq.hasCondDistrib_feedback n
      have hk : HasCondDistrib (Y n) (fun ω ↦ ((history (noObs _) A' Y n ω, noObs _ n ω), A' n ω))
          (((Environment.banditSeq fun n ↦ if n < r₀ then θ else l0).feedback n).comap φ hφ) P := by
        refine ⟨h.aemeasurable, h.map_eq.trans (Measure.compProd_congr ?_)⟩
        have hs : MeasurableSet {p : (Hist Unit (α × Bool) ℝ n × Unit) × (α × Bool) |
            p.2.2 = decide (r₀ ≤ n)} :=
          (measurable_snd.comp measurable_snd) (measurableSet_singleton (decide (r₀ ≤ n)))
        filter_upwards [(ae_map_iff h.aemeasurable_fst hs).2 (ae_of_all _ fun ω ↦ rfl)] with p hp
        rw [Kernel.comap_apply, feedback_bandit, feedback_banditSeq, Kernel.prodMkLeft_apply,
          Kernel.prodMkLeft_apply, hν, show p.2.2 = decide (r₀ ≤ n) from hp]
        by_cases hn : r₀ ≤ n
        · simp [φ, hn, hn.not_gt]
        · simp [φ, hn, not_le.1 hn]
      exact hk.comp_right
  · change Y n ω = ω.2 (pullCount A' (A' n ω) n ω) (e (A' n ω))
    rw [P000.pullCount_stackRun (A := A') (R := Y) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]

/-- Along a run whose rewards are read on the stacks `Z (c, false)` before `r₀` and `Z (c, true)`
from `r₀` on, the log-likelihood ratio of the rounds `< t` of one of the two periods, for densities
equal to `1` at the arm `a`, is a sum over the other arms and over their stacks. These are both
formulas of [INC-P012, Lemma `lem:stackQ`], for `b = false` and `b = true`. -/
lemma logLikelihoodRatio_eq_sum_stack {α Ω : Type*} [Fintype α] [DecidableEq α] {A : ℕ → Ω → α}
    {Y : ℕ → Ω → ℝ} {r₀ : ℕ} {Z : α × Bool → ℕ → ℝ} {ω : Ω}
    (hY : ∀ n, Y n ω = Z (A n ω, decide (r₀ ≤ n))
      (pullCount (fun n ω ↦ (A n ω, decide (r₀ ≤ n))) (A n ω, decide (r₀ ≤ n)) n ω))
    {f : α → ℝ → ℝ≥0} {a : α} (hf : ∀ y, f a y = 1) (b : Bool) (t : ℕ) :
    logLikelihoodRatio A Y f ((Finset.range t).filter fun n ↦ decide (r₀ ≤ n) = b) ω =
      ∑ c ∈ Finset.univ.filter (· ≠ a), ∑ k ∈ Finset.range
        (pullCount (fun n ω ↦ (A n ω, decide (r₀ ≤ n))) (c, b) t ω),
          ENNReal.log (f c (Z (c, b) k)) := by
  rw [logLikelihoodRatio, ← Finset.sum_fiberwise _ fun u ↦ A u ω, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : c = a
  · subst hc
    rw [ite_eq_right (by simp)]
    exact Finset.sum_eq_zero fun u hu ↦ by simp [(Finset.mem_filter.1 hu).2, hf]
  · rw [ite_eq_left hc, ← P000.sum_filter_eq_sum_range_pullCount
      (A := fun n ω ↦ (A n ω, decide (r₀ ≤ n))) Z hY (fun y ↦ ENNReal.log (f c y)) (c, b) t,
      Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun u _ ↦ ?_) fun u hu ↦ ?_
    · rw [Prod.mk.injEq, and_comm]
    · rw [(Prod.mk.inj (Finset.mem_filter.1 hu).2).1]

/-- [INC-P012, Lemma `lem:stackQ`] For `ℓ ≥ 2`, the first `t_{ℓ+1}` rounds under `𝐐_ℓ` are realized
on independent stacks `X_{c,k} ∼ θ_c`, read at the rounds `< t_{ℓ-1}`, and `X'_{c,k} ∼ λ⁰_c`, read
at the rounds `≥ t_{ℓ-1}`; `S^ρ_1` and `S^ρ_2` are sums over these stacks. The hypotheses on the
class, on the batches, on the laws of the tilt, `λ⁰_a = θ_a` and `ℓ ≥ 2` are not used (frozen
type). -/
@[nolint unusedArguments]
theorem exists_stacks_tiltedMeasure {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (_hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (alg : Learning.Algorithm Unit α ℝ)
    (_hb : Incognita.BatchedBandits.IsBatched alg g)
    (θ l0 : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ]
    [ProbabilityTheory.IsMarkovKernel l0] (_hθ : θ ∈ Θ)
    (_hl0 : ∀ c, l0 c ∈ Incognita.BatchedBandits.unitLaws)
    (_hl0a : l0 (Bandits.bestArm θ) = θ (Bandits.bestArm θ))
    {ℓ : ℕ} (_hℓ : 2 ≤ ℓ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure P) (X X' : α → ℕ → Ω → ℝ) (A : ℕ → Ω → α)
      (Y : ℕ → Ω → ℝ),
      -- the two families of stacks
      ProbabilityTheory.iIndepFun
        (Sum.elim (fun p : α × ℕ ↦ X p.1 p.2) (fun p : α × ℕ ↦ X' p.1 p.2)) P ∧
      (∀ c k, ProbabilityTheory.HasLaw (X c k) (θ c) P) ∧
      (∀ c k, ProbabilityTheory.HasLaw (X' c k) (l0 c) P) ∧
      -- the law of the first `t_{ℓ+1}` rounds
      (∀ n, Measurable (A n)) ∧ (∀ n, Measurable (Y n)) ∧
      P.map (fun ω (i : Fin (g.t (ℓ + 1))) ↦ (A i ω, Y i ω)) =
        (Incognita.BatchedBandits.tiltedMeasure alg g ℓ θ l0).map
          (fun ω (i : Fin (g.t (ℓ + 1))) ↦ (Learning.IT.action i ω, Learning.IT.feedback i ω)) ∧
      -- the rewards are read on the stacks
      (∀ ω, ∀ n < g.t (ℓ - 1), Y n ω = X (A n ω) (Learning.pullCount A (A n ω) n ω) ω) ∧
      (∀ ω, ∀ n, g.t (ℓ - 1) ≤ n → n < g.t (ℓ + 1) →
        Y n ω = X' (A n ω) (Learning.pullCount A (A n ω) n ω -
          Learning.pullCount A (A n ω) (g.t (ℓ - 1)) ω) ω) ∧
      -- the log-likelihood ratios
      ∀ (ρ : ProbabilityTheory.Kernel α ℝ) (gd hd : α → ℝ → NNReal),
        Incognita.BatchedBandits.IsTiltComparable θ l0 ρ (Bandits.bestArm θ) gd hd → ∀ ω,
        Incognita.BatchedBandits.logLikelihoodRatio A Y gd (Finset.range (g.t (ℓ - 1))) ω =
          ∑ c ∈ Finset.univ.filter (· ≠ Bandits.bestArm θ),
            ∑ k ∈ Finset.range (Learning.pullCount A c (g.t (ℓ - 1)) ω),
              ENNReal.log (gd c (X c k ω)) ∧
        Incognita.BatchedBandits.logLikelihoodRatio A Y hd
            (Finset.Ico (g.t (ℓ - 1)) (g.t ℓ)) ω =
          ∑ c ∈ Finset.univ.filter (· ≠ Bandits.bestArm θ),
            ∑ k ∈ Finset.range (Learning.pullCount A c (g.t ℓ) ω -
                Learning.pullCount A c (g.t (ℓ - 1)) ω),
              ENNReal.log (hd c (X' c k ω)) := by
  obtain ⟨Ω, _, P, _, Z, A, Y, hind, hZ, hZ', hseq, hY⟩ :=
    exists_isAlgEnvSeq_markedStacks alg θ l0 (g.t (ℓ - 1))
  have hr₀r : g.t (ℓ - 1) ≤ g.t ℓ := g.strictMono.monotone (Nat.sub_le ℓ 1)
  refine ⟨Ω, inferInstance, P, inferInstance, fun c ↦ Z (c, false), fun c ↦ Z (c, true), A, Y,
    ?_, hZ, hZ', hseq.measurable_action, hseq.measurable_feedback, ?_, fun ω n hn ↦ ?_,
    fun ω n hn _ ↦ ?_, fun ρ gd hd hρ ω ↦ ⟨?_, ?_⟩⟩
  · have h := hind.precomp (g := Sum.elim (fun p : α × ℕ ↦ ((p.1, false), p.2))
      fun p : α × ℕ ↦ ((p.1, true), p.2)) (by rintro (p | p) (q | q) h <;> simp_all [Prod.ext_iff])
    convert h using 1
    funext i
    rcases i with p | p <;> rfl
  · have hφ : Measurable fun (h : Hist Unit α ℝ (g.t (ℓ + 1))) i ↦
      ((h i).action, (h i).feedback) := by fun_prop
    have h := congrArg (Measure.map fun h i ↦ ((h i).action, (h i).feedback))
      (hseq.map_history (g.t (ℓ + 1)))
    rwa [Measure.map_map hφ (measurable_history hseq.measurable_obs hseq.measurable_action
      hseq.measurable_feedback _), Measure.map_map hφ (IT.measurable_hist _)] at h
  · rw [hY ω n, decide_eq_false hn.not_ge, pullCount_marked_false _ hn.le]
  · rw [hY ω n, decide_eq_true hn, pullCount_marked_true _ hn]
  · have h := logLikelihoodRatio_eq_sum_stack (Z := fun p k ↦ Z p k ω) (hY ω)
      hρ.density_eq_one false (g.t (ℓ - 1))
    simp_rw [pullCount_marked_false _ le_rfl] at h
    rw [← h]
    congr 1
    refine (Finset.filter_true_of_mem fun n hn ↦ ?_).symm
    simpa using Finset.mem_range.1 hn
  · have h := logLikelihoodRatio_eq_sum_stack (Z := fun p k ↦ Z p k ω) (hY ω)
      hρ.tilt_density_eq_one true (g.t ℓ)
    simp_rw [pullCount_marked_true _ hr₀r] at h
    rw [← h]
    congr 1
    ext n
    simp [and_comm]

end Incognita.P012
