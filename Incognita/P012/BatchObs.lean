/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.TiltedMeasure
public import Incognita.P012.Lower

/-! # P012, Lemma `lem:censored`: the observations of the next decision

`O_ℓ` (`batchObs`) is made of the actions and rewards of the rounds `< t_ℓ` and of the actions of
batch `ℓ + 1`. It is a function of the history whose rewards from `t_ℓ` on are masked, so its law is
the same under two environments that agree before `t_ℓ` (`map_batchObs_eq`). The divergence of
[INC-P012, Lemma `lem:censored`] follows by data processing in both directions, between the history
of the first `t_ℓ` rounds, `O_ℓ`, and the history of the first `t_{ℓ+1}` rounds under the
environment that follows `λ` before `t_ℓ` and `θ` afterwards (`klDiv_batchObs`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning
open Incognita.BatchedBandits

open scoped ENNReal

namespace Incognita.P012

/-- `O_ℓ` as a function of the history of the first `M` rounds, for `r ≤ M`. -/
private lemma measurable_histObs {α : Type*} [MeasurableSpace α] {r M : ℕ} (hrM : r ≤ M) :
    Measurable fun h : Hist Unit α ℝ M ↦
      ((fun i : Fin r ↦ ((h (i.castLE hrM)).action, (h (i.castLE hrM)).feedback),
        fun j : Fin (M - r) ↦ (h ⟨r + j, by omega⟩).action) :
          (Fin r → α × ℝ) × (Fin (M - r) → α)) := by
  fun_prop

/-- The observations `O_ℓ` have the same law under two environments with the same feedback before
`r`, when the policies at the rounds `n < M` see the rewards of the rounds `< r` only. -/
lemma map_batchObs_eq {α : Type*} [MeasurableSpace α] (alg : Algorithm Unit α ℝ)
    {env env' : Environment Unit α ℝ} {r M : ℕ} (hrM : r ≤ M)
    (henv : ∀ n < r, env.feedback n = env'.feedback n) (halg : ∀ n < M, SeesRewardsUpTo alg n r) :
    (trajMeasure alg env).map (batchObs IT.action IT.feedback r M) =
      (trajMeasure alg env').map (batchObs IT.action IT.feedback r M) := by
  have hmeas : Measurable (history IT.obs IT.action
      (fun n ↦ if n < r then IT.feedback (𝓐 := α) (𝓨 := ℝ) (𝓞 := Unit) n else fun _ ↦ 0) M) :=
    measurable_history IT.measurable_obs IT.measurable_action (fun n ↦ by
      split_ifs
      exacts [IT.measurable_feedback n, measurable_const]) M
  have hcomp : batchObs IT.action IT.feedback r M =
      (fun h : Hist Unit α ℝ M ↦
        (fun i : Fin r ↦ ((h (i.castLE hrM)).action, (h (i.castLE hrM)).feedback),
          fun j : Fin (M - r) ↦ (h ⟨r + j, by omega⟩).action)) ∘
      history IT.obs IT.action
        (fun n ↦ if n < r then IT.feedback (𝓐 := α) (𝓨 := ℝ) (𝓞 := Unit) n else fun _ ↦ 0) M := by
    funext ω
    refine Prod.ext (funext fun i ↦ ?_) rfl
    simp [batchObs, history, Round.action, Round.feedback]
  rw [hcomp, ← Measure.map_map (measurable_histObs hrM) hmeas,
    ← Measure.map_map (measurable_histObs hrM) hmeas, map_history_ite_lt_eq alg henv halg 0]

/-- [INC-P012, Lemma `lem:censored`] Let a learner be batched on a grid, let `θ, λ` be instances and
`ℓ ≥ 1`. Then `KL(P_θ^{O_ℓ}, P_λ^{O_ℓ}) = ∑_b E_θ[N_b(t_ℓ)] KL(θ_b, λ_b)`. The hypotheses `ℓ ≥ 1`
and that the laws are on `[0, 1]` are not used (frozen type). -/
@[nolint unusedArguments]
theorem klDiv_batchObs {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (θ l : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ]
    [ProbabilityTheory.IsMarkovKernel l] (_hθ : ∀ b, θ b ∈ Incognita.BatchedBandits.unitLaws)
    (_hl : ∀ b, l b ∈ Incognita.BatchedBandits.unitLaws) {ℓ : ℕ} (_hℓ : 1 ≤ ℓ) :
    InformationTheory.klDiv
        ((Learning.trajMeasure alg (Learning.Environment.bandit θ)).map
          (Incognita.BatchedBandits.batchObs Learning.IT.action Learning.IT.feedback
            (g.t ℓ) (g.t (ℓ + 1))))
        ((Learning.trajMeasure alg (Learning.Environment.bandit l)).map
          (Incognita.BatchedBandits.batchObs Learning.IT.action Learning.IT.feedback
            (g.t ℓ) (g.t (ℓ + 1)))) =
      ∑ b, ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) *
        InformationTheory.klDiv (θ b) (l b) := by
  rw [← klDiv_map_hist_eq_sum]
  set r := g.t ℓ
  set M := g.t (ℓ + 1)
  have hrM : r ≤ M := g.strictMono.monotone (Nat.le_succ ℓ)
  have hO : Measurable (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback r M) := by
    unfold batchObs
    fun_prop
  refine le_antisymm ?_ ?_
  · -- `λ` before `t_ℓ`, `θ` afterwards: `O_ℓ` has the same law as under `λ`
    let e : Environment Unit α ℝ :=
      { obs := fun _ ↦ Kernel.const _ (Measure.dirac ())
        feedback := fun n ↦ if n < r then l.prodMkLeft _ else θ.prodMkLeft _
        isMarkovKernel_feedback := fun n ↦ by split_ifs <;> infer_instance }
    have hcomp : batchObs IT.action IT.feedback r M =
        (fun h : Hist Unit α ℝ M ↦
          (fun i : Fin r ↦ ((h (i.castLE hrM)).action, (h (i.castLE hrM)).feedback),
            fun j : Fin (M - r) ↦ (h ⟨r + j, by omega⟩).action)) ∘ IT.hist M := rfl
    rw [map_batchObs_eq alg (env := Environment.bandit l) (env' := e) hrM
      (fun n hn ↦ by simp [e, hn]) fun n hn ↦ hb.seesRewardsUpTo_of_lt hn,
      ← klDiv_map_hist_switch alg θ l (env := e) hrM (fun n hn ↦ by simp [e, hn])
        (fun n hn ↦ by simp [e, not_lt.mpr hn]), hcomp,
      ← Measure.map_map (measurable_histObs hrM) (IT.measurable_hist M),
      ← Measure.map_map (measurable_histObs hrM) (IT.measurable_hist M)]
    exact klDiv_map_le _ _ (measurable_histObs hrM)
  · -- the history of the first `t_ℓ` rounds is a function of `O_ℓ`
    have hΞ : Measurable fun (x : (Fin r → α × ℝ) × (Fin (M - r) → α)) (i : Fin r) ↦
        (((), x.1 i) : Round Unit α ℝ) := by
      fun_prop
    have hcomp : IT.hist (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ) r =
        (fun (x : (Fin r → α × ℝ) × (Fin (M - r) → α)) (i : Fin r) ↦
          (((), x.1 i) : Round Unit α ℝ)) ∘ batchObs IT.action IT.feedback r M := rfl
    rw [hcomp, ← Measure.map_map hΞ hO, ← Measure.map_map hΞ hO]
    exact klDiv_map_le _ _ hΞ

end Incognita.P012
