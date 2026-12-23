/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.LowerBound
public import Incognita.P001.ScreenCoreUpper
public import Incognita.StochasticBandits.RandomizedMinimax

/-! # P001, `thm:main`: the limit of the normalized minimax regret

* `upper_bound` [INC-P001, Theorem `thm:main`(ii)]: Step 7 of the proof of `thm:u-upper`. The
  policy Screen-Core has an external randomization; one LML learner has its regret on every instance
  (Kuhn's theorem, `minimaxRegret_le_iSup_randomizedRegret`), since its action maps are jointly
  measurable in the randomization and the history (`measurable_algorithm_policy`).
* `tendsto_minimaxRegret` [INC-P001, Theorem `thm:main`]: `lower_bound` and `upper_bound`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Filter

open scoped ENNReal Topology

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame
  Incognita.StochasticBandits.ScreenCore

/-- The learners `algorithm … z` of Screen-Core form a jointly measurable family: the arms of the
history take finitely many values, and for fixed arms the action is measurable in the randomization
and the rewards (`measurable_nextArm_comp`). -/
lemma measurable_algorithm_policy {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (e : α ≃ Fin (Fintype.card α))
    (σbar σp δ A : ℝ) (π : DiscretePolicy α) (T n : ℕ) (a : α) :
    Measurable fun x : (ℝ × (ℕ → ℝ)) × (Hist Unit α ℝ n × Unit) ↦
      (algorithm e σbar σp δ A π T x.1).policy n x.2 {a} := by
  have h1 : ∀ x : (ℝ × (ℕ → ℝ)) × (Hist Unit α ℝ n × Unit),
      (algorithm e σbar σp δ A π T x.1).policy n x.2 {a} =
        ({a} : Set α).indicator 1 (nextArm e σbar σp δ A π T x.1.1 x.1.2 n
          (extendArms e n fun i ↦ (x.2.1 i).action) (LMLExplore.Bandits.histReward x.2.1)) :=
    fun x ↦ by
      simp [algorithm, histArms, Kernel.deterministic_apply,
        Measure.dirac_apply' _ (measurableSet_singleton a)]
  simp_rw [h1]
  refine (measurable_one.indicator (measurableSet_singleton a)).comp
    (BatchedBandits.HY.measurable_comp_arm
      (F := fun (w : Fin n → α) (x : (ℝ × (ℕ → ℝ)) × (Hist Unit α ℝ n × Unit)) ↦
        nextArm e σbar σp δ A π T x.1.1 x.1.2 n (extendArms e n w)
          (LMLExplore.Bandits.histReward x.2.1)) (fun w ↦
      measurable_nextArm_comp e π σbar σp δ A T n (extendArms e n w)
        (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
        ((LMLExplore.Bandits.measurable_histReward n).comp (measurable_fst.comp measurable_snd)))
      (Measurable.of_eval fun i ↦ Round.measurable_action.comp
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))))

/-- [INC-P001, Theorem `thm:main`(ii), the bound on `R⋆`] Let `K ≥ 2` and let `𝒞` satisfy (R1) with
variance `σ̄`. Then `limsup_{T → ∞} R⋆_{K,𝒞}(T) / √T ≤ σ̄ V_K`, in eventual form:
`R⋆_{K,𝒞}(T) ≤ c √T` eventually, for every `c > σ̄ V_K`.

As in the paper (Step 7 of the proof of `thm:u-upper`): `𝒞 ⊆ 𝒞(a, b, σ̄, σ_p)`, and Screen-Core with
the parameters of `screenCore_upper` for `ε` small. -/
theorem upper_bound
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.RegularR1 C σbar) :
    (∀ c > ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T ≤
        c * ENNReal.ofReal (Real.sqrt T)) := by
  intro c hc
  obtain ⟨hσ, a, b, σp, hab, hσp, hsub⟩ := hC
  -- `ε ∈ (0, 1]` with `σ̄ V_K + (3σ̄ + 4) ε < c`
  obtain ⟨ε, hεc, hε0, hε1⟩ : ∃ ε : ℝ, ENNReal.ofReal σbar * value α +
      ENNReal.ofReal ((3 * σbar + 4) * ε) < c ∧ 0 < ε ∧ ε ≤ 1 := by
    have ht : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal σbar * value α +
        ENNReal.ofReal ((3 * σbar + 4) * ε)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal σbar * value α)) := by
      have h : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ((3 * σbar + 4) * ε)) (𝓝[>] 0) (𝓝 0) :=
        ((ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto' 0 0
          (by simp)).mono_left nhdsWithin_le_nhds
      simpa using h.const_add (ENNReal.ofReal σbar * value α)
    obtain ⟨ε, h1, h2⟩ := ((ht.eventually (gt_mem_nhds hc)).and
      (Ioc_mem_nhdsGT zero_lt_one)).exists
    exact ⟨ε, h1, h2.1, h2.2⟩
  let e := Fintype.equivFin α
  obtain ⟨δ, -, A, -, π, -, T₁, hT₁⟩ := screenCore_upper e hab hσ hσp hε0 hε1
  have hI : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hR : IsProbabilityMeasure randomization := by unfold randomization; infer_instance
  filter_upwards [eventually_ge_atTop T₁] with T hT
  refine (minimaxRegret_le_iSup_randomizedRegret randomization (algorithm e σbar σp δ A π T)
    (measurable_algorithm_policy e σbar σp δ A π T) _ T).trans
      (iSup₂_le fun ν hν ↦ iSup_le fun _ ↦ ?_)
  exact (hT₁ T hT ν fun k ↦ hsub (hν k)).trans (mul_le_mul_left hεc.le _)

/-- [INC-P001, Theorem `thm:main`] **The constant exists.** Let `K ≥ 2` and let `𝒞` be a regular
class with variance `σ̄`. Then `lim_{T → ∞} R⋆_{K,𝒞}(T) / √T = σ̄ V_K`, in eventual form: part (i)
is `lower_bound`, from (R2), and part (ii) is `upper_bound`, from (R1). -/
theorem tendsto_minimaxRegret
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {σbar : ℝ}
    (hC : Incognita.StochasticBandits.IsRegular C σbar) :
    (∀ c < ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, c * ENNReal.ofReal (Real.sqrt T) ≤
        Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T) ∧
    (∀ c > ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α,
      ∀ᶠ T : ℕ in Filter.atTop, Incognita.StochasticBandits.minimaxRegret
          (Incognita.StochasticBandits.productClass fun _ : α ↦ C) T ≤
        c * ENNReal.ofReal (Real.sqrt T)) :=
  ⟨lower_bound hC.2, upper_bound hC.1⟩

end Incognita.P001
