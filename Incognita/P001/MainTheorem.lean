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

* `upper_bound_screenCore` [INC-P001, Theorem `thm:main`(ii), the bound on Screen-Core]: Step 7 of
  the proof of `thm:u-upper`.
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

/-- [INC-P001, Theorem `thm:main`(ii), the bound on Screen-Core] Let `K ≥ 2` and let `𝒞` satisfy
(R1) with variance `σ̄`: `𝒞 ⊆ 𝒞(a, b, σ̄, σ_p)`. Then for every `ε > 0` there are parameters
`δ ∈ (0, 1/2]`, `A ≥ 8` and a continuous batched policy `π°` such that
`sup_{ν ∈ 𝒞^K} R_T(SC(δ, A, π°), ν) ≤ (σ̄ V_K + ε) √T` for `T` large enough.

As in the paper (Step 7 of the proof of `thm:u-upper`): `screenCore_upper` with
`min(1, ε / (3σ̄ + 4))`. -/
theorem upper_bound_screenCore
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (e : α ≃ Fin (Fintype.card α))
    {C : Set (MeasureTheory.Measure ℝ)} {a b σbar σp : ℝ} (hab : a < b) (hσbar : 0 < σbar)
    (hσp : σbar ≤ σp) (hC : C ⊆ Incognita.StochasticBandits.subGaussClass a b σbar σp)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∃ A : ℝ, 8 ≤ A ∧
      ∃ π : Incognita.StochasticBandits.LimitGame.DiscretePolicy α, π.IsPathContinuous ∧
        ∀ᶠ T : ℕ in Filter.atTop,
          ∀ ν ∈ Incognita.StochasticBandits.productClass (fun _ : α ↦ C),
            ∀ [ProbabilityTheory.IsMarkovKernel ν],
              Incognita.StochasticBandits.ScreenCore.expectedRegret e σbar σp δ A π ν T ≤
                (ENNReal.ofReal σbar * Incognita.StochasticBandits.LimitGame.value α +
                  ENNReal.ofReal ε) * ENNReal.ofReal (Real.sqrt T) := by
  have hpos : 0 < 3 * σbar + 4 := by positivity
  obtain ⟨δ, hδ, A, hA, π, hπ, T₁, hT₁⟩ := screenCore_upper e hab hσbar hσp
    (lt_min one_pos (div_pos hε hpos)) (min_le_left 1 (ε / (3 * σbar + 4)))
  refine ⟨δ, hδ, A, hA, π, hπ, ?_⟩
  filter_upwards [eventually_ge_atTop T₁] with T hT ν hν _
  refine (hT₁ T hT ν fun k ↦ hC (hν k)).trans ?_
  gcongr
  calc (3 * σbar + 4) * min 1 (ε / (3 * σbar + 4))
      ≤ (3 * σbar + 4) * (ε / (3 * σbar + 4)) := by gcongr; exact min_le_right _ _
    _ = ε := mul_div_cancel₀ ε hpos.ne'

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
