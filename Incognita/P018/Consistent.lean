/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.BadEvents
import Incognita.P010.StackModel
import Incognita.P016.CappedExplore
import Incognita.P016.SourceGameStack
import Incognita.P018.UCBRegret
import LMLExplore.Analysis.SpecialFunctions.Log.Basic

/-! # P018, `lem:risk`, last claim: `Plan-Test-Commit` is consistent

## Main statements

* `priorGame_eq_map_stackHist`: the game of a deterministic learner with prior data, on the stacks.
* `priorGame_planTestCommit`: the case of `Plan-Test-Commit`.
* `ptc_consistent` [INC-P018, lem:risk]: the last claim. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P018

/-- **The stack model of a deterministic learner with prior data**: the law of the game is that of
the prior data and of the history on independent stacks. In
`Incognita.P016.exists_priorGame_eq_map_priorStackHist` the learner may be randomised, and its
choice functions are not given. -/
lemma priorGame_eq_map_stackHist {𝒵 α : Type*} [MeasurableSpace 𝒵] [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {π : PriorDataAlgorithm 𝒵 α}
    {f : (n : ℕ) → 𝒵 × (Fin n → α × ℝ) → α} (hf : ∀ n, Measurable (f n))
    (hπ : ∀ n p, π.policy n p = Measure.dirac (f n p)) (P : Measure 𝒵) [IsProbabilityMeasure P]
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (T : ℕ)
    (hm : Measurable fun x : 𝒵 × (α → ℕ → ℝ) ↦ stackHist (fun n h ↦ f n (x.1, h)) x.2 T) :
    priorGame P ν π T =
      (P.prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k)).map
        fun x ↦ (x.1, stackHist (fun n h ↦ f n (x.1, h)) x.2 T) := by
  have hm' := measurable_fst.prodMk hm
  have key : ∀ z, π.onlineKernel ν T z =
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k).map
        fun X ↦ stackHist (fun n h ↦ f n (z, h)) X T := fun z ↦ by
    have hz : ∀ n, Measurable fun p : Source α × (Fin n → α × ℝ) ↦ (z, p.2) := fun n ↦ by fun_prop
    let τ : TransferAlgorithm α :=
      { policy := fun n ↦ (π.policy n).comap _ (hz n)
        isMarkovKernel_policy := fun n ↦ Kernel.IsMarkovKernel.comap _ (hz n) }
    rw [P016.onlineKernel_apply_eq_of_policy_eq (τ := τ) (s := (0, 0)) ν (fun _ _ ↦ rfl) T]
    exact P010.onlineKernel_apply_eq_map_stackHist (π := τ) (s := (0, 0))
      (fun n ↦ (hf n).comp measurable_prodMk_left) (fun n h ↦ hπ n (z, h)) ν T
  ext B hB
  rw [priorGame, Measure.compProd_apply hB, Measure.map_apply hm' hB,
    Measure.prod_apply (hm' hB)]
  refine lintegral_congr fun z ↦ ?_
  have hz : Measurable fun X : α → ℕ → ℝ ↦ stackHist (fun n h ↦ f n (z, h)) X T :=
    hm.comp measurable_prodMk_left
  rw [key z, Measure.map_apply hz (measurable_prodMk_left hB)]
  rfl

section Game

variable {Θ α ι : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSpace ι]
  {M : StructuredModel Θ α ι} [Nonempty Θ] [Nonempty α] [MeasurableSingletonClass α]
  (e : Fin (Fintype.card α) ≃ α) {S : Schedule α}

/-- **The game of `Plan-Test-Commit` on the stacks.** -/
lemma priorGame_planTestCommit {𝒵 : ℕ → Type*} [∀ T, MeasurableSpace (𝒵 T)] (g : ℕ → ℝ)
    {G : (T : ℕ) → 𝒵 T → Θ → EReal} {T : ℕ} {P : Θ → Measure (𝒵 T)}
    [∀ ϑ, IsProbabilityMeasure (P ϑ)] (hG : IsPriorEvidence P (G T)) (θ : Θ) :
    priorGame (P θ) (M.target θ) (M.planTestCommit e S g G T) T =
      ((P θ).prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)).map
        fun x ↦ (x.1, M.ptcHist e S (g T) T (G T x.1) x.2) :=
  priorGame_eq_map_stackHist (M.measurable_ptcArm e S (g T) T hG)
    (M.planTestCommit_policy e S T g hG) (P θ) (M.target θ) T (measurable_ptcHist e (g T) hG)

/-- The mean regret of `Plan-Test-Commit` is a mean on the stacks. -/
lemma integral_onlineRegret_planTestCommit {𝒵 : ℕ → Type*} [∀ T, MeasurableSpace (𝒵 T)] (g : ℕ → ℝ)
    {G : (T : ℕ) → 𝒵 T → Θ → EReal} {T : ℕ} {P : Θ → Measure (𝒵 T)}
    [∀ ϑ, IsProbabilityMeasure (P ϑ)] (hG : IsPriorEvidence P (G T)) (θ : Θ) :
    ∫ x, onlineRegret (M.target θ) x.2
        ∂(priorGame (P θ) (M.target θ) (M.planTestCommit e S g G T) T) =
      ∫ x, onlineRegret (M.target θ) (M.ptcHist e S (g T) T (G T x.1) x.2.2)
        ∂(priorStackMeasure (P θ) (Measure.dirac ()) (M.target θ)) := by
  have hR : Measurable fun x : 𝒵 T × (Fin T → α × ℝ) ↦ onlineRegret (M.target θ) x.2 := by fun_prop
  have hH := measurable_ptcHist (M := M) e (S := S) (g T) (T := T) hG
  have hR' : Measurable fun x : 𝒵 T × (α → ℕ → ℝ) ↦
      onlineRegret (M.target θ) (M.ptcHist e S (g T) T (G T x.1) x.2) :=
    (measurable_onlineRegret _ _).comp hH
  have hdrop := measurePreserving_drop_randomisation (P θ) (Measure.dirac ()) (M.target θ)
  rw [priorGame_planTestCommit e g hG, integral_map (measurable_fst.prodMk hH).aemeasurable
    hR.aestronglyMeasurable, ← hdrop.map_eq, integral_map hdrop.measurable.aemeasurable
      hR'.aestronglyMeasurable]

end Game

/-- [INC-P018, Lemma `lem:risk`, last claim] If `g_T = 0` or `g_T → 0`, and if `w_T ≤ log T` for `T`
large, `Plan-Test-Commit` is consistent, for any schedule and any prior evidence. -/
theorem ptc_consistent {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι}
    (hM : M.HasContinuousDivergences)
    (S : Schedule α) (e : Fin (Fintype.card α) ≃ α) (hw : ∀ᶠ T : ℕ in atTop, S.width T ≤ Real.log T)
    {𝒵 : ℕ → Type*} [∀ T, MeasurableSpace (𝒵 T)] {P : (T : ℕ) → Θ → Measure (𝒵 T)}
    [∀ T ϑ, IsProbabilityMeasure (P T ϑ)] {G : (T : ℕ) → 𝒵 T → Θ → EReal}
    (hG : ∀ T, S.start ≤ T → IsPriorEvidence (P T) (G T))
    {g : ℕ → ℝ} (hg : ∀ T, g T ∈ Set.Icc (0 : ℝ) 1) (hg0 : Tendsto g atTop (𝓝 0)) :
    M.IsConsistentLearner P (M.planTestCommit e S g G) := by
  classical
  intro θ c hc
  obtain ⟨C, hC⟩ := ucb_regret hK M θ
  have hgap : ∀ᶠ T in atTop, ∀ k, 0 < gap (M.target θ) k → g T ≤ gap (M.target θ) k :=
    eventually_all.2 fun k ↦ by
      by_cases h : 0 < gap (M.target θ) k
      · filter_upwards [hg0.eventually_le_const h] with T hT _ using hT
      · exact .of_forall fun T h' ↦ (h h').elim
  -- the regret is at most `D ((log T)² + 1)`
  set D : ℝ := Fintype.card α + |C| + 1 with hD
  have hlim : Tendsto (fun T : ℕ ↦ D * ((Real.log T ^ 2 + 1) / (T : ℝ) ^ c)) atTop (𝓝 0) := by
    simpa using (P016.tendsto_log_sq_add_div_rpow 1 hc).const_mul D
  refine squeeze_zero' (.of_forall fun T ↦ div_nonneg (integral_nonneg fun x ↦
    onlineRegret_nonneg _ _) (by positivity)) ?_ hlim
  filter_upwards [hw, hgap, eventually_ge_atTop S.start] with T hwT hgT hT
  rw [← mul_div_assoc]
  gcongr
  rw [integral_onlineRegret_planTestCommit e g (hG T hT)]
  have h := (bad_events hK hM S e hT (hG T hT) (Measure.dirac ()) θ (hg T) hgT).2.2 C hC Set.univ
    .univ (ae_of_all _ fun x _ ↦ Set.mem_univ x)
  rw [setIntegral_univ, probReal_univ, mul_one] at h
  have hL := Real.one_le_log_natCast_of_three_le (S.three_le_start.trans hT)
  -- `m_T ≤ w_T log T + 1 ≤ (log T)² + 1`
  have hm : (S.maxPulls T : ℝ) ≤ Real.log T ^ 2 + 1 := by
    have h1 : (S.maxPulls T : ℝ) ≤ ⌈S.width T * Real.log T⌉₊ := by exact_mod_cast min_le_left _ _
    have hw0 : 0 ≤ S.width T := zero_le_one.trans (S.one_le_width T (by exact_mod_cast hT))
    have h2 := (Nat.ceil_lt_add_one (mul_nonneg hw0 (zero_le_one.trans hL))).le
    nlinarith
  have := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (Fintype.card α))
  have hCL : C * Real.log T ≤ |C| * (Real.log T ^ 2 + 1) :=
    mul_le_mul (le_abs_self C) (by nlinarith) (zero_le_one.trans hL) (abs_nonneg C)
  nlinarith [sq_nonneg (Real.log T)]

end Incognita.P018
