/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.TwoBatchesTight
public import Incognita.P012.BatchObs
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-! # P012, Lemma `lem:tilted`: the tilted measure against the two instances

Proof of the frozen statement `Incognita.Statements.P012.tiltedMeasure_change_of_measure`
[INC-P012, Lemma `lem:tilted`], with exactly its type.

* (i) is `map_batchObs_eq`: `𝐐_ℓ` and `P_θ` have the same rewards before `t_{ℓ-1}`.
* (ii) `e^{-S^ρ}` is the product of the inverse densities over the rounds `< t_ℓ`
  (`exp_neg_logLikelihoodRatio_add`), and weighting `θ_c`, `λ⁰_c` by the inverse of their densities
  with respect to `ρ_c` gives at most `ρ_c`. So the reward-dependent change of measure
  `Incognita.P000.withDensity_map_hist_le_of_withDensity` compares `𝐐_ℓ` with the environment that
  follows `ρ` before `t_ℓ` and `λ⁰` afterwards, under which `O_ℓ` has the same law as under `P_ρ`.
  The case `F = univ` gives `E_𝐐[e^{-S^ρ}] ≤ 1`, hence `S^ρ > -∞` almost surely.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning
open Incognita.BatchedBandits

open scoped ENNReal NNReal

namespace Incognita.P012

section LogLikelihoodRatio

variable {α Ω : Type*} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}

/-- The log-likelihood ratio is the logarithm of the product of the densities. -/
lemma logLikelihoodRatio_eq_log_prod (f : α → ℝ → ℝ≥0) (s : Finset ℕ) (ω : Ω) :
    logLikelihoodRatio A Y f s ω = ENNReal.log (∏ u ∈ s, (f (A u ω) (Y u ω) : ℝ≥0∞)) := by
  rw [ENNReal.log_prod, logLikelihoodRatio]

/-- The log-likelihood ratio is never `+∞`. -/
lemma logLikelihoodRatio_ne_top (f : α → ℝ → ℝ≥0) (s : Finset ℕ) (ω : Ω) :
    logLikelihoodRatio A Y f s ω ≠ ⊤ := by
  rw [logLikelihoodRatio_eq_log_prod, Ne, ENNReal.log_eq_top_iff]
  exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top

/-- `e^{-(S_1 + S_2)}` is the product of the inverse densities. -/
lemma exp_neg_logLikelihoodRatio_add (f f' : α → ℝ → ℝ≥0) (s s' : Finset ℕ) (ω : Ω) :
    EReal.exp (-(logLikelihoodRatio A Y f s ω + logLikelihoodRatio A Y f' s' ω)) =
      (∏ u ∈ s, (f (A u ω) (Y u ω) : ℝ≥0∞)⁻¹) * ∏ u ∈ s', (f' (A u ω) (Y u ω) : ℝ≥0∞)⁻¹ := by
  have h (f : α → ℝ → ℝ≥0) (s : Finset ℕ) : ∏ u ∈ s, (f (A u ω) (Y u ω) : ℝ≥0∞)⁻¹ =
      (∏ u ∈ s, (f (A u ω) (Y u ω) : ℝ≥0∞))⁻¹ :=
    (ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr ENNReal.coe_ne_top).symm
  have h0 (f : α → ℝ → ℝ≥0) (s : Finset ℕ) : ∏ u ∈ s, (f (A u ω) (Y u ω) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top
  rw [logLikelihoodRatio_eq_log_prod, logLikelihoodRatio_eq_log_prod, EReal.exp_neg, EReal.exp_add,
    ENNReal.exp_log, ENNReal.exp_log, h, h, ENNReal.mul_inv (Or.inr (h0 _ _)) (Or.inl (h0 _ _))]

/-- The log-likelihood ratio of rounds of a set `s ⊆ {0, …, r - 1}` is a measurable function of the
observations `O_ℓ` at `r = t_ℓ`. -/
lemma measurable_comap_logLikelihoodRatio [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : α → ℝ → ℝ≥0} (hf : ∀ c, Measurable (f c)) {s : Finset ℕ}
    {r : ℕ} (hs : ∀ u ∈ s, u < r) (M : ℕ) :
    Measurable[MeasurableSpace.comap (batchObs A Y r M) inferInstance]
      (logLikelihoodRatio A Y f s) := by
  have hf' : Measurable fun p : α × ℝ ↦ ENNReal.log (f p.1 p.2) :=
    measurable_from_prod_countable_right fun c ↦
      ENNReal.measurable_log.comp (hf c).coe_nnreal_ennreal
  refine Finset.measurable_fun_sum _ fun u hu ↦ ?_
  exact (hf'.comp ((measurable_pi_apply (⟨u, hs u hu⟩ : Fin r)).comp measurable_fst)).comp
    (comap_measurable (batchObs A Y r M))

end LogLikelihoodRatio

/-- [INC-P012, Lemma `lem:tilted`] In the setting of Definition `def:tilted`, for `ℓ ≥ 2` and an
instance `ρ` compared with `θ` and the tilt: (i) `O_{ℓ-1}` has the same law under `𝐐_ℓ` and `P_θ`;
(ii) `S^ρ` is a function of `O_ℓ`, finite `𝐐_ℓ`-almost surely, and `P_ρ(F) ≥ E_𝐐[1_F e^{-S^ρ}]` for
every `F ∈ σ(O_ℓ)`. The hypotheses on the class, that the laws of the tilt are on `[0, 1]` and that
`λ⁰_a = θ_a` are not used (frozen type). -/
@[nolint unusedArguments]
theorem tiltedMeasure_change_of_measure {α : Type*}
    [Fintype α] [Nontrivial α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (_hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (θ l0 : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ]
    [ProbabilityTheory.IsMarkovKernel l0] (_hθ : θ ∈ Θ)
    (_hl0 : ∀ c, l0 c ∈ Incognita.BatchedBandits.unitLaws)
    (_hl0a : l0 (Bandits.bestArm θ) = θ (Bandits.bestArm θ))
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (ρ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel ρ]
    {gd hd : α → ℝ → NNReal}
    (hρ : Incognita.BatchedBandits.IsTiltComparable θ l0 ρ (Bandits.bestArm θ) gd hd)
    {Sr : (ℕ → Learning.Round Unit α ℝ) → EReal}
    (hSr : Sr = fun ω ↦
      Incognita.BatchedBandits.logLikelihoodRatio Learning.IT.action Learning.IT.feedback gd
        (Finset.range (g.t (ℓ - 1))) ω +
      Incognita.BatchedBandits.logLikelihoodRatio Learning.IT.action Learning.IT.feedback hd
        (Finset.Ico (g.t (ℓ - 1)) (g.t ℓ)) ω) :
    -- (i)
    (Incognita.BatchedBandits.tiltedMeasure alg g ℓ θ l0).map
        (Incognita.BatchedBandits.batchObs Learning.IT.action Learning.IT.feedback
          (g.t (ℓ - 1)) (g.t ℓ)) =
      (Learning.trajMeasure alg (Learning.Environment.bandit θ)).map
        (Incognita.BatchedBandits.batchObs Learning.IT.action Learning.IT.feedback
          (g.t (ℓ - 1)) (g.t ℓ)) ∧
    -- (ii)
    @Measurable _ _ (MeasurableSpace.comap
      (Incognita.BatchedBandits.batchObs Learning.IT.action Learning.IT.feedback
        (g.t ℓ) (g.t (ℓ + 1))) inferInstance) _ Sr ∧
    (∀ᵐ ω ∂(Incognita.BatchedBandits.tiltedMeasure alg g ℓ θ l0), Sr ω ≠ ⊥ ∧ Sr ω ≠ ⊤) ∧
    ∀ F : Set (ℕ → Learning.Round Unit α ℝ),
      @MeasurableSet _ (MeasurableSpace.comap
        (Incognita.BatchedBandits.batchObs Learning.IT.action Learning.IT.feedback
          (g.t ℓ) (g.t (ℓ + 1))) inferInstance) F →
      ∫⁻ ω in F, EReal.exp (-Sr ω) ∂(Incognita.BatchedBandits.tiltedMeasure alg g ℓ θ l0) ≤
        Learning.trajMeasure alg (Learning.Environment.bandit ρ) F := by
  set r₀ := g.t (ℓ - 1) with hr₀
  set r := g.t ℓ with hr
  set M := g.t (ℓ + 1)
  have hr₀r : r₀ ≤ r := g.strictMono.monotone (Nat.sub_le ℓ 1)
  have hrM : r ≤ M := g.strictMono.monotone (Nat.le_succ ℓ)
  have hO : Measurable (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback r M) := by
    unfold batchObs
    fun_prop
  have hSm : Measurable[MeasurableSpace.comap (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ))
      IT.feedback r M) inferInstance] Sr := by
    rw [hSr]
    exact (measurable_comap_logLikelihoodRatio hρ.measurable_density
      (fun u hu ↦ (Finset.mem_range.1 hu).trans_le hr₀r) M).add
      (measurable_comap_logLikelihoodRatio hρ.measurable_tilt_density
        (fun u hu ↦ (Finset.mem_Ico.1 hu).2) M)
  -- the environment that follows `ρ` before `t_ℓ` and the tilt afterwards
  let e : Environment Unit α ℝ := Environment.banditSeq fun n ↦ if n < r then ρ else l0
  -- the inverse densities
  let w : ℕ → α → ℝ → ℝ≥0∞ := fun n c y ↦
    if n < r₀ then (gd c y : ℝ≥0∞)⁻¹ else if n < r then (hd c y : ℝ≥0∞)⁻¹ else 1
  have hw : ∀ n, Measurable fun p : α × ℝ ↦ w n p.1 p.2 := fun n ↦
    measurable_from_prod_countable_right fun c ↦ by
      simp only [w]
      split_ifs
      exacts [(hρ.measurable_density c).coe_nnreal_ennreal.inv,
        (hρ.measurable_tilt_density c).coe_nnreal_ennreal.inv, measurable_const]
  have hfb : ∀ n z, ((Environment.banditSeq fun n ↦ if n < r₀ then θ else l0).feedback n
      z).withDensity (w n z.2) ≤ e.feedback n z := fun n z ↦ by
    simp only [e, w, feedback_banditSeq, Kernel.prodMkLeft_apply]
    by_cases h₀ : n < r₀
    · simp only [h₀, h₀.trans_le hr₀r, ↓reduceIte]
      rw [hρ.eq_withDensity z.2]
      exact withDensity_inv_same_le (hρ.measurable_density z.2).coe_nnreal_ennreal.aemeasurable
    · by_cases h : n < r
      · simp only [h₀, h, ↓reduceIte]
        rw [hρ.tilt_eq_withDensity z.2]
        exact withDensity_inv_same_le
          (hρ.measurable_tilt_density z.2).coe_nnreal_ennreal.aemeasurable
      · simp only [h₀, h, ↓reduceIte]
        exact withDensity_one.le
  have hexp : ∀ ω : ℕ → Round Unit α ℝ, EReal.exp (-Sr ω) =
      ∏ i : Fin M, w i (IT.hist M ω i).action (IT.hist M ω i).feedback := fun ω ↦ by
    change _ = ∏ i : Fin M, w i (IT.action i ω) (IT.feedback i ω)
    rw [hSr, exp_neg_logLikelihoodRatio_add,
      Fin.prod_univ_eq_prod_range (fun i ↦ w i (IT.action i ω) (IT.feedback i ω)) M,
      ← Finset.prod_range_mul_prod_Ico _ hrM, ← Finset.prod_range_mul_prod_Ico _ hr₀r,
      Finset.prod_eq_one (s := Finset.Ico r M), mul_one]
    · congr 1
      · exact Finset.prod_congr rfl fun u hu ↦ by simp [w, Finset.mem_range.1 hu]
      · exact Finset.prod_congr rfl fun u hu ↦ by
          simp [w, (Finset.mem_Ico.1 hu).2, (Finset.mem_Ico.1 hu).1.not_gt]
    · intro u hu
      have := (Finset.mem_Ico.1 hu).1
      simp [w, this.not_gt, (hr₀r.trans this).not_gt]
  have hwm : Measurable fun h : Hist Unit α ℝ M ↦ ∏ i : Fin M, w i (h i).action (h i).feedback :=
    Finset.measurable_prod _ fun i _ ↦
      (hw i).comp (LMLExplore.measurable_round_action_feedback i)
  have hF : ∀ F : Set (ℕ → Round Unit α ℝ), MeasurableSet[MeasurableSpace.comap
      (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback r M) inferInstance] F →
      ∫⁻ ω in F, EReal.exp (-Sr ω) ∂(tiltedMeasure alg g ℓ θ l0) ≤
        trajMeasure alg (Environment.bandit ρ) F := by
    rintro _ ⟨B, hB, rfl⟩
    have hlaw := map_batchObs_eq alg (env := Environment.bandit ρ) (env' := e) hrM
      (fun n hn ↦ by simp [e, hn]) fun n hn ↦ hb.seesRewardsUpTo_of_lt hn
    set B' : Set (Hist Unit α ℝ M) := (fun h ↦
      ((fun i : Fin r ↦ ((h (i.castLE hrM)).action, (h (i.castLE hrM)).feedback),
        fun j : Fin (M - r) ↦ (h ⟨r + j, by omega⟩).action) :
          (Fin r → α × ℝ) × (Fin (M - r) → α))) ⁻¹' B
    have hB' : MeasurableSet B' := measurableSet_preimage (by fun_prop) hB
    have hpre : batchObs IT.action IT.feedback r M ⁻¹' B = IT.hist M ⁻¹' B' := rfl
    rw [← Measure.map_apply hO hB, hlaw, Measure.map_apply hO hB, hpre,
      ← Measure.map_apply (IT.measurable_hist M) hB']
    simp_rw [hexp]
    rw [← setLIntegral_map hB' hwm (IT.measurable_hist M), ← withDensity_apply _ hB']
    exact P000.withDensity_map_hist_le_of_withDensity alg hw hfb M B'
  refine ⟨map_batchObs_eq alg hr₀r (fun n hn ↦ by simp [← hr₀, hn]) fun n hn ↦ ?_, hSm, ?_,
    hF⟩
  · have h1 : ℓ - 1 + 1 = ℓ := by omega
    exact hb.seesRewardsUpTo_of_lt (by rwa [h1])
  · have h1 : ∫⁻ ω, EReal.exp (-Sr ω) ∂(tiltedMeasure alg g ℓ θ l0) ≠ ∞ := by
      rw [← setLIntegral_univ]
      exact ((hF _ MeasurableSet.univ).trans_lt (measure_lt_top _ _)).ne
    have hem : Measurable fun ω ↦ EReal.exp (-Sr ω) := by
      simp_rw [hexp]
      exact hwm.comp (IT.measurable_hist M)
    filter_upwards [ae_lt_top hem h1] with ω hω
    refine ⟨fun h ↦ by simp [h] at hω, ?_⟩
    rw [hSr]
    exact EReal.add_ne_top (logLikelihoodRatio_ne_top _ _ _) (logLikelihoodRatio_ne_top _ _ _)

end Incognita.P012
