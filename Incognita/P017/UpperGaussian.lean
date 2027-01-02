/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.SimulatedDecisions
public import Incognita.P017.RequestLaw
public import Incognita.P017.ValueBounds
public import Incognita.StochasticBandits.LocalFamily
public import Incognita.StochasticBandits.RandomizedMinimax
public import LMLExplore.SequentialLearning.HistoryDensity
public import TauCeti.Probability.Martingale.ContinuousStopping
public import TauCeti.Probability.Martingale.NullAugmentation
public import TauCeti.Probability.Martingale.RightContinuousFiltration

/-! # P017, `thm:upper`: `Follow-the-game` attains the anytime value for Gaussian rewards

The proof of the frozen statement `Incognita.Statements.P017.upper_gaussian` [INC-P017, Theorem
`thm:upper`], with the paper's argument.

* Steps 1 and 2 (`Incognita.P017.RequestStopping`, `Incognita.P017.RequestLaw`): the requests of `Q`
  are a run of `Follow-the-game` against the arms `N(0, σ²)` (`exists_isAlgEnvSeq_request`).
* Step 3: the change of measure to the arms `N(μ_k, σ²)` gives the likelihood ratio of the anytime
  game at the time `θ` of the last request (`ofReal_integral_regret_followTheGame`), and optional
  sampling replaces `θ` by `n - 1` (`lintegral_likelihoodAt_stopped`).
* Step 4: the numbers of pulls are at most `τ_k(n - 1) + 1`.

## Main statements

* `Incognita.P017.upper_gaussian` [INC-P017, Theorem `thm:upper`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Learning Bandits

open scoped ENNReal NNReal

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

/-- Optional sampling of a nonnegative continuous martingale at a bounded stopping time, against a
nonnegative function of its past. -/
lemma lintegral_stoppedValue_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hMc : ∀ ω, Continuous fun t ↦ M t ω) (h0 : ∀ t ω, 0 ≤ M t ω) {θ : Ω → WithTop ℝ≥0}
    (hθ : IsStoppingTime ℱ θ) {T : ℝ≥0} (hb : ∀ ω, θ ω ≤ T) {f : Ω → ℝ≥0∞}
    (hf : Measurable[hθ.measurableSpace] f) :
    ∫⁻ ω, ENNReal.ofReal (stoppedValue M θ ω) * f ω ∂P =
      ∫⁻ ω, ENNReal.ofReal (M T ω) * f ω ∂P := by
  have hle := hθ.measurableSpace_le
  have hprog := hM.stronglyAdapted.isStronglyProgressive_of_continuous hMc
  have hS : stoppedValue M θ =ᵐ[P] P[M T | hθ.measurableSpace] :=
    hM.stoppedValue_ae_eq_condExp_of_le_const_of_ae_isRightContinuous hprog
      (.of_forall fun ω t ↦ (hMc ω).continuousAt.continuousWithinAt) hθ hb
  have hSi : Integrable (stoppedValue M θ) P := integrable_condExp.congr hS.symm
  have hSm : Measurable (stoppedValue M θ) := (measurable_stoppedValue hprog hθ).mono hle le_rfl
  have hTm : Measurable (M T) := ((hM.stronglyAdapted T).mono (ℱ.le T)).measurable
  have key : (P.withDensity fun ω ↦ ENNReal.ofReal (stoppedValue M θ ω)).trim hle =
      (P.withDensity fun ω ↦ ENNReal.ofReal (M T ω)).trim hle := by
    refine @Measure.ext _ hθ.measurableSpace _ _ fun A hA ↦ ?_
    rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA,
      withDensity_apply _ (hle A hA), withDensity_apply _ (hle A hA),
      ← ofReal_integral_eq_lintegral_ofReal hSi.restrict (ae_of_all _ fun ω ↦ h0 _ ω),
      ← ofReal_integral_eq_lintegral_ofReal (hM.integrable T).restrict (ae_of_all _ (h0 T)),
      ← setIntegral_condExp hle (hM.integrable T) hA]
    exact congrArg _ (setIntegral_congr_ae (hle A hA) (hS.mono fun _ h _ ↦ h))
  have hf' := hf.mono hle le_rfl
  have h1 := lintegral_withDensity_eq_lintegral_mul P hSm.ennreal_ofReal hf'
  have h2 := lintegral_withDensity_eq_lintegral_mul P hTm.ennreal_ofReal hf'
  simp only [Pi.mul_apply] at h1 h2
  rw [← h1, ← h2, ← lintegral_trim hle hf, ← lintegral_trim hle hf, key]

section Game

variable {α : Type*} [Fintype α] [Nontrivial α]

/-- **Optional sampling of the likelihood ratio** [INC-P017, proof of Theorem `thm:upper`, Step 3]:
against a nonnegative function of the past of a stopping time `θ ≤ T` of the usual augmentation, the
likelihood ratio at `θ` can be replaced by the likelihood ratio at `T`. -/
lemma lintegral_likelihoodAt_stopped [DecidableEq α] {Q : Measure (OmegaHalfLine α)}
    (hQ : IsHalfLinePolicy α Q) (h : α → ℝ) {θ : OmegaHalfLine α → ℝ≥0}
    (hθ : IsStoppingTime ((halfLineFiltration α).rightCont.nullAugment Q)
      fun ω ↦ (θ ω : WithTop ℝ≥0)) {T : ℝ≥0} (hT : ∀ᵐ ω ∂Q, θ ω ≤ T)
    {f : OmegaHalfLine α → ℝ≥0∞} (hf : Measurable[hθ.measurableSpace] f) :
    ∫⁻ ω, ENNReal.ofReal (likelihoodAt h (θ ω) ω) * f ω ∂Q =
      ∫⁻ ω, ENNReal.ofReal (likelihoodAt h T ω) * f ω ∂Q := by
  have := hQ.isProbabilityMeasure
  have hc : ∀ ω : OmegaHalfLine α, Continuous fun t ↦ likelihoodAt h t ω := fun ω ↦ by
    unfold likelihoodAt
    fun_prop
  -- the martingale for the usual augmentation, on the completed space
  have hM := ((martingale_likelihoodAt_halfLine hQ h).rightCont fun s ↦
    Filter.Eventually.of_forall fun ω ↦ (hc ω).continuousAt.continuousWithinAt).nullAugment
  -- the stopping time `min θ T` has the same past
  have hθ' := hθ.min_const T
  have hae : ∀ᵐ ω ∂Q, min (θ ω : WithTop ℝ≥0) T = θ ω := hT.mono fun ω hω ↦
    min_eq_left (WithTop.coe_le_coe.2 hω)
  have hf' : Measurable[hθ'.measurableSpace] f := fun s hs ↦
    ⟨(hf hs).1, fun i ↦ by
      have h := (hf hs).2 i
      rw [Filtration.nullAugment_apply] at h ⊢
      refine EventuallyMeasurableSet.congr h ?_
      filter_upwards [hae] with ω hω
      change (_ ∧ _) ↔ (_ ∧ _)
      simp only [Set.mem_ofPred_eq, hω]⟩
  have hfin : IsFiniteMeasure Q.completion :=
    ⟨by rw [Measure.coe_completion]; exact measure_lt_top Q _⟩
  have hS := @lintegral_stoppedValue_mul _ _ _ hfin _ _ hM hc (fun _ _ ↦ (Real.exp_pos _).le) _
    hθ' T (fun ω ↦ min_le_right _ _) f hf'
  -- back to the measure `Q`
  have hcomp : ∀ g : OmegaHalfLine α → ℝ≥0∞, AEMeasurable g Q →
      @lintegral _ (eventuallyMeasurableSpace inferInstance (ae Q)) Q.completion g =
        ∫⁻ ω, g ω ∂Q := fun g hg ↦
    Q.measurePreserving_id_completion.hasLaw.lintegral_comp hg
  have hfm : AEMeasurable f Q :=
    NullMeasurable.aemeasurable fun s hs ↦ hθ.measurableSpace_le _ (hf hs)
  have hlm : AEMeasurable (fun ω ↦ ENNReal.ofReal (likelihoodAt h (θ ω) ω)) Q := by
    have hg : Measurable fun x : (α → ℝ) × (α → ℝ) ↦ ENNReal.ofReal
        (Real.exp (∑ k, h k * x.1 k - (∑ k, h k ^ 2 * x.2 k) / 2)) := by fun_prop
    exact NullMeasurable.aemeasurable fun s hs ↦
      hθ.measurableSpace_le _ (measurable_stopped_coord hθ (hg hs))
  refine (hcomp _ (hlm.mul hfm)).symm.trans (Eq.trans (lintegral_congr_ae (hae.mono fun ω hω ↦ ?_))
    (hS.trans (hcomp _ ((measurable_ofReal_likelihoodAt' h T).aemeasurable.mul hfm))))
  simp only [stoppedValue, Pi.mul_apply, hω]
  rfl

variable [LinearOrder α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {Q : Measure (OmegaHalfLine α)} [IsProbabilityMeasure Q]

/-- **The requests of `Q` are a run of `Follow-the-game`** against the arms `N(0, σ²)` [INC-P017,
proof of Theorem `thm:upper`, Step 2]: the arms requested, with `σ` times the rewards. -/
lemma exists_isAlgEnvSeq_request (hQ : IsHalfLinePolicy α Q) {σ : ℝ} (hσ : 0 < σ)
    {ν₀ : Kernel α ℝ} [IsMarkovKernel ν₀] (hν₀ : ∀ k, ν₀ k = gaussianReal 0 (σ ^ 2).toNNReal) :
    ∃ (A : ℕ → OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) → α)
      (Y : ℕ → OmegaHalfLine α × (α → C(ℝ≥0, ℝ)) → ℝ),
      (∀ᵐ p ∂gameLaw Q, ∀ n, A n p = requestArm (fun i ↦ i) n p ∧
        Y n p = σ * requestReward (fun i ↦ i) n p) ∧
      IsAlgEnvSeq (fun _ _ ↦ ()) A Y (followTheGame Q σ) (Environment.bandit ν₀) (gameLaw Q) := by
  choose f hf hfe using exists_measurable_request (α := α) (fun i ↦ i)
  have hae : ∀ᵐ p ∂gameLaw Q, ∀ n, (f n p).1 = requestArm (fun i ↦ i) n p ∧
      σ * (f n p).2 = σ * requestReward (fun i ↦ i) n p := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hQ.ae_mem] with p hp n
    rw [hfe n p hp.2]
    exact ⟨rfl, rfl⟩
  have hA : ∀ n, Measurable fun p ↦ (f n p).1 := fun n ↦ (hf n).fst
  have hY : ∀ n, Measurable fun p ↦ σ * (f n p).2 := fun n ↦ (hf n).snd.const_mul σ
  refine ⟨fun n p ↦ (f n p).1, fun n p ↦ σ * (f n p).2, hae, ?_⟩
  -- the history of the run in terms of the requests
  let F : ∀ n, (Fin n → α × ℝ) → Hist Unit α ℝ n := fun n x i ↦ ((), (x i).1, σ * (x i).2)
  have hF : ∀ n, Measurable (F n) := fun n ↦ by fun_prop
  have hhist : ∀ᵐ p ∂gameLaw Q, ∀ n, history (fun _ _ ↦ ()) (fun n p ↦ (f n p).1)
      (fun n p ↦ σ * (f n p).2) n p = F n (requestHist (fun i ↦ i) n p) := by
    filter_upwards [hae] with p hp n
    funext i
    exact Prod.ext rfl (Prod.ext (hp i).1 (hp i).2)
  have hm := measurable_history (m𝓞 := inferInstance) (O := fun _ _ ↦ ())
    (fun _ ↦ measurable_const) hA hY
  refine ⟨fun _ ↦ measurable_const, hA, hY, fun n ↦ hasCondDistrib_unit (hm n).aemeasurable _ _,
    fun n ↦ ?_, fun n ↦ ?_⟩
  · have h0 : HasCondDistrib (requestArm (fun i ↦ i) n) (requestHist (fun i ↦ i) n)
        (((followTheGame Q σ).policy n).comap (fun x ↦ (F n x, ())) (by fun_prop)) (gameLaw Q) := by
      have : ((followTheGame Q σ).policy n).comap (fun x ↦ (F n x, ())) (by fun_prop) =
          requestKernel Q (fun i ↦ i) n := by
        ext x : 1
        change requestKernel Q (fun i ↦ i) n (fun i ↦ ((x i).1, σ * (x i).2 / σ)) = _
        simp only [mul_div_cancel_left₀ _ hσ.ne']
      rw [this]
      exact hasCondDistrib_of_condDistrib_ae_eq (aemeasurable_requestHist hQ _ n)
        (aemeasurable_requestArm hQ _ n) .rfl
    exact h0.comp_right.congr (hhist.mono fun p hp ↦ Prod.ext (hp n) rfl)
      (hae.mono fun p hp ↦ (hp n).1)
  · have h0 := (hasCondDistrib_requestReward hQ (M := fun i ↦ i) monotone_id n
      (κ := Kernel.const _ (gaussianReal 0 1)) fun x ↦ by simp).comp_left (measurable_const_mul σ)
    have h1 : HasCondDistrib (fun p ↦ σ * requestReward (fun i ↦ i) n p)
        (fun p ↦ (requestHist (fun i ↦ i) n p, requestArm (fun i ↦ i) n p,
          requestCounts (fun i ↦ i) p.1.2 n))
        ((ν₀.prodMkLeft (Hist Unit α ℝ n × Unit)).comap
          (fun x : (Fin n → α × ℝ) × α × (α → ℕ) ↦ ((F n x.1, ()), x.2.1)) (by fun_prop))
        (gameLaw Q) := by
      refine Eq.subst (motive := fun κ ↦ HasCondDistrib _ _ κ _) ?_ h0
      ext x : 1
      change _ = ν₀ x.2.1
      rw [hν₀, Kernel.map_apply _ (measurable_const_mul σ), Kernel.const_apply,
        gaussianReal_map_const_mul, mul_zero, mul_one, Real.toNNReal_of_nonneg (sq_nonneg σ)]
    refine h1.comp_right.congr ?_ (hae.mono fun p hp ↦ (hp n).2)
    filter_upwards [hhist, hae] with p hp hp'
    exact Prod.ext (Prod.ext (hp n) rfl) (hp' n).1

/-- **The regret of `Follow-the-game` in the anytime game** [INC-P017, proof of Theorem `thm:upper`,
Step 3]: the regret after `m + 1` rounds is an expectation under `Q`, with the likelihood ratio at
the time of the last request and the numbers of requests. -/
lemma ofReal_integral_regret_followTheGame (hQ : IsHalfLinePolicy α Q) {σ : ℝ} (hσ : 0 < σ)
    (μ : α → ℝ) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (hν : ∀ k, ν k = gaussianReal (μ k) (σ ^ 2).toNNReal) (m : ℕ) :
    ENNReal.ofReal (∫ ω, regret ν IT.action (m + 1) ω
        ∂(trajMeasure (followTheGame Q σ) (Environment.bandit ν))) =
      ∫⁻ ω, ENNReal.ofReal (likelihoodAt (fun k ↦ μ k / σ)
          (requestTime (fun i ↦ i) (requestCounts (fun i ↦ i) ω.2 m) ω.2) ω) *
        ENNReal.ofReal (∑ k, gap ν k * requestCounts (fun i ↦ i) ω.2 (m + 1) k) ∂Q := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  let ν₀ : Kernel α ℝ := Kernel.const α (gaussianReal 0 (σ ^ 2).toNNReal)
  obtain ⟨A, Y, hAY, hseq⟩ := exists_isAlgEnvSeq_request hQ hσ (ν₀ := ν₀) fun _ ↦ rfl
  let g : α → ℝ → ℝ≥0∞ := fun a y ↦
    ENNReal.ofReal (Real.exp ((μ a - 0) * (y - (0 + μ a) / 2) / (σ ^ 2).toNNReal))
  have hg : Measurable (Function.uncurry g) :=
    measurable_from_prod_countable_right fun a ↦ by
      change Measurable (g a)
      fun_prop
  have hlaw := (IT.isAlgEnvSeq_trajMeasure (followTheGame Q σ)
    (Environment.bandit ν)).hasLaw_history_withDensity_bandit hseq hg (fun a ↦ by
      rw [hν, ← LMLExplore.withDensity_ofReal_exp_gaussianReal 0 (μ a) hv]
      rfl) (m + 1)
  have hF : Measurable fun x : Hist Unit α ℝ (m + 1) ↦
      ENNReal.ofReal (∑ i, gap ν (x i).action) :=
    (Finset.measurable_sum _ fun i _ ↦ (measurable_of_finite (gap ν)).comp
      (by fun_prop)).ennreal_ofReal
  have hD : Measurable fun x : Hist Unit α ℝ (m + 1) ↦ ∏ i, g (x i).action (x i).feedback :=
    Finset.measurable_prod _ fun i _ ↦ hg.comp (by fun_prop :
      Measurable fun x : Hist Unit α ℝ (m + 1) ↦ ((x i).action, (x i).feedback))
  rw [Incognita.StochasticBandits.ofReal_integral_regret_eq_lintegral]
  refine (hlaw.lintegral_comp hF.aemeasurable).trans ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hF,
    lintegral_map (hD.mul hF) (hseq.measurable_history _),
    ← lintegral_exp_extendedArm hQ (M := fun i ↦ i) monotone_id m (fun k ↦ μ k / σ)
      fun c ↦ ENNReal.ofReal (∑ k, gap ν k * c k)]
  refine lintegral_congr_ae ?_
  filter_upwards [hAY, ae_extendedArm_clock hQ, Measure.quasiMeasurePreserving_fst.ae hQ.ae_mem]
    with p hp hX hτ
  have hY0 : ∀ k, extendedArm p k 0 = 0 := fun k ↦ by
    have := hX k 0
    simpa [hτ.1, hτ.2.2.1] using this
  simp only [Pi.mul_apply, history, g]
  congr 1
  · -- the likelihood ratios of the rewards telescope
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
    congr 2
    have h := Incognita.P001.sum_range_lengths_eq (requestArm fun i ↦ i) p
      (fun k j ↦ μ k / σ * extendedArm p k j - (μ k / σ) ^ 2 * j / 2) (by simp [hY0]) (m + 1)
    simp only [← requestCounts_eq_pullCount] at h
    rw [← h, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (μ (A i p) - 0) * (Y i p - (0 + μ (A i p)) / 2) / _ = _
    rw [(hp i).1, (hp i).2, requestReward, requestArm, Real.coe_toNNReal _ (sq_nonneg σ)]
    push_cast
    field_simp
    ring
  · have h := Incognita.P001.sum_range_lengths_eq (requestArm fun i ↦ i) p
      (fun k j ↦ gap ν k * j) (by simp) (m + 1)
    simp only [← requestCounts_eq_pullCount, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      add_sub_cancel_left] at h
    rw [← h, ← Fin.sum_univ_eq_sum_range]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ congrArg _ (hp i).1)

/-- **The regret of `Follow-the-game` for every policy of the game** [INC-P017, proof of Theorem
`thm:upper`, Step 4]: for every `Q ∈ 𝒲_∞`, minimiser or not, the regret of `Follow-the-game` for
`(Q, σ)` after `m + 1` rounds, on the arms `𝒩(μ_k, σ²)`, is at most `σ r_m(Q, μ / σ) + ∑_k Δ_k`. -/
lemma ofReal_integral_regret_followTheGame_le (hQ : IsHalfLinePolicy α Q) {σ : ℝ} (hσ : 0 < σ)
    (μ : α → ℝ) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (hν : ∀ k, ν k = gaussianReal (μ k) (σ ^ 2).toNNReal) (m : ℕ) :
    ENNReal.ofReal (∫ ω, regret ν IT.action (m + 1) ω
        ∂(trajMeasure (followTheGame Q σ) (Environment.bandit ν))) ≤
      ENNReal.ofReal σ * riskAt Q (fun k ↦ μ k / σ) (m : ℝ≥0) + ENNReal.ofReal (∑ k, gap ν k) := by
  have hclk : ∀ᵐ ω ∂Q, ω.2 ∈ halfLineAllocations α := hQ.ae_mem.mono fun _ h ↦ h.2
  have hθ := isStoppingTime_requestTime hclk (M := fun i ↦ i) monotone_id m
  have hθm : ∀ᵐ ω ∂Q,
      requestTime (fun i ↦ i) (requestCounts (fun i ↦ i) ω.2 m) ω.2 ≤ (m : ℝ≥0) := by
    filter_upwards [hclk] with ω hω
    have h := requestTime_le_sum hω (fun i ↦ i) (requestCounts (fun i ↦ i) ω.2 m)
    rw [← Nat.cast_sum, sum_requestCounts] at h
    exact_mod_cast h
  have hgap : ∀ k, 0 ≤ gap ν k := fun k ↦ gap_nonneg
  let h : α → ℝ := fun k ↦ μ k / σ
  have hgapσ : ∀ k, gap ν k = σ * ((⨆ i, h i) - h k) := fun k ↦ by
    have h1 : ∀ i, (ν i)[id] = μ i := fun i ↦ by rw [hν]; exact integral_id_gaussianReal
    simp only [gap, h, h1, mul_sub, Real.mul_iSup_of_nonneg hσ.le, mul_div_cancel₀ _ hσ.ne']
  -- optional sampling
  refine ((ofReal_integral_regret_followTheGame hQ hσ μ ν hν m).trans
    (lintegral_likelihoodAt_stopped hQ _ hθ hθm ((measurable_of_countable fun c : α → ℕ ↦
      ENNReal.ofReal (∑ k, gap ν k * c k)).comp
        (measurable_requestCounts_succ hclk (M := fun i ↦ i) monotone_id m)))).trans_le ?_
  -- the numbers of pulls
  have hle : ∀ᵐ ω ∂Q, ENNReal.ofReal (likelihoodAt h (m : ℝ≥0) ω) *
      ENNReal.ofReal (∑ k, gap ν k * requestCounts (fun i ↦ i) ω.2 (m + 1) k) ≤
        ENNReal.ofReal σ * ENNReal.ofReal (likelihoodAt h (m : ℝ≥0) ω * lossAt h (m : ℝ≥0) ω) +
          ENNReal.ofReal (∑ k, gap ν k) * ENNReal.ofReal (likelihoodAt h (m : ℝ≥0) ω) := by
    filter_upwards [hclk, hθm] with ω hω hωm
    have hl : 0 ≤ likelihoodAt h (m : ℝ≥0) ω := (Real.exp_pos _).le
    have hcount : ∀ k, (requestCounts (fun i ↦ i) ω.2 (m + 1) k : ℝ) ≤ ω.2 m k + 1 := fun k ↦ by
      rcases h : requestCounts (fun i ↦ i) ω.2 (m + 1) k with _ | i
      · have := clock_nonneg hω m k
        push_cast
        linarith
      · push_cast
        exact add_le_add_left ((level_le_clock_requestTime hω (M := fun i ↦ i) monotone_id h).trans
          (hω.1 k hωm)) 1
    have hloss : σ * lossAt h (m : ℝ≥0) ω = ∑ k, gap ν k * ω.2 m k := by
      simp only [lossAt, Finset.mul_sum, hgapσ, mul_assoc]
    rw [← ENNReal.ofReal_mul hl, ← ENNReal.ofReal_mul hσ.le, ← ENNReal.ofReal_mul
      (Finset.sum_nonneg fun k _ ↦ hgap k)]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hcount k) (hgap k)) hl).trans_eq ?_
    simp only [mul_add, mul_one, Finset.sum_add_distrib, ← hloss]
    ring
  refine (lintegral_mono_ae hle).trans ?_
  rw [lintegral_add_right _ ((measurable_ofReal_likelihoodAt' h _).const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_likelihoodAt_halfLine hQ, mul_one]
  rfl

end Game

/-- [INC-P017, Theorem `thm:upper`] Let `K ≥ 2` and `σ > 0`, and let `Q ∈ 𝒲_∞` attain the minimum
that defines `W_K`. For all `μ ∈ ℝ^K` and every `n ≥ 1`, the anytime policy `Follow-the-game` for
`(Q, σ)` satisfies `R_n(π, ν) ≤ σ W_K √(n - 1) + ∑_k Δ_k` on the instance `ν = (𝒩(μ_k, σ²))_k`. -/
theorem upper_gaussian
    {α : Type*} [Fintype α] [Nontrivial α] [LinearOrder α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.OmegaHalfLine α)}
    [MeasureTheory.IsProbabilityMeasure Q]
    (hQ : Incognita.StochasticBandits.LimitGame.IsHalfLinePolicy α Q)
    (hmin : ⨆ (t : NNReal) (_ : 0 < t), ⨆ h : α → ℝ,
        Incognita.StochasticBandits.LimitGame.riskAt Q h t / ENNReal.ofReal (Real.sqrt t) =
      Incognita.StochasticBandits.LimitGame.anytimeValue α)
    {σ : ℝ} (hσ : 0 < σ) (μ : α → ℝ) (ν : ProbabilityTheory.Kernel α ℝ)
    [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ∀ k, ν k = ProbabilityTheory.gaussianReal (μ k) (σ ^ 2).toNNReal)
    {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal (∫ ω, Bandits.regret ν Learning.IT.action n ω
        ∂(Learning.trajMeasure (Incognita.StochasticBandits.LimitGame.followTheGame Q σ)
          (Learning.Environment.bandit ν))) ≤
      ENNReal.ofReal σ * Incognita.StochasticBandits.LimitGame.anytimeValue α *
          ENNReal.ofReal (Real.sqrt ((n : ℝ) - 1)) +
        ENNReal.ofReal (∑ k, Bandits.gap ν k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine (ofReal_integral_regret_followTheGame_le hQ hσ μ ν hν m).trans ?_
  rw [mul_assoc]
  gcongr
  have hsq : √(((m + 1 : ℕ) : ℝ) - 1) = √((m : ℝ≥0) : ℝ) := by simp
  rw [hsq]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine (le_of_eq ?_).trans zero_le
    refine lintegral_eq_zero_of_ae_eq_zero (hQ.ae_mem.mono fun ω hω ↦ ?_)
    simp [lossAt, hω.2.2.1]
  · have hm' : (0 : ℝ≥0) < m := by exact_mod_cast hm
    have hs : ENNReal.ofReal √((m : ℝ≥0) : ℝ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (NNReal.coe_pos.2 hm'))).ne'
    rw [← ENNReal.div_le_iff hs ENNReal.ofReal_ne_top, ← hmin]
    exact le_iSup₂_of_le (m : ℝ≥0) hm' (le_iSup (fun h : α → ℝ ↦
      riskAt Q h (m : ℝ≥0) / ENNReal.ofReal √((m : ℝ≥0) : ℝ)) _)

end Incognita.P017
