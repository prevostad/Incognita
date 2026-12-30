/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ExplorationLaw
import Incognita.P016.StackChangeOfMeasure
import Incognita.P018.ModelContinuity

/-! # P018, `lem:risk`: bad events are cheap

The bounds of the file `ExplorationLaw`, for fixed prior data, are integrated over the prior data,
which are independent of the stacks of the arms.

## Main statements

* `measurePreserving_drop_randomisation`: the learner ignores the randomisation of the stack model.
* `bad_events` [INC-P018, lem:risk]: all the claims but the last. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P018

/-- Without the randomisation, the stack model is the product of the law of the prior data and of
the law of the stacks. -/
lemma measurePreserving_drop_randomisation {𝒵 𝒱 α : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒱]
    [MeasurableSpace α] (P : Measure 𝒵) [IsProbabilityMeasure P] (Q : Measure 𝒱)
    [IsProbabilityMeasure Q] (ν : Kernel α ℝ) [IsMarkovKernel ν] :
    MeasurePreserving (fun x : 𝒵 × 𝒱 × (α → ℕ → ℝ) ↦ (x.1, x.2.2)) (priorStackMeasure P Q ν)
      (P.prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k)) :=
  (MeasurePreserving.id P).prod measurePreserving_snd

/-- [INC-P018, proof of Lemma `lem:risk`, Step 3] The bound on `E[R 1_F]`: `R` is at most `A`
outside the event `f`, except on `E`, where it is at most `A + t` with `t ℙ(E) ≤ 1`; it costs at
most `(A + B) ℙ(f)` on `f`; and `F` contains `f`. -/
lemma setIntegral_le_of_bad_events {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {R : Ω → ℝ} (hR : Measurable R) (hR0 : ∀ x, 0 ≤ R x) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) {t : ℝ≥0∞} {E F f : Set Ω} (hF : MeasurableSet F)
    (hf : MeasurableSet f) (hfF : ∀ᵐ x ∂μ, x ∈ f → x ∈ F) (hE : t * μ E ≤ 1)
    (hout : ∀ x ∉ f, ENNReal.ofReal (R x) ≤ ENNReal.ofReal A + E.indicator (fun _ ↦ t) x)
    (hin : ∫⁻ x in f, ENNReal.ofReal (R x) ∂μ ≤ ENNReal.ofReal (A + B) * μ f) :
    ∫ x in F, R x ∂μ ≤ (A + B) * μ.real F + 1 := by
  have h2 : ∫⁻ x in F \ f, ENNReal.ofReal (R x) ∂μ ≤ ENNReal.ofReal A * μ (F \ f) + 1 := by
    refine (setLIntegral_mono' (hF.diff hf) fun x hx ↦ hout x hx.2).trans ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const]
    gcongr
    exact (setLIntegral_le_lintegral _ _).trans ((lintegral_indicator_const_le _ _).trans hE)
  have h3 : μ (F \ f) + μ f = μ F := by
    rw [← measure_sdiff_add_inter F hf]
    congr 1
    refine measure_congr ?_
    filter_upwards [hfF] with x hx
    exact ⟨fun h ↦ ⟨hx h, h⟩, fun h ↦ h.2⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hR0) hR.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul (by positivity),
    ofReal_measureReal, ENNReal.ofReal_one]
  calc ∫⁻ x in F, ENNReal.ofReal (R x) ∂μ
      ≤ ∫⁻ x in (F \ f) ∪ f, ENNReal.ofReal (R x) ∂μ :=
        lintegral_mono_set (by rw [Set.sdiff_union_self]; exact Set.subset_union_left)
    _ ≤ ∫⁻ x in F \ f, ENNReal.ofReal (R x) ∂μ + ∫⁻ x in f, ENNReal.ofReal (R x) ∂μ :=
        lintegral_union_le _ _ _
    _ ≤ (ENNReal.ofReal A * μ (F \ f) + 1) + ENNReal.ofReal (A + B) * μ f := add_le_add h2 hin
    _ ≤ (ENNReal.ofReal (A + B) * μ (F \ f) + 1) + ENNReal.ofReal (A + B) * μ f := by
        gcongr; linarith
    _ = ENNReal.ofReal (A + B) * μ F + 1 := by rw [← h3]; ring

section Run

variable {Θ α ι : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSpace ι]
  {M : StructuredModel Θ α ι}

/-- The regret is at most the number of rounds. -/
lemma onlineRegret_le_natCast (θ : Θ) {T : ℕ} (h : Fin T → α × ℝ) :
    onlineRegret (M.target θ) h ≤ T := by
  rw [onlineRegret_eq_sum_gap]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ ?_).trans (by simp)
  simpa using gap_le_of_mem_Icc (a := (h i).1) (mean_mem_Icc (M.target_mem θ))

variable [Nonempty Θ] [Nonempty α] (e : Fin (Fintype.card α) ≃ α) {S : Schedule α} (g : ℝ) {T : ℕ}

/-- A run that does not fall back on UCB1 has a regret of at most `K m_T`, unless it commits to a
suboptimal arm. -/
lemma onlineRegret_ptcHist_le_of_not_fallsBack (hκ : M.divergenceBound ≠ ∞) (hT : S.start ≤ T)
    (γ : Θ → EReal) (X : α → ℕ → ℝ) (θ : Θ) (hf : ¬ M.PTCFallsBack e S g T γ X)
    (hc : ¬ ∃ k, 0 < gap (M.target θ) k ∧ M.PTCCommits e S g T γ X k) :
    onlineRegret (M.target θ) (M.ptcHist e S g T γ X) ≤ Fintype.card α * S.maxPulls T := by
  obtain ⟨i, hi, hlt⟩ := exists_ptcState_end (M := M) e g γ X hκ hT
  rcases hphase : (M.ptcState e S g T γ X i).phase with _ | k | _
  · exact (hi hphase).elim
  · have hgap : gap (M.target θ) k = 0 := by
      by_contra h
      exact hc ⟨k, lt_of_le_of_ne gap_nonneg (Ne.symm h), i, hphase⟩
    refine (onlineRegret_ptcHist_le e g γ X hT hlt hphase hgap).trans ?_
    refine (Finset.sum_le_sum fun a _ ↦ mul_le_of_le_one_left (Nat.cast_nonneg _) ?_).trans
      (by exact_mod_cast (sum_counts_le (M := M) e g γ X hT i).1)
    simpa using gap_le_of_mem_Icc (a := a) (mean_mem_Icc (M.target_mem θ))
  · exact (hf ⟨i, hphase⟩).elim

section PriorData

variable {𝒵 : Type*} [MeasurableSpace 𝒵] {P : Θ → Measure 𝒵} {G : 𝒵 → Θ → EReal}

/-- The events "the exploration ends in a phase of the set `W`" are measurable. -/
lemma measurableSet_exists_phase (hG : IsPriorEvidence P G) (W : Set (PTCPhase α)) :
    MeasurableSet {x : 𝒵 × (α → ℕ → ℝ) | ∃ i, (M.ptcState e S g T (G x.1) x.2 i).phase ∈ W} := by
  simp only [Set.ofPred_exists]
  refine .iUnion fun i ↦ ?_
  have h := M.measurable_ptcState e S g T (γ := fun x : 𝒵 × (α → ℕ → ℝ) ↦ G x.1) (X := fun x ↦ x.2)
    (fun ϑ ↦ (hG.measurable ϑ).comp measurable_fst) (fun k i ↦ by fun_prop)
    (hG.finite_or_countable.imp_right fun ⟨f, G', hf, h⟩ ↦
      ⟨fun x ↦ f x.1, G', hf.comp measurable_fst, fun x ↦ h x.1⟩) i
  exact h (.of_discrete (s := {t : PTCState α | t.phase ∈ W}))

/-- The history of the learner is measurable in the prior data and in the stacks. -/
lemma measurable_ptcHist [MeasurableSingletonClass α] (hG : IsPriorEvidence P G) :
    Measurable fun x : 𝒵 × (α → ℕ → ℝ) ↦ M.ptcHist e S g T (G x.1) x.2 := by
  let f : (n : ℕ) → 𝒵 × Unit × (Fin n → α × ℝ) → α := fun n y ↦ M.ptcArm e S g T (G y.1) y.2.2
  have h1 : ∀ n, Measurable (f n) := fun n ↦ by
    have h0 : Measurable fun y : 𝒵 × Unit × (Fin n → α × ℝ) ↦ (y.1, y.2.2) := by fun_prop
    have h := (M.measurable_ptcArm e S g T hG n).comp h0
    exact h
  have h2 : Measurable fun x : 𝒵 × (α → ℕ → ℝ) ↦ (x.1, (), x.2) := by fun_prop
  have h3 := (P016.measurable_priorStackHist h1 T).comp h2
  exact h3

/-- [INC-P018, proof of Lemma `lem:risk`, Step 2] The learner commits to a suboptimal arm with
probability at most `1 / T`. -/
lemma mul_prod_wrong_commitment_le (hκ : M.divergenceBound ≠ ∞) (hT : S.start ≤ T)
    (hG : IsPriorEvidence P G) (θ : Θ)
    (hgθ : ∀ k, 0 < gap (M.target θ) k → g ≤ gap (M.target θ) k) :
    (T : ℝ≥0∞) * ((P θ).prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦
      M.target θ k)) {x | ∃ k, 0 < gap (M.target θ) k ∧ M.PTCCommits e S g T (G x.1) x.2 k} ≤
        1 := by
  have hm : MeasurableSet {x : 𝒵 × (α → ℕ → ℝ) |
      ∃ k, 0 < gap (M.target θ) k ∧ M.PTCCommits e S g T (G x.1) x.2 k} := by
    convert measurableSet_exists_phase (M := M) e (S := S) g (T := T) hG
      {p | ∃ k, 0 < gap (M.target θ) k ∧ p = .commit k} using 1
    ext x
    exact ⟨fun ⟨k, hk, i, hi⟩ ↦ ⟨i, k, hk, hi⟩, fun ⟨i, k, hk, hi⟩ ↦ ⟨k, hk, i, hi⟩⟩
  rw [Measure.prod_apply hm, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top T)]
  exact (lintegral_mono fun z ↦ mul_measure_wrong_commitment_le e g (G z) hκ hT θ hgθ).trans
    (hG.lintegral_exp_le θ)

/-- [INC-P018, proof of Lemma `lem:risk`, Step 3] The regret on the event that the learner plays
UCB1. -/
lemma setLIntegral_prod_fallback_le [DecidableEq α] [MeasurableSingletonClass α]
    (hκ : M.divergenceBound ≠ ∞) (hT : S.start ≤ T) (hG : IsPriorEvidence P G) (θ : Θ) {B : ℝ}
    (hB : 0 ≤ B) (hucb : ∀ n, 1 ≤ n → n ≤ T → ∫ ω, regret (M.target θ) IT.action n ω
      ∂(trajMeasure (BatchedBandits.ucbAlg e) (Environment.bandit (M.target θ))) ≤ B)
    {W : Measure (𝒵 × (α → ℕ → ℝ))} (hW : W = (P θ).prod
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)) :
    MeasurableSet {x : 𝒵 × (α → ℕ → ℝ) | M.PTCFallsBack e S g T (G x.1) x.2} ∧
    ∫⁻ x in {x | M.PTCFallsBack e S g T (G x.1) x.2},
        ENNReal.ofReal (onlineRegret (M.target θ) (M.ptcHist e S g T (G x.1) x.2)) ∂W ≤
      ENNReal.ofReal (Fintype.card α * S.maxPulls T + B) *
        W {x | M.PTCFallsBack e S g T (G x.1) x.2} := by
  subst hW
  have hm : MeasurableSet {x : 𝒵 × (α → ℕ → ℝ) | M.PTCFallsBack e S g T (G x.1) x.2} :=
    measurableSet_exists_phase (M := M) e (S := S) g (T := T) hG {p | p = .fallback}
  have hR : Measurable fun x : 𝒵 × (α → ℕ → ℝ) ↦
      ENNReal.ofReal (onlineRegret (M.target θ) (M.ptcHist e S g T (G x.1) x.2)) :=
    ((measurable_onlineRegret _ _).comp (measurable_ptcHist e g hG)).ennreal_ofReal
  refine ⟨hm, ?_⟩
  rw [← lintegral_indicator hm, lintegral_prod _ (hR.indicator hm).aemeasurable,
    Measure.prod_apply hm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z ↦ ?_
  refine (le_of_eq ?_).trans (setLIntegral_fallback_le e g (G z) hκ hT θ hB hucb)
  have hmz : MeasurableSet {X : α → ℕ → ℝ | M.PTCFallsBack e S g T (G z) X} :=
    measurable_prodMk_left hm
  rw [← lintegral_indicator hmz]
  rfl

end PriorData

end Run

/-- [INC-P018, Lemma `lem:risk`, all the claims but the last] Let `θ ∈ Θ` and `T ≥ T_0`. Consider
`Plan-Test-Commit` with any schedule and any prior evidence, and let `g_T` be at most the smallest
positive gap `Δ_k(θ)`, if there is one. Then the exploration ends almost surely after at most
`K m_T` rounds, the learner commits to a suboptimal arm with probability at most `1 / T`, and, for
every event `F` that contains, up to a null set, the event that it plays UCB1,
`E_θ[R_T 1_F] ≤ (K m_T + C_θ log T) ℙ_θ(F) + 1`, where `C_θ` is the constant of `lem:ucb`.

The exploration ends at every point. That `g_T ∈ [0, 1]` is not used, nor (G2). -/
@[nolint unusedArguments]
theorem bad_events {Θ α ι 𝒵 𝒱 : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
    [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Finite ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace 𝒵] [MeasurableSpace 𝒱]
    (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι} (hM : M.HasContinuousDivergences)
    (S : Schedule α) (e : Fin (Fintype.card α) ≃ α) {T : ℕ} (hT : S.start ≤ T)
    {P : Θ → Measure 𝒵} [∀ ϑ, IsProbabilityMeasure (P ϑ)] {G : 𝒵 → Θ → EReal}
    (hG : IsPriorEvidence P G) (Q : Measure 𝒱) [IsProbabilityMeasure Q] (θ : Θ) {g : ℝ}
    (_hg : g ∈ Set.Icc (0 : ℝ) 1) (hgθ : ∀ k, 0 < gap (M.target θ) k → g ≤ gap (M.target θ) k) :
    (∀ᵐ x ∂(priorStackMeasure (P θ) Q (M.target θ)), ∃ i,
      (M.ptcState e S g T (G x.1) x.2.2 i).phase ≠ .explore ∧
        ∑ k, (M.ptcState e S g T (G x.1) x.2.2 i).counts k ≤ Fintype.card α * S.maxPulls T) ∧
    priorStackMeasure (P θ) Q (M.target θ)
      {x | ∃ k, 0 < gap (M.target θ) k ∧ M.PTCCommits e S g T (G x.1) x.2.2 k} ≤ (T : ℝ≥0∞)⁻¹ ∧
    ∀ C : ℝ, (∀ (e' : Fin (Fintype.card α) ≃ α) (T' n : ℕ), 3 ≤ T' → 1 ≤ n → n ≤ T' →
        ∫ ω, regret (M.target θ) IT.action n ω
          ∂(trajMeasure (BatchedBandits.ucbAlg e') (Environment.bandit (M.target θ))) ≤
            C * Real.log T') →
      ∀ F : Set (𝒵 × 𝒱 × (α → ℕ → ℝ)), MeasurableSet F →
        (∀ᵐ x ∂(priorStackMeasure (P θ) Q (M.target θ)),
          M.PTCFallsBack e S g T (G x.1) x.2.2 → x ∈ F) →
        ∫ x in F, onlineRegret (M.target θ) (M.ptcHist e S g T (G x.1) x.2.2)
            ∂(priorStackMeasure (P θ) Q (M.target θ)) ≤
          (Fintype.card α * S.maxPulls T + C * Real.log T) *
            (priorStackMeasure (P θ) Q (M.target θ)).real F + 1 := by
  have hκ := (model_continuous hK hM).2.2.2.2.2.2
  have hdrop := measurePreserving_drop_randomisation (P θ) Q (M.target θ)
  set Pr := priorStackMeasure (P θ) Q (M.target θ) with hPr
  set W := (P θ).prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)
    with hW
  have hT3 : 3 ≤ T := S.three_le_start.trans hT
  have hwrong := mul_prod_wrong_commitment_le e g hκ hT hG θ hgθ
  set E := {x : 𝒵 × 𝒱 × (α → ℕ → ℝ) |
    ∃ k, 0 < gap (M.target θ) k ∧ M.PTCCommits e S g T (G x.1) x.2.2 k} with hE
  have hEle : (T : ℝ≥0∞) * Pr E ≤ 1 :=
    (mul_le_mul_right (hdrop.measure_preimage_le _) _).trans hwrong
  refine ⟨ae_of_all _ fun x ↦ ?_, ?_, fun C hC F hF hFf ↦ ?_⟩
  · obtain ⟨i, hi, -⟩ := exists_ptcState_end (M := M) e g (G x.1) x.2.2 hκ hT
    exact ⟨i, hi, (sum_counts_le (M := M) e g (G x.1) x.2.2 hT i).1⟩
  · rw [ENNReal.le_inv_iff_mul_le, mul_comm]
    exact hEle
  have hB0 : 0 ≤ C * Real.log T := le_trans (integral_nonneg fun _ ↦ regret_nonneg)
    (hC e T 1 hT3 le_rfl (by omega))
  obtain ⟨hfm, hfb⟩ := setLIntegral_prod_fallback_le e g hκ hT hG θ hB0
    (fun n h1 hn ↦ hC e T n hT3 h1 hn) hW
  have hR : Measurable fun x : 𝒵 × (α → ℕ → ℝ) ↦
      onlineRegret (M.target θ) (M.ptcHist e S g T (G x.1) x.2) :=
    (measurable_onlineRegret _ _).comp (measurable_ptcHist e g hG)
  refine setIntegral_le_of_bad_events (hR.comp hdrop.measurable) (fun x ↦ onlineRegret_nonneg _ _)
    (by positivity) hB0 hF (hdrop.measurable hfm) hFf hEle (fun x hx ↦ ?_) ?_
  · by_cases hxE : x ∈ E
    · rw [Set.indicator_of_mem hxE, ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_le_ofReal (onlineRegret_le_natCast θ _)).trans le_add_self
    · exact (ENNReal.ofReal_le_ofReal (onlineRegret_ptcHist_le_of_not_fallsBack e g hκ hT _ _ θ
        hx hxE)).trans le_self_add
  · refine le_trans (le_of_eq ?_) (hfb.trans (le_of_eq ?_))
    · exact hdrop.setLIntegral_comp_preimage hfm hR.ennreal_ofReal
    · rw [← hdrop.measure_preimage hfm.nullMeasurableSet]

end Incognita.P018
