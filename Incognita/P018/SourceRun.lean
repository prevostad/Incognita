/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.Consistent
public import Incognita.P018.Evidence

/-! # P018: `Plan-Test-Commit` with source data, on the source space and the stacks

The good event of [INC-P018, def:good] is a condition on the source stacks and on the stacks of the
arms. The game of the learner with source data, and `lem:risk`, are written on the product of the
source space and of the stacks of the arms.

## Main statements

* `isPriorEvidence_sourceData`: the evidence of the source data, on the source space.
* `priorGame_sourcePlanTestCommit`: the game of the learner.
* `setIntegral_ptcRegret_le`: `lem:risk` without the randomisation, for any prior data;
  `setIntegral_sourceRegret_le`: the case of source data. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Bandits Filter Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P018

/-- A prior evidence read through a function `f` of a larger variable is a prior evidence. -/
lemma isPriorEvidence_comp {Θ 𝒵 𝒲 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    {P : Θ → Measure 𝒵} {G : 𝒵 → Θ → EReal} (hG : IsPriorEvidence P G) {f : 𝒲 → 𝒵}
    (hf : Measurable f) {P' : Θ → Measure 𝒲} (hP : ∀ ϑ, (P' ϑ).map f = P ϑ) :
    IsPriorEvidence P' fun w ↦ G (f w) where
  measurable ϑ := (hG.measurable ϑ).comp hf
  lintegral_exp_le ϑ := by
    rw [← lintegral_map (f := fun z ↦ EReal.exp (G z ϑ)) (hG.measurable ϑ).ereal_exp hf, hP]
    exact hG.lintegral_exp_le ϑ
  iInf_ne_bot w := hG.iInf_ne_bot (f w)
  finite_or_countable := hG.finite_or_countable.imp_right fun ⟨φ, γ, hφ, h⟩ ↦
    ⟨fun w ↦ φ (f w), γ, hφ.comp hf, fun w ↦ h (f w)⟩

/-- A run that commits to an arm does not play UCB1. -/
lemma not_ptcFallsBack_of_ptcCommits {Θ α ι : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSpace ι] {M : StructuredModel Θ α ι} [Nonempty Θ] [Nonempty α]
    {e : Fin (Fintype.card α) ≃ α} {S : Schedule α} {g : ℝ} {T : ℕ} {γ : Θ → EReal}
    {X : α → ℕ → ℝ} {k : α} (h : M.PTCCommits e S g T γ X k) : ¬ M.PTCFallsBack e S g T γ X := by
  obtain ⟨i, hi⟩ := h
  rintro ⟨j, hj⟩
  rcases le_total i j with hij | hij
  · rw [ptcState_eq_of_end e S g T γ X (by simp [hi]) hij, hi] at hj
    cases hj
  · rw [ptcState_eq_of_end e S g T γ X (by simp [hj]) hij, hj] at hi
    cases hi

/-- [INC-P018, Lemma `lem:risk`] on the product of the prior data and of the stacks. -/
lemma setIntegral_ptcRegret_le {Θ α ι 𝒵 : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace 𝒵]
    (hK : 2 ≤ Fintype.card α) {M : StructuredModel Θ α ι} (hM : M.HasContinuousDivergences)
    {S : Schedule α} (e : Fin (Fintype.card α) ≃ α) {T : ℕ} (hT : S.start ≤ T)
    {P : Θ → Measure 𝒵} [∀ ϑ, IsProbabilityMeasure (P ϑ)] {G : 𝒵 → Θ → EReal}
    (hG : IsPriorEvidence P G) {θ : Θ} {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hgθ : ∀ k, 0 < gap (M.target θ) k → g ≤ gap (M.target θ) k) {C : ℝ}
    (hC : ∀ (e' : Fin (Fintype.card α) ≃ α) (T' n : ℕ), 3 ≤ T' → 1 ≤ n → n ≤ T' →
        ∫ ω, regret (M.target θ) IT.action n ω
          ∂(trajMeasure (BatchedBandits.ucbAlg e') (Environment.bandit (M.target θ))) ≤
            C * Real.log T')
    {W : Measure (𝒵 × (α → ℕ → ℝ))} (hW : W = (P θ).prod
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k))
    {F : Set (𝒵 × (α → ℕ → ℝ))} (hF : MeasurableSet F)
    (hUF : ∀ x, M.PTCFallsBack e S g T (G x.1) x.2 → x ∈ F) :
    ∫ x in F, onlineRegret (M.target θ) (M.ptcHist e S g T (G x.1) x.2) ∂W ≤
      (Fintype.card α * S.maxPulls T + C * Real.log T) * W.real F + 1 := by
  subst hW
  have hdrop := measurePreserving_drop_randomisation (P θ) (Measure.dirac ()) (M.target θ)
  have hR : Measurable fun x : 𝒵 × (α → ℕ → ℝ) ↦
      onlineRegret (M.target θ) (M.ptcHist e S g T (G x.1) x.2) :=
    (measurable_onlineRegret _ _).comp (measurable_ptcHist e g hG)
  have h := (bad_events hK hM S e hT hG (Measure.dirac ()) θ hg hgθ).2.2 C hC _
    (hdrop.measurable hF) (ae_of_all _ fun x hx ↦ hUF (x.1, x.2.2) hx)
  rw [measureReal_def, hdrop.measure_preimage hF.nullMeasurableSet, ← measureReal_def] at h
  refine Eq.trans_le ?_ h
  rw [← hdrop.map_eq, setIntegral_map hF hR.aestronglyMeasurable hdrop.measurable.aemeasurable]

section Source

variable {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype α]
  [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {M : StructuredModel Θ α ι} {S : Schedule α}
  {ρ : ℕ → SourceSpace ι → ι → ℕ}

omit [Nonempty Θ] in
/-- The evidence of the source data, on the source space. -/
lemma isPriorEvidence_sourceData (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hρ : IsSourceStrategy ρ) {T : ℕ} (hT : S.start ≤ T) :
    IsPriorEvidence (fun ϑ ↦ sourceMeasure (M.source ϑ))
      fun ω ↦ M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (ρ T) ω) :=
  isPriorEvidence_comp (source_prior_evidence hK hM hρ S hT)
    (measurable_sourceData (hρ T).measurable) fun _ ↦ rfl

/-- **The game of `Plan-Test-Commit` with source data**, on the source space and the stacks. -/
lemma priorGame_sourcePlanTestCommit (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hρ : IsSourceStrategy ρ) (e : Fin (Fintype.card α) ≃ α) (g : ℕ → ℝ) {T : ℕ}
    (hT : S.start ≤ T) (θ : Θ) :
    priorGame (M.sourcePrior ρ T θ) (M.target θ) (M.sourcePlanTestCommit e S g T) T =
      ((sourceMeasure (M.source θ)).prod
        (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k)).map
        fun x ↦ (sourceData (ρ T) x.1, M.ptcHist e S (g T) T
          (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (ρ T) x.1)) x.2) := by
  have hG := source_prior_evidence hK hM hρ S hT
  have hD := measurable_sourceData (hρ T).measurable
  have h := priorGame_planTestCommit (M := M) e g (S := S) (𝒵 := fun _ ↦ Source ι)
    (G := fun T ↦ M.sourceEvidence (S.level T) (S.maxPulls T)) (P := M.sourcePrior ρ T) hG θ
  refine h.trans ?_
  rw [StructuredModel.sourcePrior, sourceLaw,
    ← Measure.map_id (μ := Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k),
    Measure.map_prod_map _ _ hD measurable_id, Measure.map_id,
    Measure.map_map (measurable_fst.prodMk (measurable_ptcHist e (g T) hG))
      (hD.prodMap measurable_id)]
  rfl

/-- The source data and the history of the learner are measurable on the source space and the
stacks. -/
lemma measurable_sourceRun (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hρ : IsSourceStrategy ρ) (e : Fin (Fintype.card α) ≃ α) (g : ℝ) {T : ℕ} (hT : S.start ≤ T) :
    Measurable fun x : SourceSpace ι × (α → ℕ → ℝ) ↦ (sourceData (ρ T) x.1,
      M.ptcHist e S g T
        (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (ρ T) x.1)) x.2) := by
  have hH := measurable_ptcHist (M := M) e (S := S) g (T := T)
    (isPriorEvidence_sourceData hK hM hρ hT)
  exact ((measurable_sourceData (hρ T).measurable).comp measurable_fst).prodMk hH

/-- The regret of the learner is measurable on the source space and the stacks. -/
lemma measurable_sourceRegret (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hρ : IsSourceStrategy ρ) (e : Fin (Fintype.card α) ≃ α) (g : ℝ) {T : ℕ} (hT : S.start ≤ T)
    (θ : Θ) : Measurable fun x : SourceSpace ι × (α → ℕ → ℝ) ↦ onlineRegret (M.target θ)
      (M.ptcHist e S g T
        (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (ρ T) x.1)) x.2) := by
  have hH := (measurable_sourceRun (S := S) hK hM hρ e g hT).snd
  exact (measurable_onlineRegret (M.target θ) T).comp hH

/-- [INC-P018, Lemma `lem:risk`] for source data, on the source space and the stacks. -/
lemma setIntegral_sourceRegret_le [DecidableEq α] (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) (hρ : IsSourceStrategy ρ) (e : Fin (Fintype.card α) ≃ α)
    {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) {T : ℕ} (hT : S.start ≤ T) {θ : Θ}
    (hgθ : ∀ k, 0 < gap (M.target θ) k → g ≤ gap (M.target θ) k) {C : ℝ}
    (hC : ∀ (e' : Fin (Fintype.card α) ≃ α) (T' n : ℕ), 3 ≤ T' → 1 ≤ n → n ≤ T' →
        ∫ ω, regret (M.target θ) IT.action n ω
          ∂(trajMeasure (BatchedBandits.ucbAlg e') (Environment.bandit (M.target θ))) ≤
            C * Real.log T')
    {W : Measure (SourceSpace ι × (α → ℕ → ℝ))} (hW : W = (sourceMeasure (M.source θ)).prod
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ M.target θ k))
    {F : Set (SourceSpace ι × (α → ℕ → ℝ))} (hF : MeasurableSet F)
    (hUF : ∀ x, M.PTCFallsBack e S g T
      (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (ρ T) x.1)) x.2 → x ∈ F) :
    ∫ x in F, onlineRegret (M.target θ) (M.ptcHist e S g T
        (M.sourceEvidence (S.level T) (S.maxPulls T) (sourceData (ρ T) x.1)) x.2) ∂W ≤
      (Fintype.card α * S.maxPulls T + C * Real.log T) * W.real F + 1 :=
  setIntegral_ptcRegret_le hK hM e hT (isPriorEvidence_sourceData (S := S) hK hM hρ hT) hg hgθ hC hW
    hF hUF

end Source

end Incognita.P018
