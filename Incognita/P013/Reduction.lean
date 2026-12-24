/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.ProductMeasure
public import Incognita.P013.RoundedHistory
public import Incognita.P013.SuboptimalArmConstant
public import Incognita.TransferBandits.UnitRelations

/-! # P013: the rounded learner on a fixed grid is the finite-support learner

`reduction` [INC-P013, Lemma `lem:reduction`]: the rounded data are independent with the rounded
laws, `d` is `d_𝒢` on `S_M`, and the arms of `Rounded-Transfer_M` on `(ν, ν')` have the law of those
of KL-UCB-`d`-Transfer on `S_M` on the rounded instance. For (c), the source is rounded first, and
the online phase is `lintegral_onlineKernel_roundHist`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Incognita.TransferBandits

open scoped ENNReal unitInterval

namespace Incognita.P013

/-! ### The rounded data -/

section Rounded

variable {α : Type*}

/-- Exchange of the first two factors of a triple product. -/
private lemma measurePreserving_prodLeftComm {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun p : A × B × C ↦ (p.2.1, p.1, p.2.2)) (μ.prod (ν.prod ρ))
      (ν.prod (μ.prod ρ)) :=
  (measurePreserving_prodAssoc ν μ ρ).comp
    ((Measure.measurePreserving_swap.prod (.id ρ)).comp
      (measurePreserving_prodAssoc μ ν ρ).symm)

/-- The image by `g` of each pair of coordinates of `⨂ μ_i` and `⨂ ν_i`, independent of each
other. -/
private lemma measurePreserving_infinitePi_prod {ι X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {μ : ι → Measure X} {ν : ι → Measure Y}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] {g : X × Y → Z}
    {ρ : ι → Measure Z} (hg : ∀ i, MeasurePreserving g ((μ i).prod (ν i)) (ρ i)) :
    MeasurePreserving (fun p i ↦ g (p.1 i, p.2 i))
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν)) (Measure.infinitePi ρ) := by
  have h1 : MeasurePreserving (fun (p : (ι → X) × (ι → Y)) i ↦ (p.1 i, p.2 i))
      ((Measure.infinitePi μ).prod (Measure.infinitePi ν))
      (Measure.infinitePi fun i ↦ (μ i).prod (ν i)) :=
    ⟨by fun_prop, infinitePi_prod_map_prodMk μ ν⟩
  have h2 : MeasurePreserving (fun (z : ι → X × Y) i ↦ g (z i))
      (Measure.infinitePi fun i ↦ (μ i).prod (ν i)) (Measure.infinitePi ρ) := by
    refine ⟨measurable_pi_iff.2 fun i ↦ (hg i).measurable.comp (measurable_pi_apply i), ?_⟩
    rw [Measure.infinitePi_map_pi _ fun i ↦ (hg i).measurable]
    simp_rw [fun i ↦ (hg i).map_eq]
  exact h2.comp h1

/-- A value of law `P` rounded with an independent uniform variable has the law `P ρ_M`. -/
lemma measurePreserving_roundPoint (M : ℕ) (P : Measure ℝ) [SFinite P] :
    MeasurePreserving (fun q : I × ℝ ↦ roundPoint M q.2 (q.1 : ℝ)) ((volume : Measure I).prod P)
      (roundLaw M P) := by
  have h : MeasurePreserving (fun q : I × ℝ ↦ (q.2, (q.1 : ℝ))) ((volume : Measure I).prod P)
      (P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    Measure.measurePreserving_swap.comp
      (unitInterval.measurePreserving_subtypeVal.prod (.id P))
  refine ⟨measurable_roundPoint_comp M (by fun_prop) (by fun_prop), ?_⟩
  rw [roundLaw, ← h.map_eq, Measure.map_map (measurable_roundPoint M) h.measurable]
  rfl

/-- [INC-P013, Lemma `lem:reduction`(a)] The values of independent stacks, rounded with independent
uniform variables, are independent stacks of the rounded laws. -/
lemma measurePreserving_roundPoint_stacks (M : ℕ) (P : α → Measure ℝ)
    [∀ k, IsProbabilityMeasure (P k)] :
    MeasurePreserving (fun (p : (α → ℕ → I) × (α → ℕ → ℝ)) k i ↦ roundPoint M (p.2 k i) (p.1 k i))
      ((Measure.infinitePi fun _ ↦ Measure.infinitePi fun _ ↦ (volume : Measure I)).prod
        (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ ↦ P k))
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ ↦ roundLaw M (P k)) :=
  measurePreserving_infinitePi_prod (g := fun (q : (ℕ → I) × (ℕ → ℝ)) i ↦
    roundPoint M (q.2 i) (q.1 i)) fun k ↦ measurePreserving_infinitePi_prod
      (g := fun q : I × ℝ ↦ roundPoint M q.2 (q.1 : ℝ)) fun _ ↦ measurePreserving_roundPoint M (P k)

section Source

variable [MeasurableSpace α]

/-- [INC-P013, Lemma `lem:reduction`(a)] The source values rounded with the seed, with the
randomisation `U'`, have the law of the source space of the rounded laws. -/
lemma measurePreserving_roundSource (M : ℕ) {ν' νr' : Kernel α ℝ} [IsMarkovKernel ν']
    (hνr' : ∀ k, νr' k = roundLaw M (ν' k)) :
    MeasurePreserving (fun p : (α → ℕ → I) × SourceSpace α ↦
        ((p.2.1, fun k i ↦ roundPoint M (p.2.2 k i) (p.1 k i)) : SourceSpace α))
      ((Measure.infinitePi fun _ ↦ Measure.infinitePi fun _ ↦ (volume : Measure I)).prod
        (sourceMeasure ν')) (sourceMeasure νr') := by
  have hr := measurePreserving_roundPoint_stacks M fun k ↦ ν' k
  simp_rw [← hνr'] at hr
  exact ((MeasurePreserving.id _).prod hr).comp (measurePreserving_prodLeftComm _ _ _)

omit [MeasurableSpace α] in
/-- Rounding the kept source values is keeping the rounded source values: the values out of the box
are `0`, which is rounded to `0`. -/
lemma roundSource_sourceData (M : ℕ) (W : α → ℕ → I) (n : α → ℕ) (ω : SourceSpace α) :
    roundSource M W (sourceData (constSize n) ω) =
      sourceData (constSize n) (ω.1, fun k i ↦ roundPoint M (ω.2 k i) (W k i)) := by
  refine Prod.ext rfl (funext fun k ↦ funext fun i ↦ ?_)
  by_cases hi : i < n k <;>
    simp [roundSource, sourceData, constSize, hi, roundPoint_zero M (W k i).property.1]

/-- The expectation given the rounded source, integrated over the seed and the source: if the
integral of `F` over the seed `W` of the target is `Φ` at the source rounded with `W'`, the integral
of `F` over the seed and the source space is that of `Φ` for the rounded laws. -/
lemma lintegral_seedMeasure_sourceMeasure {M : ℕ} {ν' νr' : Kernel α ℝ} [IsMarkovKernel ν']
    (hνr' : ∀ k, νr' k = roundLaw M (ν' k))
    {F : RoundingSeed α × SourceSpace α → ℝ≥0∞} (hF : Measurable F)
    {Φ : SourceSpace α → ℝ≥0∞} (hΦ : Measurable Φ)
    (h : ∀ W' ω, ∫⁻ W, F ((W', W), ω)
        ∂(Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) =
      Φ (ω.1, fun k i ↦ roundPoint M (ω.2 k i) (W' k i))) :
    ∫⁻ w, ∫⁻ ω, F (w, ω) ∂(sourceMeasure ν') ∂(seedMeasure α) = ∫⁻ ω, Φ ω ∂(sourceMeasure νr') := by
  have hmp := measurePreserving_roundSource M hνr'
  rw [seedMeasure, lintegral_prod _ hF.lintegral_prod_right'.aemeasurable,
    ← hmp.lintegral_comp hΦ, lintegral_prod (fun p : (α → ℕ → I) × SourceSpace α ↦
      Φ (p.2.1, fun k i ↦ roundPoint M (p.2.2 k i) (p.1 k i)))
      (hΦ.comp hmp.measurable).aemeasurable]
  refine lintegral_congr fun W' ↦ ?_
  have hW' : Measurable fun q : (α → ℕ → I) × SourceSpace α ↦
      (((W', q.1), q.2) : RoundingSeed α × SourceSpace α) := by fun_prop
  rw [lintegral_lintegral_swap (f := fun W ω ↦ F ((W', W), ω)) (hF.comp hW').aemeasurable]
  exact lintegral_congr fun ω ↦ h W' ω

end Source

/-! ### The reduction -/

section Arms

variable [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) {ν ν' νr νr' : Kernel α ℝ} [IsMarkovKernel ν] [IsMarkovKernel νr]
  {M : ℕ}

/-- [INC-P013, proof of Lemma `lem:reduction`(c)] The online phase, for a fixed source data `s` and
a fixed seed `W'` of the source: a function `g` of the history that does not change when the rewards
are rounded has the expectation of KL-UCB-`d`-Transfer at the rounded source data. -/
lemma lintegral_onlineKernel_seededTransfer (hνr : ∀ k, νr k = roundLaw M (ν k)) (T : ℕ)
    {g : (Fin T → α × ℝ) → ℝ≥0∞} (hg : Measurable g) (hgr : ∀ W x, g (roundHist M W x) = g x)
    (W' : α → ℕ → I) (s : Source α) :
    ∫⁻ W, ∫⁻ h, g h ∂(onlineKernel (seededTransfer 𝓕 L (fun _ ↦ M) explorationRate (W', W)) ν T s)
        ∂(Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) =
      ∫⁻ h, g h ∂(onlineKernel (klucbLawTransfer ((fun f (y : unitGrid M) ↦ f y) '' 𝓕) L) νr T
        (roundSource M W' s)) := by
  have hπ (W : α → ℕ → I) (n : ℕ) (x : Fin n → α × ℝ) :
      (seededTransfer 𝓕 L (fun _ ↦ M) explorationRate (W', W)).policy n (s, x) =
        (klucbLawTransfer ((fun f (y : unitGrid M) ↦ f y) '' 𝓕) L).policy n
          (roundSource M W' s, roundHist M W x) :=
    seededTransfer_policy_const 𝓕 L M (W', W) n (s, x)
  have h := lintegral_onlineKernel_roundHist M hπ hνr T (G := fun q ↦ g q.1)
    (hg.comp measurable_fst)
  simp only [lintegral_const, measure_univ, mul_one, hgr] at h
  exact h

/-- The expectation of `g` of the history given the seed and the source is measurable. -/
lemma measurable_lintegral_onlineKernel_seededTransfer (M : ℕ → ℕ) (δ : ℕ → ℝ)
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) (T : ℕ) {g : (Fin T → α × ℝ) → ℝ≥0∞}
    (hg : Measurable g) : Measurable fun q : RoundingSeed α × SourceSpace α ↦
      ∫⁻ h, g h ∂(onlineKernel (seededTransfer 𝓕 L M δ q.1) ν T (sourceData N q.2)) := by
  have hq : Measurable fun q : RoundingSeed α × SourceSpace α ↦ (q.1, sourceData N q.2) :=
    measurable_fst.prodMk ((measurable_sourceData hN).comp measurable_snd)
  have hg' : Measurable fun q : RoundingSeed α × (Source α × (Fin T → α × ℝ)) ↦ g q.2.2 :=
    hg.comp (by fun_prop)
  have h := (measurable_lintegral_onlineKernel (measurable_seededTransfer 𝓕 L M δ) ν T hg').comp hq
  simp only [Function.comp_def] at h
  exact h

variable [IsMarkovKernel ν'] [IsMarkovKernel νr']

/-- [INC-P013, Lemma `lem:reduction`(c)] A function `g` of the history that does not change when the
rewards are rounded, for example of the arms, has the same expectation for `Rounded-Transfer_M` on
`(ν, ν')` and for KL-UCB-`d`-Transfer on `S_M` on the rounded instance. -/
lemma lintegral_gameMeasure_roundedTransfer_const (hνr : ∀ k, νr k = roundLaw M (ν k))
    (hνr' : ∀ k, νr' k = roundLaw M (ν' k)) (n : α → ℕ) (T : ℕ) {g : (Fin T → α × ℝ) → ℝ≥0∞}
    (hg : Measurable g) (hgr : ∀ W x, g (roundHist M W x) = g x) :
    ∫⁻ x, g x.2
        ∂(gameMeasure ν' (constSize n) ν (roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate) T) =
      ∫⁻ x, g x.2 ∂(gameMeasure νr' (constSize n) νr
        (klucbLawTransfer ((fun f (y : unitGrid M) ↦ f y) '' 𝓕) L) T) := by
  have hN : Measurable (constSize n : SourceSpace α → α → ℕ) := measurable_const
  have hgx : Measurable fun x : Source α × (Fin T → α × ℝ) ↦ g x.2 := hg.comp measurable_snd
  rw [lintegral_gameMeasure_roundedTransfer 𝓕 L _ _ ν' ν _ T hgx,
    lintegral_gameMeasure_eq hN νr' νr _ T hgx]
  simp_rw [fun w ↦ lintegral_gameMeasure_eq hN ν' ν
    (seededTransfer 𝓕 L (fun _ ↦ M) explorationRate w) T hgx]
  refine lintegral_seedMeasure_sourceMeasure hνr'
    (measurable_lintegral_onlineKernel_seededTransfer 𝓕 L (fun _ ↦ M) explorationRate hN T hg)
    (hg.lintegral_kernel.comp (measurable_sourceData hN)) fun W' ω ↦ ?_
  dsimp only
  rw [lintegral_onlineKernel_seededTransfer 𝓕 L hνr T hg hgr, roundSource_sourceData]

end Arms

end Rounded

/-- [INC-P013, Lemma `lem:reduction`(a), (b), (c)] The rounded data are independent with the rounded
laws, `d` is `d_𝒢` on `S_M`, and `Rounded-Transfer_M` pulls the arms with the law of
KL-UCB-`d`-Transfer on the rounded instance. -/
theorem reduction {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {𝓕 : Set (ℝ → ℝ)} (_h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α) (hν' : ν' ∈ unitBandits α) {M : ℕ} (_hM : 1 ≤ M)
    {νr νr' : Kernel α ℝ} (hνr : ∀ k, νr k = roundLaw M (ν k))
    (hνr' : ∀ k, νr' k = roundLaw M (ν' k)) :
    ((seedMeasure α).prod ((sourceMeasure ν').prod
        (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k))).map
      (fun p ↦ ((p.2.1.1, fun k i ↦ roundPoint M (p.2.1.2 k i) (p.1.1 k i)),
        fun k s ↦ roundPoint M (p.2.2 k s) (p.1.2 k s))) =
      (sourceMeasure νr').prod (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ νr k) ∧
    (∀ Q Q' : ProbabilityMeasure ℝ, (Q : Measure ℝ) (↑(unitGrid M) : Set ℝ)ᶜ = 0 →
      (Q' : Measure ℝ) (↑(unitGrid M) : Set ℝ)ᶜ = 0 →
      unitIpm 𝓕 Q Q' = ipm ((fun f (y : unitGrid M) ↦ f y) '' 𝓕)
        (lawVec (unitGrid M) Q) (lawVec (unitGrid M) Q')) ∧
    ∀ (n : α → ℕ) (T : ℕ),
      (gameMeasure ν' (constSize n) ν (roundedTransfer 𝓕 L (fun _ ↦ M) explorationRate) T).map
        (fun x t ↦ (x.2 t).1) =
      (gameMeasure νr' (constSize n) νr
        (klucbLawTransfer ((fun f (y : unitGrid M) ↦ f y) '' 𝓕) L) T).map
        (fun x t ↦ (x.2 t).1) := by
  have := hν.1
  have := hν'.1
  have : IsMarkovKernel νr := ⟨fun k ↦ hνr k ▸ isProbabilityMeasure_roundLaw M (ν k)⟩
  have : IsMarkovKernel νr' := ⟨fun k ↦ hνr' k ▸ isProbabilityMeasure_roundLaw M (ν' k)⟩
  refine ⟨?_, fun Q Q' hQ hQ' ↦ unitIpm_eq_ipm_lawVec hQ hQ' 𝓕, fun n T ↦ ?_⟩
  · have h1 := measurePreserving_roundSource M hνr'
    have h2 := measurePreserving_roundPoint_stacks M fun k ↦ ν k
    simp_rw [← hνr] at h2
    -- `(W', W, source, target) ↦ ((W', source), (W, target))`
    have h3 := ((measurePreserving_prodAssoc _ _ _).symm).comp
      (((MeasurePreserving.id (Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦
        (volume : Measure I))).prod (measurePreserving_prodLeftComm
          (Measure.infinitePi fun _ : α ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))
          (sourceMeasure ν') (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k))).comp
        (measurePreserving_prodAssoc _ _ _))
    exact ((h1.prod h2).comp h3).map_eq
  · have ha : Measurable fun (x : Source α × (Fin T → α × ℝ)) t ↦ (x.2 t).1 := by fun_prop
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_map hf ha, lintegral_map hf ha]
    exact lintegral_gameMeasure_roundedTransfer_const 𝓕 L hνr hνr' n T
      (g := fun h ↦ f fun t ↦ (h t).1) (hf.comp (by fun_prop)) fun _ _ ↦ rfl

end Incognita.P013
