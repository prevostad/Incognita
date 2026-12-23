/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.StrongLawDeviation
public import Incognita.P012.StackQ
public import Incognita.P012.Tilted
public import LMLExplore.MeasureTheory.Measure.LogLikelihoodRatio
public import Mathlib.Data.EReal.BigOperators

/-! # P012, Lemma `lem:typical`: typical values of the log-likelihood ratios

Proof of the frozen statement `Incognita.Statements.P012.tilted_typical_values`
[INC-P012, Lemma `lem:typical`], with exactly its type.

For an arm `c`, let `D(μ, ν, β)` be the probability that an i.i.d. sequence of law `μ` has, for some
`n`, a log-likelihood ratio `∑_{k < n} log dμ/dν (y_k) > n (KL(μ, ν) + ε_H) + β`; it tends to `0` as
`β → ∞` by the strong law of large numbers (`Incognita.tendsto_infinitePi_exists_lt_sum_llr`). Then
`p_T(β) = ∑_ρ ∑_c (D(θ_c, ρ_c, β) + D(λ⁰_c, ρ_c, β))`. On the stacks of `lem:stackQ`, outside of
these events the bounds of `T_β` hold for every value of the counts (`sum_stack_le`), so they hold
whatever the learner and `ℓ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Filter
open Incognita.BatchedBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P012

/-- A version `f` of the density `dμ/dν` has `log f = llr μ ν`, `μ`-almost everywhere. -/
lemma ae_log_eq_llr {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ≥0} (hf : Measurable f) (h : μ = ν.withDensity fun y ↦ f y) :
    ∀ᵐ y ∂μ, ENNReal.log (f y) = (llr μ ν y : EReal) := by
  have hac : μ ≪ ν := h ▸ withDensity_absolutelyContinuous _ _
  have h1 : μ.rnDeriv ν =ᵐ[ν] fun y ↦ (f y : ℝ≥0∞) := by
    conv_lhs => rw [h]
    exact Measure.rnDeriv_withDensity ν hf.coe_nnreal_ennreal
  filter_upwards [hac.ae_le h1, coe_llr_ae_eq_log_rnDeriv hac] with y hy hy'
  rw [hy', hy]

/-- For independent `ξ_k` of law `μ`, the probability that the log-likelihood ratio of
`ξ_0, …, ξ_{n-1}` exceeds `n m + β` for some `n` is the one of the i.i.d. sequence of law `μ`. -/
lemma measure_exists_lt_sum_llr_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} {μ : Measure ℝ} (hind : iIndepFun ξ P)
    (hξ : ∀ k, HasLaw (ξ k) μ P) (ν : Measure ℝ) (m β : ℝ) :
    P {ω | ∃ n : ℕ, n * m + β < ∑ k ∈ Finset.range n, llr μ ν (ξ k ω)} =
      Measure.infinitePi (fun _ : ℕ ↦ μ)
        {y | ∃ n : ℕ, n * m + β < ∑ k ∈ Finset.range n, llr μ ν (y k)} := by
  have hS : MeasurableSet {y : ℕ → ℝ | ∃ n : ℕ, n * m + β <
      ∑ k ∈ Finset.range n, llr μ ν (y k)} := by
    simp only [Set.ofPred_exists]
    exact .iUnion fun n ↦ measurableSet_lt measurable_const (Finset.measurable_fun_sum _
      fun k _ ↦ (measurable_llr μ ν).comp (measurable_pi_apply k))
  have hm := hind.map_fun_eq_infinitePi_map₀' fun k ↦ (hξ k).aemeasurable
  simp only [(hξ _).map_eq] at hm
  rw [← hm, Measure.map_apply_of_aemeasurable
    (aemeasurable_pi_iff.2 fun k ↦ (hξ k).aemeasurable) hS]
  rfl

/-- If on every stack the partial sums are at most `n D_c + β`, then the sum over the stacks of
`s`, at any counts `N_c`, is at most `∑_c N_c D_c + K β`, for `K ≥ #s`. -/
lemma sum_stack_le {α : Type*} {s : Finset α} {v : α → ℕ → EReal} {l : α → ℕ → ℝ} {D : α → ℝ}
    {β : ℝ} (hβ : 0 ≤ β) {K : ℕ} (hK : s.card ≤ K) (hv : ∀ c k, v c k = l c k)
    (h : ∀ c, ∀ n : ℕ, ∑ k ∈ Finset.range n, l c k ≤ n * D c + β) (N : α → ℕ) :
    ∑ c ∈ s, ∑ k ∈ Finset.range (N c), v c k ≤ ((∑ c ∈ s, N c * D c + K * β : ℝ) : EReal) := by
  simp_rw [hv, ← EReal.coe_finsetSum]
  refine EReal.coe_le_coe_iff.2 ((Finset.sum_le_sum fun c _ ↦ h c (N c)).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  gcongr

/-- The count of an arm at a round `t ≤ r` is a measurable function of the observations `O_ℓ` at
`r = t_ℓ`. -/
lemma measurable_comap_pullCount {α Ω : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} (c : α) {t r : ℕ} (ht : t ≤ r)
    (M : ℕ) : Measurable[MeasurableSpace.comap (batchObs A Y r M) inferInstance]
      (pullCount A c t) := by
  have h : pullCount A c t = fun ω ↦ ∑ s ∈ Finset.range t, if A s ω = c then 1 else 0 :=
    funext fun ω ↦ pullCount_eq_sum c t ω
  rw [h]
  refine Finset.measurable_fun_sum _ fun s hs ↦ ?_
  have hi : Measurable fun a : α ↦ if a = c then 1 else 0 :=
    Measurable.ite (measurableSet_singleton c) measurable_const measurable_const
  exact (hi.comp ((measurable_pi_apply (⟨s, (Finset.mem_range.1 hs).trans_le ht⟩ : Fin r)).comp
    measurable_fst).fst).comp (comap_measurable (batchObs A Y r M))

/-- A bound of a log-likelihood ratio by a function of the counts at two rounds `≤ r = t_ℓ` is an
event of `σ(O_ℓ)`. -/
lemma measurableSet_comap_logLikelihoodRatio_le {α Ω : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}
    {f : α → ℝ → ℝ≥0} (hf : ∀ c, Measurable (f c)) {s : Finset ℕ} {r t₀ t : ℕ}
    (hs : ∀ u ∈ s, u < r) (ht₀ : t₀ ≤ r) (ht : t ≤ r) (M : ℕ) (Φ : (α → ℕ × ℕ) → ℝ) :
    MeasurableSet[MeasurableSpace.comap (batchObs A Y r M) inferInstance]
      {ω | logLikelihoodRatio A Y f s ω ≤
        (Φ fun c ↦ (pullCount A c t₀ ω, pullCount A c t ω) : EReal)} := by
  refine measurableSet_le (measurable_comap_logLikelihoodRatio hf hs M) ?_
  let _ : MeasurableSpace Ω := MeasurableSpace.comap (batchObs A Y r M) inferInstance
  exact (measurable_of_countable fun N ↦ (Φ N : EReal)).comp (measurable_pi_iff.2 fun c ↦
    (measurable_comap_pullCount c ht₀ M).prodMk (measurable_comap_pullCount c ht M))

/-- Two runs with the same law of the first `M` pairs (action, reward) give the same probability to
an event of `σ(O_ℓ)`, `O_ℓ = batchObs r M` with `r ≤ M`; here the second run is on the space of
trajectories and the event is read on the trajectory of the first one. -/
lemma measure_trajectory_preimage_eq {α Ω : Type*} [MeasurableSpace α] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Q : Measure (ℕ → Round Unit α ℝ)} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}
    (hA : ∀ n, Measurable (A n)) (hY : ∀ n, Measurable (Y n)) {r M : ℕ} (hrM : r ≤ M)
    (h : P.map (fun ω (i : Fin M) ↦ (A i ω, Y i ω)) =
      Q.map (fun ω (i : Fin M) ↦ (IT.action i ω, IT.feedback i ω)))
    {T : Set (ℕ → Round Unit α ℝ)}
    (hT : MeasurableSet[MeasurableSpace.comap (batchObs IT.action IT.feedback r M) inferInstance]
      T) :
    Q T = P (trajectory (noObs Ω) A Y ⁻¹' T) := by
  obtain ⟨B, hB, rfl⟩ := hT
  let G : (Fin M → α × ℝ) → (Fin r → α × ℝ) × (Fin (M - r) → α) :=
    fun y ↦ (fun i ↦ y (i.castLE hrM), fun j ↦ (y ⟨r + j, by omega⟩).1)
  have hG : Measurable G := by fun_prop
  have h1 := DFunLike.congr_fun h (G ⁻¹' B)
  rw [Measure.map_apply (by fun_prop) (hG hB), Measure.map_apply (by fun_prop) (hG hB)] at h1
  exact h1.symm

/-- [INC-P012, Lemma `lem:typical`] The event `T_β`, on which `S^ρ_1` and `S^ρ_2` are at most their
typical values for both `ρ ∈ {ρ¹, ρ²}`, is in `σ(O_ℓ)`, and `𝐐_ℓ(T_βᶜ) ≤ p_T(β)` with `p_T → 0`
independent of `ℓ` and of the learner. The hypothesis `ρ_a = θ_a` is also a field of
`IsTiltComparable`, so it is not used here. -/
@[nolint unusedArguments]
theorem tilted_typical_values {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (θ l0 : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ]
    [ProbabilityTheory.IsMarkovKernel l0] (hθ : θ ∈ Θ)
    (hl0 : ∀ c, l0 c ∈ Incognita.BatchedBandits.unitLaws)
    (hl0a : l0 (Bandits.bestArm θ) = θ (Bandits.bestArm θ))
    (ρ : Fin 2 → ProbabilityTheory.Kernel α ℝ)
    (hρ : ∀ i c, ρ i c ∈ Incognita.BatchedBandits.unitLaws)
    (_hρa : ∀ i, ρ i (Bandits.bestArm θ) = θ (Bandits.bestArm θ))
    (hρθ : ∀ i c, InformationTheory.klDiv (θ c) (ρ i c) ≠ ⊤)
    (hρl : ∀ i c, InformationTheory.klDiv (l0 c) (ρ i c) ≠ ⊤) {εH : ℝ} (hεH : 0 < εH) :
    ∃ pT : ℝ → ℝ, Filter.Tendsto pT Filter.atTop (nhds 0) ∧
      ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card α)) (alg : Learning.Algorithm Unit α ℝ),
        Incognita.BatchedBandits.IsBatched alg g → ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ β : ℝ, 0 < β →
        ∀ gd hd : Fin 2 → α → ℝ → NNReal,
        (∀ i, Incognita.BatchedBandits.IsTiltComparable θ l0 (ρ i) (Bandits.bestArm θ)
          (gd i) (hd i)) →
        ∀ Tb : Set (ℕ → Learning.Round Unit α ℝ),
        Tb = {ω | ∀ i,
          Incognita.BatchedBandits.logLikelihoodRatio Learning.IT.action Learning.IT.feedback (gd i)
              (Finset.range (g.t (ℓ - 1))) ω ≤
            ((∑ c ∈ Finset.univ.filter (· ≠ Bandits.bestArm θ),
              (Learning.pullCount Learning.IT.action c (g.t (ℓ - 1)) ω : ℝ) *
                ((InformationTheory.klDiv (θ c) (ρ i c)).toReal + εH) +
              Fintype.card α * β : ℝ) : EReal) ∧
          Incognita.BatchedBandits.logLikelihoodRatio Learning.IT.action Learning.IT.feedback (hd i)
              (Finset.Ico (g.t (ℓ - 1)) (g.t ℓ)) ω ≤
            ((∑ c ∈ Finset.univ.filter (· ≠ Bandits.bestArm θ),
              ((Learning.pullCount Learning.IT.action c (g.t ℓ) ω : ℝ) -
                  Learning.pullCount Learning.IT.action c (g.t (ℓ - 1)) ω) *
                ((InformationTheory.klDiv (l0 c) (ρ i c)).toReal + εH) +
              Fintype.card α * β : ℝ) : EReal)} →
        @MeasurableSet _ (MeasurableSpace.comap
          (Incognita.BatchedBandits.batchObs Learning.IT.action Learning.IT.feedback
            (g.t ℓ) (g.t (ℓ + 1))) inferInstance) Tb ∧
        Incognita.BatchedBandits.tiltedMeasure alg g ℓ θ l0 Tbᶜ ≤ ENNReal.ofReal (pT β) := by
  have hρp : ∀ i c, IsProbabilityMeasure (ρ i c) := fun i c ↦ (hρ i c).1
  -- the probability of a large deviation on one stack
  let D : (κ : Kernel α ℝ) → [IsMarkovKernel κ] → Fin 2 → α → ℝ → ℝ≥0∞ := fun κ _ i c β ↦
    Measure.infinitePi (fun _ : ℕ ↦ κ c) {y | ∃ n : ℕ,
      n * ((klDiv (κ c) (ρ i c)).toReal + εH) + β < ∑ k ∈ Finset.range n, llr (κ c) (ρ i c) (y k)}
  let p : ℝ → ℝ≥0∞ := fun β ↦ ∑ i, ∑ c, (D θ i c β + D l0 i c β)
  have hp : Tendsto p atTop (𝓝 0) := by
    have h : Tendsto p atTop (𝓝 (∑ _i : Fin 2, ∑ _c : α, (0 + 0))) :=
      tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun c _ ↦
        (tendsto_infinitePi_exists_lt_sum_llr _ _ (hρθ i c) hεH).add
          (tendsto_infinitePi_exists_lt_sum_llr _ _ (hρl i c) hεH)
    simpa using h
  have hp_top : ∀ β, p β ≠ ∞ := fun β ↦ ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.sum_ne_top.2
    fun c _ ↦ ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  refine ⟨fun β ↦ (p β).toReal, (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hp,
    fun g alg hb ℓ hℓ β hβ gd hd hT Tb hTb ↦ ?_⟩
  rw [ENNReal.ofReal_toReal (hp_top β)]
  have hr₀r : g.t (ℓ - 1) ≤ g.t ℓ := g.strictMono.monotone (Nat.sub_le ℓ 1)
  have hrM : g.t ℓ ≤ g.t (ℓ + 1) := g.strictMono.monotone (Nat.le_succ ℓ)
  -- `T_β ∈ σ(O_ℓ)`
  have hTm : MeasurableSet[MeasurableSpace.comap
      (batchObs IT.action IT.feedback (g.t ℓ) (g.t (ℓ + 1))) inferInstance] Tb := by
    rw [hTb]
    simp only [Set.ofPred_forall, Set.ofPred_and]
    exact .iInter fun i ↦ .inter
      (measurableSet_comap_logLikelihoodRatio_le (hT i).measurable_density
        (fun u hu ↦ (Finset.mem_range.1 hu).trans_le hr₀r) hr₀r le_rfl _
        fun N ↦ ∑ c ∈ Finset.univ.filter (· ≠ Bandits.bestArm θ), ((N c).1 : ℝ) *
          ((klDiv (θ c) (ρ i c)).toReal + εH) + Fintype.card α * β)
      (measurableSet_comap_logLikelihoodRatio_le (hT i).measurable_tilt_density
        (fun u hu ↦ (Finset.mem_Ico.1 hu).2) hr₀r le_rfl _
        fun N ↦ ∑ c ∈ Finset.univ.filter (· ≠ Bandits.bestArm θ), (((N c).2 : ℝ) - (N c).1) *
          ((klDiv (l0 c) (ρ i c)).toReal + εH) + Fintype.card α * β)
  refine ⟨hTm, ?_⟩
  -- the run on the stacks
  obtain ⟨Ω, _, P, _, X, X', A, Y, hind, hX, hX', hA, hY, hlaw, -, -, hS⟩ :=
    exists_stacks_tiltedMeasure hΘ g alg hb θ l0 hθ hl0 hl0a hℓ
  rw [measure_trajectory_preimage_eq hA hY hrM hlaw hTm.compl]
  -- the events of large deviation, and their probabilities
  let E : Fin 2 → α → Set Ω := fun i c ↦ {ω | ∃ n : ℕ, n * ((klDiv (θ c) (ρ i c)).toReal + εH) + β <
    ∑ k ∈ Finset.range n, llr (θ c) (ρ i c) (X c k ω)}
  let E' : Fin 2 → α → Set Ω := fun i c ↦ {ω | ∃ n : ℕ,
    n * ((klDiv (l0 c) (ρ i c)).toReal + εH) + β <
      ∑ k ∈ Finset.range n, llr (l0 c) (ρ i c) (X' c k ω)}
  have hE : ∀ i c, P (E i c) = D θ i c β := fun i c ↦ measure_exists_lt_sum_llr_eq
    (hind.precomp (g := fun k ↦ Sum.inl (c, k)) fun k k' h ↦ by simpa using h) (hX c) _ _ _
  have hE' : ∀ i c, P (E' i c) = D l0 i c β := fun i c ↦ measure_exists_lt_sum_llr_eq
    (hind.precomp (g := fun k ↦ Sum.inr (c, k)) fun k k' h ↦ by simpa using h) (hX' c) _ _ _
  have hlog : ∀ᵐ ω ∂P, ∀ i c k, ENNReal.log (gd i c (X c k ω)) = llr (θ c) (ρ i c) (X c k ω) ∧
      ENNReal.log (hd i c (X' c k ω)) = llr (l0 c) (ρ i c) (X' c k ω) := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun c ↦ ae_all_iff.2 fun k ↦ .and ?_ ?_
    · refine ae_of_ae_map (p := fun y ↦ ENNReal.log (gd i c y) = llr (θ c) (ρ i c) y)
        (hX c k).aemeasurable ?_
      rw [(hX c k).map_eq]
      exact ae_log_eq_llr ((hT i).measurable_density c) ((hT i).eq_withDensity c)
    · refine ae_of_ae_map (p := fun y ↦ ENNReal.log (hd i c y) = llr (l0 c) (ρ i c) y)
        (hX' c k).aemeasurable ?_
      rw [(hX' c k).map_eq]
      exact ae_log_eq_llr ((hT i).measurable_tilt_density c) ((hT i).tilt_eq_withDensity c)
  have hcard : (Finset.univ.filter (· ≠ Bandits.bestArm θ)).card ≤ Fintype.card α :=
    Finset.card_le_univ _
  calc P (trajectory (noObs Ω) A Y ⁻¹' Tbᶜ) ≤ P (⋃ i, ⋃ c, (E i c ∪ E' i c)) := by
        refine measure_mono_ae ?_
        filter_upwards [hlog] with ω hω hmem
        by_contra hnot
        refine hmem ?_
        have hnot' : ∀ i c, ω ∉ E i c ∧ ω ∉ E' i c := fun i c ↦ by
          refine ⟨fun h ↦ hnot ?_, fun h ↦ hnot ?_⟩
          · exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨c, Or.inl h⟩⟩
          · exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨c, Or.inr h⟩⟩
        rw [hTb]
        intro i
        obtain ⟨h1, h2⟩ := hS (ρ i) (gd i) (hd i) (hT i) ω
        refine ⟨h1.trans_le (sum_stack_le hβ.le hcard (fun c k ↦ (hω i c k).1)
          (fun c n ↦ not_lt.1 fun h ↦ (hnot' i c).1 ⟨n, h⟩) _), h2.trans_le ?_⟩
        have h := sum_stack_le hβ.le hcard (fun c k ↦ (hω i c k).2)
          (fun c n ↦ not_lt.1 fun h ↦ (hnot' i c).2 ⟨n, h⟩)
          fun c ↦ pullCount A c (g.t ℓ) ω - pullCount A c (g.t (ℓ - 1)) ω
        simp only [Nat.cast_sub (pullCount_mono _ hr₀r ω)] at h
        exact h
    _ ≤ ∑ i, ∑ c, (P (E i c) + P (E' i c)) := (measure_iUnion_fintype_le _ _).trans
        (Finset.sum_le_sum fun i _ ↦ (measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun c _ ↦ measure_union_le _ _))
    _ = p β := by simp only [hE, hE', p]

end Incognita.P012
