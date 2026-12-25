/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P000.BoundaryTilts
public import Incognita.P012.Tilted

/-! # P014, Lemma `lem:change`: change of measure after an end

Proof of the frozen statement `Incognita.Statements.P014.change_of_measure`
[INC-P014, Lemma `lem:change`], with exactly its type (up to the names of unused binders).

* `setLIntegral_exp_neg_logLikelihoodRatio_le`: the rewards change law at `t_ℓ` and the
  log-likelihood ratio stops at `t_q`, `q ≥ ℓ`. This is the argument of
  `Incognita.P012.tiltedMeasure_change_of_measure` (the case `q = ℓ + 1`, for the classes of P012),
  with several batches between the two ends.
* `comap_action_le_comap_batchObs`: the actions of the first `M` rounds are a function of the
  observations `batchObs` at `r ≤ M`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits
open Incognita.BatchedBandits

open scoped ENNReal NNReal

namespace Incognita.P014

section Aux

variable {α : Type*} [MeasurableSpace α]

/-- The observations `batchObs r M` are measurable. -/
lemma measurable_batchObs (r M : ℕ) :
    Measurable (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback r M) := by
  unfold batchObs
  fun_prop

/-- The σ-algebra of the actions of the first `M` rounds is contained in the one of the observations
`batchObs r M`, `r ≤ M`. -/
lemma comap_action_le_comap_batchObs {r M : ℕ} (hrM : r ≤ M) :
    MeasurableSpace.comap (fun (ω : ℕ → Round Unit α ℝ) (i : Fin M) ↦ IT.action i ω)
        inferInstance ≤
      MeasurableSpace.comap (batchObs IT.action IT.feedback r M) inferInstance := by
  have hG : Measurable fun (y : (Fin r → α × ℝ) × (Fin (M - r) → α)) (i : Fin M) ↦
      if h : (i : ℕ) < r then (y.1 ⟨i, h⟩).1 else y.2 ⟨i - r, by omega⟩ := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    by_cases h : (i : ℕ) < r
    · simp only [h, ↓reduceDIte]
      fun_prop
    · simp only [h, ↓reduceDIte]
      fun_prop
  have hcomp : (fun (ω : ℕ → Round Unit α ℝ) (i : Fin M) ↦ IT.action i ω) =
      (fun (y : (Fin r → α × ℝ) × (Fin (M - r) → α)) (i : Fin M) ↦
        if h : (i : ℕ) < r then (y.1 ⟨i, h⟩).1 else y.2 ⟨i - r, by omega⟩) ∘
        batchObs IT.action IT.feedback r M := by
    funext ω i
    by_cases h : (i : ℕ) < r
    · simp [batchObs, h]
    · simp [batchObs, h, Nat.add_sub_cancel' (not_lt.1 h)]
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hG.comap_le

/-- The count of an arm at `t ≤ M` is a function of the actions of the first `M` rounds. -/
lemma measurable_comap_action_pullCount [DecidableEq α] [MeasurableSingletonClass α] (a : α)
    {t M : ℕ} (ht : t ≤ M) :
    Measurable[MeasurableSpace.comap
      (fun (ω : ℕ → Round Unit α ℝ) (i : Fin M) ↦ IT.action i ω) inferInstance]
      (pullCount (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) a t) := by
  rw [show pullCount (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) a t = fun ω ↦
    ∑ s ∈ Finset.range t, if IT.action s ω = a then 1 else 0 from
      funext fun ω ↦ pullCount_eq_sum a t ω]
  refine Finset.measurable_fun_sum _ fun s hs ↦ ?_
  have hi : Measurable fun b : α ↦ if b = a then 1 else 0 :=
    Measurable.ite (measurableSet_singleton a) measurable_const measurable_const
  have h := (hi.comp (measurable_pi_apply (⟨s, (Finset.mem_range.1 hs).trans_le ht⟩ : Fin M))).comp
    (comap_measurable fun (ω : ℕ → Round Unit α ℝ) (i : Fin M) ↦ IT.action i ω)
  exact h

/-- **Change of measure from an end to a later one.** Let the rewards have the laws `ν` before `t_ℓ`
and `νG` afterwards, with densities `gd` and `hd` with respect to `ν'`. For an event `F` of the
rewards up to `t_q` and the actions up to `t_{q+1}`, `q ≥ ℓ`, `E_𝐐[1_F e^{-Λ}] ≤ P_{ν'}(F)`. -/
lemma setLIntegral_exp_neg_logLikelihoodRatio_le [Countable α] [MeasurableSingletonClass α] {K : ℕ}
    (g : Grid K) {alg : Algorithm Unit α ℝ} (hb : IsBatched alg g) {ν νG ν' : Kernel α ℝ}
    [IsMarkovKernel ν] [IsMarkovKernel νG] [IsMarkovKernel ν'] {ℓ q : ℕ} (hq : ℓ ≤ q)
    {gd hd : α → ℝ → ℝ≥0} (hgd : ∀ c, Measurable (gd c)) (hhd : ∀ c, Measurable (hd c))
    (h1 : ∀ c, ν c = (ν' c).withDensity fun y ↦ gd c y)
    (h2 : ∀ c, νG c = (ν' c).withDensity fun y ↦ hd c y) {F : Set (ℕ → Round Unit α ℝ)}
    (hF : MeasurableSet[MeasurableSpace.comap
      (batchObs IT.action IT.feedback (g.t q) (g.t (q + 1))) inferInstance] F) :
    ∫⁻ ω in F, EReal.exp (-(logLikelihoodRatio IT.action IT.feedback gd (Finset.range (g.t ℓ)) ω +
        logLikelihoodRatio IT.action IT.feedback hd (Finset.Ico (g.t ℓ) (g.t q)) ω))
        ∂(tiltedMeasure alg g (ℓ + 1) ν νG) ≤
      trajMeasure alg (Environment.bandit ν') F := by
  set r₀ := g.t ℓ
  set r := g.t q
  set M := g.t (q + 1)
  have hr₀r : r₀ ≤ r := g.strictMono.monotone hq
  have hrM : r ≤ M := g.strictMono.monotone (Nat.le_succ q)
  -- the environment that follows `ν'` before `t_q` and `νG` afterwards, and the inverse densities
  let e : Environment Unit α ℝ := Environment.banditSeq fun n ↦ if n < r then ν' else νG
  let w : ℕ → α → ℝ → ℝ≥0∞ := fun n c y ↦
    if n < r₀ then (gd c y : ℝ≥0∞)⁻¹ else if n < r then (hd c y : ℝ≥0∞)⁻¹ else 1
  have hw : ∀ n, Measurable fun p : α × ℝ ↦ w n p.1 p.2 := fun n ↦
    measurable_from_prod_countable_right fun c ↦ by
      simp only [w]
      split_ifs
      exacts [(hgd c).coe_nnreal_ennreal.inv, (hhd c).coe_nnreal_ennreal.inv, measurable_const]
  have hfb : ∀ n z, ((Environment.banditSeq fun n ↦ if n < r₀ then ν else νG).feedback n
      z).withDensity (w n z.2) ≤ e.feedback n z := fun n z ↦ by
    simp only [e, w, feedback_banditSeq, Kernel.prodMkLeft_apply]
    by_cases h₀ : n < r₀
    · simp only [h₀, h₀.trans_le hr₀r, ↓reduceIte]
      rw [h1 z.2]
      exact withDensity_inv_same_le (hgd z.2).coe_nnreal_ennreal.aemeasurable
    · by_cases h : n < r
      · simp only [h₀, h, ↓reduceIte]
        rw [h2 z.2]
        exact withDensity_inv_same_le (hhd z.2).coe_nnreal_ennreal.aemeasurable
      · simp only [h₀, h, ↓reduceIte]
        exact withDensity_one.le
  have hexp : ∀ ω : ℕ → Round Unit α ℝ,
      EReal.exp (-(logLikelihoodRatio IT.action IT.feedback gd (Finset.range r₀) ω +
        logLikelihoodRatio IT.action IT.feedback hd (Finset.Ico r₀ r) ω)) =
      ∏ i : Fin M, w i (IT.hist M ω i).action (IT.hist M ω i).feedback := fun ω ↦ by
    change _ = ∏ i : Fin M, w i (IT.action i ω) (IT.feedback i ω)
    rw [P012.exp_neg_logLikelihoodRatio_add,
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
  obtain ⟨B, hB, rfl⟩ := hF
  -- `F` has the same probability under `ν'` and under `e`
  have hlaw := P012.map_batchObs_eq alg (env := Environment.bandit ν') (env' := e) hrM
    (fun n hn ↦ by simp [e, hn]) fun n hn ↦ hb.seesRewardsUpTo_of_lt hn
  set B' : Set (Hist Unit α ℝ M) := (fun h ↦
    ((fun i : Fin r ↦ ((h (i.castLE hrM)).action, (h (i.castLE hrM)).feedback),
      fun j : Fin (M - r) ↦ (h ⟨r + j, by omega⟩).action) :
        (Fin r → α × ℝ) × (Fin (M - r) → α))) ⁻¹' B
  have hB' : MeasurableSet B' := measurableSet_preimage (by fun_prop) hB
  have hpre : batchObs IT.action IT.feedback r M ⁻¹' B = IT.hist M ⁻¹' B' := rfl
  rw [← Measure.map_apply (measurable_batchObs r M) hB, hlaw,
    Measure.map_apply (measurable_batchObs r M) hB, hpre,
    ← Measure.map_apply (IT.measurable_hist M) hB']
  simp_rw [hexp]
  rw [← setLIntegral_map hB' hwm (IT.measurable_hist M), ← withDensity_apply _ hB']
  exact P000.withDensity_map_hist_le_of_withDensity alg hw hfb M B'

/-- The density used in the frozen statements of P014, `dP/dρ` at the arm `a` and `1` at the other
arms, is a density of a bandit with respect to another one that differs at `a` only. -/
lemma eq_withDensity_update_rnDeriv [DecidableEq α] {κ κ' : Kernel α ℝ} {a : α} {P ρ : Measure ℝ}
    [IsFiniteMeasure P] [IsFiniteMeasure ρ] (hκ : κ a = P) (hκ' : κ' a = ρ)
    (h : ∀ c ≠ a, κ c = κ' c) (hP : P ≪ ρ) (c : α) :
    κ c = (κ' c).withDensity fun y ↦
      (Function.update (fun _ _ ↦ 1) a (fun y ↦ (P.rnDeriv ρ y).toNNReal) c y : ℝ≥0) := by
  rcases eq_or_ne c a with rfl | hc
  · simp only [Function.update_self, hκ, hκ']
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq P ρ hP]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top P ρ] with y hy
    exact (ENNReal.coe_toNNReal hy.ne).symm
  · simp only [Function.update_of_ne hc, h c hc, ENNReal.coe_one]
    exact withDensity_one.symm

omit [MeasurableSpace α] in
/-- The densities of `eq_withDensity_update_rnDeriv` are measurable. -/
lemma measurable_update_rnDeriv [DecidableEq α] (a : α) (P ρ : Measure ℝ) (c : α) :
    Measurable (Function.update (fun _ _ ↦ (1 : ℝ≥0)) a
      (fun y ↦ (P.rnDeriv ρ y).toNNReal) c) := by
  rcases eq_or_ne c a with rfl | hc
  · simpa using (Measure.measurable_rnDeriv P ρ).ennreal_toNNReal
  · simp [Function.update_of_ne hc, measurable_const]

end Aux

/-- [INC-P014, Lemma `lem:change`] In the setting of Definition `def:Q`, for `ρ ∈ {ρ⁻, ρ⁺}` and
every event `F` that depends on the actions of the first `t_{q+1}` rounds only,
`E_𝐐[1_F e^{-Λ^ρ}] ≤ P_{ν^ρ}(F)`; and `(N_a(t_ℓ), N_a(t_{ℓ+1}))` has the same law under `𝐐` and
under `P_ν`. The hypothesis `ℓ ≥ 1` is not used. -/
@[nolint unusedArguments]
theorem change_of_measure {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) (G : Measure ℝ) (hG : G ∈ unitLaws)
    (hGmean : ∫ x, x ∂G = ⨆ b, ∫ y, id y ∂(ν b))
    (hGtilt : ∃ (f : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable f ∧
      G = (ν a).withDensity f + cG • Measure.dirac 1 ∧
      ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ f y ∧ f y ≤ ENNReal.ofReal (Real.exp C))
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {ℓ q : ℕ} (_hℓ : 1 ≤ ℓ) (hq : ℓ < q)
    (νG : Kernel α ℝ) [IsMarkovKernel νG]
    (hνG : νG = Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a G))
    (ρ : Measure ℝ)
    (hρ : ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0 ∨
      ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1)
    (νρ : Kernel α ℝ) [IsMarkovKernel νρ]
    (hνρ : νρ = Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a ρ))
    {Λ : (ℕ → Round Unit α ℝ) → EReal}
    (hΛ : Λ = fun ω ↦
      logLikelihoodRatio IT.action IT.feedback
        (Function.update (fun _ _ ↦ 1) a fun y ↦ ((ν a).rnDeriv ρ y).toNNReal)
        (Finset.range (g.t ℓ)) ω +
      logLikelihoodRatio IT.action IT.feedback
        (Function.update (fun _ _ ↦ 1) a fun y ↦ (G.rnDeriv ρ y).toNNReal)
        (Finset.Ico (g.t ℓ) (g.t q)) ω) :
    (∀ F : Set (ℕ → Round Unit α ℝ),
      @MeasurableSet _ (MeasurableSpace.comap
        (fun ω (i : Fin (g.t (q + 1))) ↦ IT.action i ω) inferInstance) F →
      ∫⁻ ω in F, EReal.exp (-Λ ω) ∂(tiltedMeasure alg g (ℓ + 1) ν νG) ≤
        trajMeasure alg (Environment.bandit νρ) F) ∧
    (tiltedMeasure alg g (ℓ + 1) ν νG).map
        (fun ω ↦ (pullCount IT.action a (g.t ℓ) ω, pullCount IT.action a (g.t (ℓ + 1)) ω)) =
      (trajMeasure alg (Environment.bandit ν)).map
        (fun ω ↦ (pullCount IT.action a (g.t ℓ) ω, pullCount IT.action a (g.t (ℓ + 1)) ω)) := by
  have hνGa : νG a = G := by simp [hνG]
  have hνρa : νρ a = ρ := by simp [hνρ]
  have hνGc : ∀ c ≠ a, νG c = ν c := fun c hc ↦ by simp [hνG, Function.update_of_ne hc]
  have hνρc : ∀ c ≠ a, νρ c = ν c := fun c hc ↦ by simp [hνρ, Function.update_of_ne hc]
  have := hG.1
  have : IsProbabilityMeasure ρ := hνρa ▸ inferInstance
  obtain ⟨-, ⟨_, hD⟩, -⟩ := P000.boundary_tilts_mix hK ν hν ha G hG hGmean hGtilt hs
  obtain ⟨hac1, hac2, -, -⟩ := hD ρ hρ
  refine ⟨fun F hF ↦ ?_, ?_⟩
  · rw [hΛ]
    exact setLIntegral_exp_neg_logLikelihoodRatio_le g hb hq.le
      (measurable_update_rnDeriv a (ν a) ρ) (measurable_update_rnDeriv a G ρ)
      (eq_withDensity_update_rnDeriv rfl hνρa (fun c hc ↦ (hνρc c hc).symm) hac1)
      (eq_withDensity_update_rnDeriv hνGa hνρa
        (fun c hc ↦ (hνGc c hc).trans (hνρc c hc).symm) hac2)
      (comap_action_le_comap_batchObs (g.strictMono.monotone (Nat.le_succ q)) F hF)
  · have hmono : g.t ℓ ≤ g.t (ℓ + 1) := g.strictMono.monotone (Nat.le_succ ℓ)
    have hlaw : (tiltedMeasure alg g (ℓ + 1) ν νG).map
        (batchObs IT.action IT.feedback (g.t ℓ) (g.t (ℓ + 1))) =
        (trajMeasure alg (Environment.bandit ν)).map
          (batchObs IT.action IT.feedback (g.t ℓ) (g.t (ℓ + 1))) :=
      P012.map_batchObs_eq alg hmono (fun n hn ↦ by simp [hn])
        fun n hn ↦ hb.seesRewardsUpTo_of_lt hn
    have hN : Measurable[MeasurableSpace.comap
        (batchObs IT.action IT.feedback (g.t ℓ) (g.t (ℓ + 1))) inferInstance]
        fun ω : ℕ → Round Unit α ℝ ↦
          (pullCount IT.action a (g.t ℓ) ω, pullCount IT.action a (g.t (ℓ + 1)) ω) :=
      ((measurable_comap_action_pullCount a hmono).prodMk
        (measurable_comap_action_pullCount a le_rfl)).mono
          (comap_action_le_comap_batchObs hmono) le_rfl
    have hN' := hN.mono (measurable_batchObs (α := α) _ _).comap_le le_rfl
    refine Measure.ext fun S hS ↦ ?_
    obtain ⟨B, hB, hBS⟩ := hN hS
    rw [Measure.map_apply hN' hS, Measure.map_apply hN' hS, ← hBS,
      ← Measure.map_apply (measurable_batchObs _ _) hB, hlaw,
      Measure.map_apply (measurable_batchObs _ _) hB]

end Incognita.P014
