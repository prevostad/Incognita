/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P021.LowerBound
public import Incognita.P021.SuboptimalArm

/-! # P021: one inequality for the pulls of Robust-Transfer

[INC-P021, proof of Theorem `thm:main`(ii) and (iii), Steps 2 and 3] (paper
`P021-price-of-unknown-drift`). Every learner with the property `IsRobustTransfer β` is run on the
stacks, where lem:best and lem:sub hold, and their bounds are added.

## Main statements

* `exists_rule_of_isRobustTransfer`: a Robust-Transfer is given by choice functions of
  Robust-Transfer (the sampling functions are corrected on a null set); `sourceGame_eq_map_stack`:
  its game at every horizon is the image of one probability space.
* `exists_perturbation` (Step 2): the choice of `ε` and `η`.
* `exists_pulls_le` (Step 3, eq:one): the number of pulls is at most `(D_a(c_T) + ζ) log T` plus a
  variable `Y_T`, bounded almost surely in `T` and of expectation `O(T^b)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter LMLExplore.Bandits Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal Topology

namespace Incognita.P021

/-! ### Robust-Transfer on the stacks -/

section Rule

variable {α σ : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype σ] {β : α → (σ → ℝ) → ℝ}

/-- Every Robust-Transfer is given by choice functions of Robust-Transfer: the sampling functions of
its policy are replaced, on a null set of the randomisation, by those of a fixed rule. -/
lemma exists_rule_of_isRobustTransfer [Nonempty α] (hβ : IsRobustnessProfile β)
    {π : PriorDataAlgorithm (Source (α × σ)) α} (hπ : IsRobustTransfer β π) :
    ∃ f : (n : ℕ) → Source (α × σ) × (ℕ → unitInterval) × (Fin n → α × ℝ) → α,
      (∀ n, Measurable (f n)) ∧ IsRobustTransferRule β f ∧
      ∀ (P : Measure (Source (α × σ))) [IsProbabilityMeasure P] (ν : Kernel α ℝ)
        [IsMarkovKernel ν] (T : ℕ), priorGame P ν π T =
          (priorStackMeasure P
            (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) ν).map
              fun x ↦ (x.1, priorStackHist f T x) := by
  classical
  choose F hFm hF using fun n ↦ Kernel.exists_measurable_map_eq_unitInterval (π.policy n)
  obtain ⟨g, hgm, hg⟩ := exists_isRobustTransferRule (𝒱 := Unit) hβ
  -- the arms that the rule allows
  let S : (n : ℕ) → Source (α × σ) × (Fin n → α × ℝ) → Set α := fun n x ↦
    {a | (n < Fintype.card α → onlineCount a x.2 = 0) ∧
      (Fintype.card α ≤ n → ∀ b, robustIndex β n x b ≤ robustIndex β n x a)}
  have hS : ∀ n, MeasurableSet {p : (Source (α × σ) × (Fin n → α × ℝ)) × α | p.2 ∈ S n p.1} :=
    fun n ↦ by
      have h : {p : (Source (α × σ) × (Fin n → α × ℝ)) × α | p.2 ∈ S n p.1} =
          ⋃ a, {x | a ∈ S n x} ×ˢ {a} := by
        ext ⟨x, a⟩
        simp
      rw [h]
      refine .iUnion fun a ↦ .prod ?_ (measurableSet_singleton a)
      by_cases hn : n < Fintype.card α
      · simp only [S, hn, hn.not_ge, true_imp_iff, false_imp_iff, and_true, Set.mem_ofPred_eq]
        exact ((measurable_onlineCount a).comp measurable_snd) (measurableSet_singleton 0)
      · have h1 : {x | a ∈ S n x} = ⋂ b, {x | robustIndex β n x b ≤ robustIndex β n x a} := by
          ext x
          simp [S, hn, not_lt.1 hn]
        rw [h1]
        exact .iInter fun b ↦ measurableSet_le (measurable_robustIndex hβ n b)
          (measurable_robustIndex hβ n a)
  have hpol : ∀ n x, π.policy n x (S n x) = 1 := fun n x ↦ by
    by_cases hn : n < Fintype.card α
    · simpa only [S, hn, hn.not_ge, true_imp_iff, false_imp_iff, and_true] using (hπ n x).1 hn
    · simpa only [S, hn, not_lt.1 hn, true_imp_iff, false_imp_iff, true_and] using
        (hπ n x).2 (not_lt.1 hn)
  let F' : (n : ℕ) → Source (α × σ) × (Fin n → α × ℝ) → unitInterval → α := fun n x u ↦
    if F n x u ∈ S n x then F n x u else g n (x.1, (), x.2)
  have hF'm : ∀ n, Measurable (Function.uncurry (F' n)) := fun n ↦
    Measurable.ite ((measurable_fst.prodMk (hFm n)) (hS n)) (hFm n) ((hgm n).comp (by fun_prop))
  have hF' : ∀ n x, (volume : Measure unitInterval).map (F' n x) = π.policy n x := fun n x ↦ by
    have := π.isMarkovKernel_policy n
    rw [← hF n x]
    refine Measure.map_congr ?_
    have hm : Measurable (F n x) := (hFm n).comp measurable_prodMk_left
    have h1 : ∀ᵐ c ∂((volume : Measure unitInterval).map (F n x)), c ∈ S n x := by
      rw [hF n x]
      exact (prob_compl_eq_zero_iff (Set.toFinite _).measurableSet).2 (hpol n x)
    filter_upwards [ae_of_ae_map hm.aemeasurable h1] with u hu
    exact ite_eq_left hu
  refine ⟨fun n p ↦ F' n (p.1, p.2.2) (p.2.1 n), fun n ↦ (hF'm n).comp
    ((measurable_fst.prodMk measurable_snd.snd).prodMk
      ((measurable_pi_apply n).comp measurable_snd.fst)), fun n s v h ↦ ?_,
    fun P _ ν _ T ↦ P016.priorGame_eq_map_priorStackHist_of_map_eq hF'm hF' P ν T⟩
  change F' n (s, h) (v n) ∈ S n (s, h)
  by_cases hu : F n (s, h) (v n) ∈ S n (s, h)
  · rwa [show F' n (s, h) (v n) = F n (s, h) (v n) from ite_eq_left hu]
  · rw [show F' n (s, h) (v n) = g n (s, (), h) from ite_eq_right hu]
    exact hg n s () h

omit [Fintype α] [Fintype σ] in
/-- The data of the horizon `T` are a measurable function of the stacks. -/
lemma measurable_stack_data [Finite α]
    {f : (n : ℕ) → Source (α × σ) × (ℕ → unitInterval) × (Fin n → α × ℝ) → α}
    (hfm : ∀ n, Measurable (f n)) {N : SourceSpace (α × σ) → α × σ → ℕ} (hN : Measurable N)
    (T : ℕ) : Measurable fun ω : SourceSpace (α × σ) × (ℕ → unitInterval) × (α → ℕ → ℝ) ↦
      (sourceData N ω.1, priorStackHist f T (sourceData N ω.1, ω.2)) :=
  ((measurable_sourceData hN).comp measurable_fst).prodMk
    ((P016.measurable_priorStackHist hfm T).comp
      (((measurable_sourceData hN).comp measurable_fst).prodMk measurable_snd))

omit [Fintype α] [Fintype σ] in
/-- The games at all the horizons are the images of one probability space, that of the source
stacks, of the randomisation and of the target stacks. -/
lemma sourceGame_eq_map_stack [Finite α] [MeasurableSpace σ]
    {π : PriorDataAlgorithm (Source (α × σ)) α}
    {f : (n : ℕ) → Source (α × σ) × (ℕ → unitInterval) × (Fin n → α × ℝ) → α}
    (hfm : ∀ n, Measurable (f n)) {ν : Kernel α ℝ} [IsMarkovKernel ν]
    {ν' : Kernel (α × σ) ℝ} [IsMarkovKernel ν']
    (h : ∀ (P : Measure (Source (α × σ))) [IsProbabilityMeasure P] (T : ℕ), priorGame P ν π T =
      (priorStackMeasure P (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) ν).map
        fun x ↦ (x.1, priorStackHist f T x)) {ρ : ℕ → SourceSpace (α × σ) → α × σ → ℕ}
    (hρ : ∀ T, Measurable (ρ T)) (T : ℕ) : sourceGame ν' ρ ν (fun _ ↦ π) T =
      (priorStackMeasure (sourceMeasure ν')
        (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) ν).map fun ω ↦
          (sourceData (ρ T) ω.1, priorStackHist f T (sourceData (ρ T) ω.1, ω.2)) := by
  rw [sourceGame, h, P016.priorStackMeasure_sourceLaw ν' (hρ T), Measure.map_map
    (measurable_fst.prodMk (P016.measurable_priorStackHist hfm T))
    ((measurable_sourceData (hρ T)).prodMap measurable_id)]
  rfl

end Rule

/-! ### The choice of `ε` and `η` -/

section Choice

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {M : ℕ}
  {β : α → (Fin M → ℝ) → ℝ} {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ} {a : α}

/-- [INC-P021, proof of Theorem `thm:main`(ii), Step 2, and the constants of Step 3] For every
`ζ > 0` there are `ε` and `η`, allowed in lem:best and lem:sub, such that
`Φ_{ε,η}(c)/(𝒦_inf(ν_a, μ⋆ - 2ε) - η) ≤ D_a(c) + ζ` for the `c` of lem:constant (d), and
`1/(𝒦_inf(ν_a, μ⋆ - 2ε) - η) ≤ 2/𝒦_a`. -/
lemma exists_perturbation (hK : 2 ≤ Fintype.card α) (hM : 1 ≤ M) (hβ : IsRobustnessProfile β)
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) (ha : (ν a)[id] < bestMean ν)
    {J : Finset (Fin M)}
    (hJ : ∀ i ∈ J, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)) {ζ B : ℝ} (hζ : 0 < ζ)
    (hB : 0 < B) :
    ∃ ε η : ℝ, ε ∈ Set.Ioc (0 : ℝ) (1 / 2) ∧ ε < bestMean ν ∧ (ν a)[id] < bestMean ν - 2 * ε ∧
      0 < η ∧ η < (dInf unitLaws (ν a) (bestMean ν - 2 * ε)).toReal ∧
      1 / ((dInf unitLaws (ν a) (bestMean ν - 2 * ε)).toReal - η) ≤
        2 / (dInf unitLaws (ν a) (bestMean ν)).toReal ∧
      ∀ c, 0 ≤ c → (∀ i ∉ J, c i ≤ B) → perturbedRobustConstant β ν ν' a ε η c /
        ((dInf unitLaws (ν a) (bestMean ν - 2 * ε)).toReal - η) ≤
          robustConstant β ν ν' a c + ζ := by
  have hμ1 : 0 < 1 - bestMean ν := sub_pos.2 hνν'.2.2
  have hμ0 := bestMean_pos hνν' ha
  have := hνν'.1.1
  have hP : ν a ∈ unitLaws := ⟨inferInstance, hνν'.1.2 a⟩
  obtain ⟨Ka, hKa⟩ : ∃ Ka, Ka = (dInf unitLaws (ν a) (bestMean ν)).toReal := ⟨_, rfl⟩
  have hKa0 : 0 < Ka := hKa ▸ toReal_dInf_bestMean_pos hνν'.1 hνν'.2.2 ha
  obtain ⟨z, hz0, hz1, hzζ⟩ : ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ 3 * z ≤ ζ * Ka :=
    ⟨min 1 (ζ * Ka / 3), by positivity, min_le_left _ _, by
      linarith [min_le_right 1 (ζ * Ka / 3)]⟩
  obtain ⟨ε₀, η₀, hε₀, -, hη₀, H⟩ := constant_perturbed hK hM hβ hνν' ha hJ hz0 hB
  have hgap : 0 < bestMean ν - (ν a)[id] := sub_pos.2 ha
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ 1 / 2 ∧
      4 * ε ≤ bestMean ν - (ν a)[id] ∧ 2 * ε / (1 - bestMean ν) ≤ Ka * z / 4 := by
    refine ⟨min ε₀ (min (1 / 2) (min ((bestMean ν - (ν a)[id]) / 4)
      (Ka * z * (1 - bestMean ν) / 8))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_, ?_⟩
    · linarith [((min_le_right ε₀ _).trans (min_le_right (1 / 2) _)).trans
        (min_le_left ((bestMean ν - (ν a)[id]) / 4) (Ka * z * (1 - bestMean ν) / 8))]
    · rw [div_le_iff₀ hμ1]
      linarith [((min_le_right ε₀ _).trans (min_le_right (1 / 2) _)).trans
        (min_le_right ((bestMean ν - (ν a)[id]) / 4) (Ka * z * (1 - bestMean ν) / 8))]
  have hm0 := (mean_mem_Icc hνν'.1 a).1
  have h1 := BatchedBandits.dInf_unitLaws_sub_le_of_le hP (ε := 2 * ε) (by positivity) hνν'.2.2
  obtain ⟨Kx, hKx⟩ : ∃ Kx, Kx = (dInf unitLaws (ν a) (bestMean ν - 2 * ε)).toReal := ⟨_, rfl⟩
  rw [← hKa, ← hKx] at h1
  have hη : 0 < min η₀ (Ka * z / 4) := by positivity
  have hη2 := min_le_right η₀ (Ka * z / 4)
  refine ⟨ε, min η₀ (Ka * z / 4), ⟨hε, hε2⟩, by linarith, by linarith, hη, ?_⟩
  simp only [← hKx, ← hKa]
  have hκ : Ka * (1 - z / 2) ≤ Kx - min η₀ (Ka * z / 4) := by linarith
  have hκ2 : Ka / 2 ≤ Kx - min η₀ (Ka * z / 4) := by nlinarith
  have hκ0 : 0 < Kx - min η₀ (Ka * z / 4) := by linarith
  refine ⟨by linarith, ?_, fun c hc hcB ↦ ?_⟩
  · rw [div_le_div_iff₀ hκ0 hKa0]
    linarith
  · have h2 := H ε ⟨hε, hε1⟩ _ ⟨hη, min_le_left _ _⟩ c hc hcB
    have h3 := mul_robustConstant_nonneg hνν' ha hβ hc
    have h4 : Ka * robustConstant β ν ν' a c ≤ 1 := by
      have := mul_le_mul_of_nonneg_left
        (robustConstant_le (ν' := ν') hβ hμ0.le hνν'.2.2.le a hc) hKa0.le
      rwa [← hKa, mul_inv_cancel₀ hKa0.ne'] at this
    rw [← hKa] at h2 h3
    have h5 : 0 ≤ robustConstant β ν ν' a c := nonneg_of_mul_nonneg_right h3 hKa0
    rw [div_le_iff₀ hκ0]
    refine h2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hκ (by positivity)))
    have h6 : (robustConstant β ν ν' a c + ζ) * (Ka * (1 - z / 2)) =
        (Ka * robustConstant β ν ν' a c + ζ * Ka) * (1 - z / 2) := by ring
    rw [h6]
    nlinarith

end Choice

/-! ### The inequality -/

section Pulls

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] {M : ℕ}
  {β : α → (Fin M → ℝ) → ℝ} {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}

/-- `E[τ] < ∞` for the stack `y ↦ y` of a law on `[0, 1]` [INC-P021, Lemma `lem:typical`]. -/
lemma lintegral_lastUnderestimate_lt_top {P : Measure ℝ} (hP : P ∈ unitLaws) {x η : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hη : 0 < η) :
    ∫⁻ y, (lastUnderestimate P x η y : ℝ≥0∞) ∂(Measure.infinitePi fun _ : ℕ ↦ P) < ∞ :=
  have := hP.1
  (false_mean_evidence hP (fun n ↦ (measurePreserving_eval_infinitePi (fun _ ↦ P) n).hasLaw)
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id) hx hη).2

/-- [INC-P021, proof of Theorem `thm:main`(ii) and (iii), eq:one] **One inequality for the pulls of
Robust-Transfer.** On the stacks, for almost every run and every `T > K`, the number of pulls of a
suboptimal arm `a` is at most `(2/𝒦_a) log T + Y_T`, and at most `(D_a(c_T) + ζ) log T + Y_T` when
`c_{T,i} ≤ B` for `i ∉ J`. Here `Y_T` is at most a finite variable `G` that does not depend on `T`,
and `E[Y_T] = O(T^b)`. -/
lemma exists_pulls_le (hK : 2 ≤ Fintype.card α) (hM : 1 ≤ M) (hβ : IsRobustnessProfile β)
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {j : α} (hj : (ν j)[id] = bestMean ν)
    (hβj : β j (meanDrift ν ν' j) < 1) {a : α} (ha : (ν a)[id] < bestMean ν)
    {J : Finset (Fin M)}
    (hJ : ∀ i ∈ J, NoJumpAt (β a) i (max (bestMean ν - (ν' (a, i))[id]) 0)) {ζ B : ℝ} (hζ : 0 < ζ)
    (hB : 0 < B) {𝒱 : Type*} [MeasurableSpace 𝒱] (Q : Measure 𝒱) [IsProbabilityMeasure Q]
    {f : (n : ℕ) → Source (α × Fin M) × 𝒱 × (Fin n → α × ℝ) → α} (hfm : ∀ n, Measurable (f n))
    (hf : IsRobustTransferRule β f) {ρ : ℕ → SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (hρ : ∀ T, Measurable (ρ T)) :
    let P := priorStackMeasure (sourceMeasure ν') Q ν
    let n : ℕ → SourceSpace (α × Fin M) × 𝒱 × (α → ℕ → ℝ) → ℝ≥0∞ := fun T ω ↦
      onlineCount a (priorStackHist f T (sourceData (ρ T) ω.1, ω.2))
    ∃ (G : SourceSpace (α × Fin M) × 𝒱 × (α → ℕ → ℝ) → ℝ≥0∞)
      (Y : ℕ → SourceSpace (α × Fin M) × 𝒱 × (α → ℕ → ℝ) → ℝ≥0∞) (D : ℝ), 0 ≤ D ∧
      Measurable G ∧ (∀ᵐ ω ∂P, G ω < ∞) ∧ (∀ᵐ ω ∂P, ∀ T, Y T ω ≤ G ω) ∧
      (∀ T : ℕ, 1 ≤ T → ∫⁻ ω, Y T ω ∂P ≤
        ENNReal.ofReal (D * (T : ℝ) ^ β j (meanDrift ν ν' j))) ∧
      ∀ᵐ ω ∂P, ∀ T : ℕ, Fintype.card α < T →
        n T ω ≤ ENNReal.ofReal (2 / (dInf unitLaws (ν a) (bestMean ν)).toReal * Real.log T) +
          Y T ω ∧
        ((∀ i ∉ J, ρ T ω.1 (a, i) / Real.log T ≤ B) →
          n T ω ≤ ENNReal.ofReal ((robustConstant β ν ν' a
            (fun i ↦ ρ T ω.1 (a, i) / Real.log T) + ζ) * Real.log T) + Y T ω) := by
  intro P n
  have hν := hνν'.1
  have hν' := hνν'.2.1
  have := hν.1
  have := hν'.1
  obtain ⟨ε, η, hε, hεμ, haε, hη, hηa, hκ2, hΦ⟩ := exists_perturbation hK hM hβ hνν' ha hJ hζ hB
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (dInf unitLaws (ν a) (bestMean ν - 2 * ε)).toReal - η := ⟨_, rfl⟩
  rw [← hκ] at hκ2
  simp only [← hκ] at hΦ
  have hκ0 : 0 < κ := by rw [hκ]; exact sub_pos.2 hηa
  have hx : bestMean ν - 2 * ε ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨((mean_mem_Icc hν a).1.trans_lt haε).le, by linarith [hνν'.2.2, hε.1]⟩
  have hb0 := (hβ.mem_Icc j _ (meanDrift_mem_Icc hν hν' j)).1
  obtain ⟨b, hb⟩ : ∃ b, b = β j (meanDrift ν ν' j) := ⟨_, rfl⟩
  rw [← hb] at hβj hb0 ⊢
  have h1b : 0 < 1 - b := sub_pos.2 hβj
  obtain ⟨W, hWm, -, -, hW⟩ := best_arm_index hK hM hβ hνν' hj hb hβj hε hεμ rfl rfl
  have hW := hW Q f hfm hf
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ℝ, ∀ T : ℕ, ∫⁻ ω, (((Finset.Ico (Fintype.card α) T).filter fun t ↦
      robustIndex β t (sourceData (ρ T) ω.1, priorStackHist f t (sourceData (ρ T) ω.1, ω.2.1,
        ω.2.2)) j < bestMean ν - ε).card : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (D₀ * (T : ℝ) ^ b) :=
    ⟨_, fun T ↦ (hW (ρ T) (hρ T)).2.2 T⟩
  -- the variables of lem:sub, which do not depend on `T`
  let Ξ : SourceSpace (α × Fin M) × 𝒱 × (α → ℕ → ℝ) → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal (Real.log (1 / (1 - bestMean ν))) * (∑ i, (lastUnderestimate (ν' (a, i))
      (bestMean ν - 2 * ε) η (ω.1.2 (a, i)) : ℝ≥0∞)) / ENNReal.ofReal κ +
      lastUnderestimate (ν a) (bestMean ν - 2 * ε) η (ω.2.2 a) + 2
  have hmp := measurePreserving_arm_stacks Q ν ν' a
  have hτm : ∀ {R : Measure ℝ}, R ∈ unitLaws →
      Measurable fun y ↦ (lastUnderestimate R (bestMean ν - 2 * ε) η y : ℝ≥0∞) := fun hR ↦
    (measurable_of_countable _).comp (measurable_lastUnderestimate hR hx.2 η)
  have hPa : ν a ∈ unitLaws := ⟨inferInstance, hν.2 a⟩
  have hmi : ∀ i, MeasurePreserving (fun ω : SourceSpace (α × Fin M) × 𝒱 × (α → ℕ → ℝ) ↦
      ω.1.2 (a, i)) P (Measure.infinitePi fun _ : ℕ ↦ ν' (a, i)) := fun i ↦
    ((measurePreserving_eval_infinitePi
      (fun i : Fin M ↦ Measure.infinitePi fun _ : ℕ ↦ ν' (a, i)) i).comp
        measurePreserving_snd).comp hmp
  have hma : MeasurePreserving (fun ω : SourceSpace (α × Fin M) × 𝒱 × (α → ℕ → ℝ) ↦ ω.2.2 a) P
      (Measure.infinitePi fun _ : ℕ ↦ ν a) := measurePreserving_fst.comp hmp
  have hmi' : ∀ i, Measurable fun ω : SourceSpace (α × Fin M) × 𝒱 × (α → ℕ → ℝ) ↦
      (lastUnderestimate (ν' (a, i)) (bestMean ν - 2 * ε) η (ω.1.2 (a, i)) : ℝ≥0∞) := fun i ↦
    (hτm (source_mem_unitLaws hνν' a i)).comp (hmi i).measurable
  have hma' : Measurable fun ω : SourceSpace (α × Fin M) × 𝒱 × (α → ℕ → ℝ) ↦
      (lastUnderestimate (ν a) (bestMean ν - 2 * ε) η (ω.2.2 a) : ℝ≥0∞) :=
    (hτm hPa).comp hma.measurable
  have hsm : Measurable fun ω : SourceSpace (α × Fin M) × 𝒱 × (α → ℕ → ℝ) ↦
      ∑ i, (lastUnderestimate (ν' (a, i)) (bestMean ν - 2 * ε) η (ω.1.2 (a, i)) : ℝ≥0∞) :=
    Finset.measurable_sum _ fun i _ ↦ hmi' i
  have hΞm : Measurable Ξ :=
    (((hsm.const_mul _).div_const _).add hma').add_const _
  have hΞ : ∫⁻ ω, Ξ ω ∂P ≠ ∞ := by
    have h1 : ∫⁻ ω, (lastUnderestimate (ν a) (bestMean ν - 2 * ε) η (ω.2.2 a) : ℝ≥0∞) ∂P ≠ ∞ := by
      rw [hma.lintegral_comp (hτm hPa)]
      exact (lintegral_lastUnderestimate_lt_top hPa hx hη).ne
    have h2 : ∫⁻ ω, ∑ i, (lastUnderestimate (ν' (a, i)) (bestMean ν - 2 * ε) η
        (ω.1.2 (a, i)) : ℝ≥0∞) ∂P ≠ ∞ := by
      rw [lintegral_finsetSum _ fun i _ ↦ hmi' i]
      refine ENNReal.sum_ne_top.2 fun i _ ↦ ?_
      rw [(hmi i).lintegral_comp (hτm (source_mem_unitLaws hνν' a i))]
      exact (lintegral_lastUnderestimate_lt_top (source_mem_unitLaws hνν' a i) hx hη).ne
    simp only [Ξ, div_eq_mul_inv]
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ hma',
      lintegral_mul_const _ (hsm.const_mul _),
      lintegral_const_mul _ hsm, lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2)
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hκ0).ne'), h1⟩, ENNReal.ofNat_ne_top⟩
  let Fc : ℕ → SourceSpace (α × Fin M) × 𝒱 × (α → ℕ → ℝ) → ℝ≥0∞ := fun T ω ↦
    (((Finset.Ico (Fintype.card α) T).filter fun t ↦ robustIndex β t (sourceData (ρ T) ω.1,
      priorStackHist f t (sourceData (ρ T) ω.1, ω.2.1, ω.2.2)) j < bestMean ν - ε).card : ℝ≥0∞)
  refine ⟨fun ω ↦ Ξ ω + ENNReal.ofReal (Real.exp (W (ω.2.2 j, fun i ↦ ω.1.2 (j, i)) / (1 - b))),
    fun T ω ↦ Ξ ω + Fc T ω, (∫⁻ ω, Ξ ω ∂P).toReal + max D₀ 0, by positivity,
    hΞm.add (by fun_prop), ?_, ?_, fun T hT ↦ ?_, ?_⟩
  · filter_upwards [ae_lt_top hΞm hΞ] with ω hω
    exact ENNReal.add_lt_top.2 ⟨hω, ENNReal.ofReal_lt_top⟩
  · filter_upwards [ae_all_iff.2 fun T ↦ (hW (ρ T) (hρ T)).2.1] with ω hω T
    refine add_le_add le_rfl ?_
    simp only [Fc]
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hω T T)
  · have hT1 : (1 : ℝ) ≤ (T : ℝ) ^ b := Real.one_le_rpow (by exact_mod_cast hT) hb0
    rw [lintegral_add_left hΞm, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ((ENNReal.ofReal_toReal hΞ).symm.le.trans (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_right ENNReal.toReal_nonneg hT1))) ((hD₀ T).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
  · have hsrc : ∀ᵐ ω ∂P, ω.1 ∈ unitSourceSpace (α × Fin M) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_mem_unitSourceSpace hν'.2)
    have htgt : ∀ᵐ ω ∂P, ∀ k l, ω.2.2 k l ∈ Set.Icc (0 : ℝ) 1 := by
      refine ae_all_iff.2 fun k ↦ ae_all_iff.2 fun l ↦ ?_
      have h := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν k) l).comp
        (P016.measurePreserving_stack_priorStackMeasure (sourceMeasure ν') Q ν k)
      exact h.quasiMeasurePreserving.ae (hν.2 k)
    filter_upwards [hsrc, htgt] with ω hω1 hω2 T hT
    have h1 := suboptimal_arm_pulls hK hM hβ hνν' hj hε.1 haε hη hηa hfm hf (hρ T) hω1 ω.2.1 hω2 hT
    have hL : 0 ≤ Real.log T := Real.log_natCast_nonneg T
    have hc : (0 : Fin M → ℝ) ≤ fun i ↦ ρ T ω.1 (a, i) / Real.log T := fun i ↦
      div_nonneg (Nat.cast_nonneg _) hL
    have h2 := perturbedRobustConstant_mem_Icc (ν := ν) hβ hν' hνν'.2.2.le a hε.1.le
      (by linarith [hx.1]) hη.le hc
    rw [← hκ, ENNReal.add_div, ← ENNReal.ofReal_div_of_pos hκ0] at h1
    have h3 : n T ω ≤ ENNReal.ofReal (perturbedRobustConstant β ν ν' a ε η
        (fun i ↦ ρ T ω.1 (a, i) / Real.log T) * Real.log T / κ) + (Ξ ω + Fc T ω) :=
      h1.trans_eq (by simp only [Ξ, Fc, add_assoc])
    refine ⟨h3.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl), fun hcB ↦
      h3.trans (add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl)⟩
    · rw [mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hκ2) hL
      exact div_le_div_of_nonneg_right h2.2 hκ0.le
    · rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (hΦ _ hc hcB) hL

end Pulls

end Incognita.P021
