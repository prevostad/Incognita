/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.TwoAhead
public import Incognita.P012.Typical

/-! # P012, Lemma `lem:fluct`: the last batch counts by its divergences to both instances

Proof of the frozen statement `Incognita.Statements.P012.last_batch_both_instances`
[INC-P012, Lemma `lem:fluct`], with exactly its type. The route is the paper's:

* `measureReal_le_of_logLikelihoodRatio_le` (Steps 3 and 4, at a fixed `ℓ`): an event `U` on the
  counts at `t_{ℓ-1}` and `t_ℓ` has the same probability under `P_θ` and under the tilted measure
  `𝐐_ℓ`; where the log-likelihood ratios against two instances are at most `s`, it costs a factor
  `e^s` to pass from `𝐐_ℓ` to either of them, and the next batch goes wrong under one of the two;
* `eventually_measureReal_forall_sum_le` (the goal of the paper's proof): the probability that the
  costs of explaining the observations by the two instances are both at most
  `(1 - ε) log t_{ℓ+1}` tends to `0`;
* `last_batch_both_instances`: Step 5, for the two instances `θ` and `λ`.

The paper splits on the pulls of `a = a⋆(θ)` in the batch `ℓ + 1`; here the split is on
`t_{ℓ+1} ≤ 2 N_a(t_{ℓ+1})`, as in `Incognita.P012.two_batches_ahead`, so that the length of the
batch, hence the hypothesis `x > 1`, does not enter. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter
open Incognita.BatchedBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P012

/-- The count of an arm at a round `t ≤ M = t_{ℓ+1}` is a measurable function of the observations
`O_ℓ`, which contain the actions of the first `M` rounds. -/
lemma measurable_comap_pullCount_of_le {α Ω : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} (c : α) (r : ℕ) {t M : ℕ}
    (ht : t ≤ M) : Measurable[MeasurableSpace.comap (batchObs A Y r M) inferInstance]
      (pullCount A c t) := by
  have h : pullCount A c t = fun ω ↦ ∑ s ∈ Finset.range t, if A s ω = c then 1 else 0 :=
    funext fun ω ↦ pullCount_eq_sum c t ω
  rw [h]
  refine Finset.measurable_fun_sum _ fun s hs ↦ ?_
  have hsM : s < M := (Finset.mem_range.1 hs).trans_le ht
  have hi : Measurable fun a : α ↦ if a = c then 1 else 0 :=
    Measurable.ite (measurableSet_singleton c) measurable_const measurable_const
  rcases lt_or_ge s r with hsr | hsr
  · exact (hi.comp ((measurable_pi_apply (⟨s, hsr⟩ : Fin r)).comp measurable_fst).fst).comp
      (comap_measurable (batchObs A Y r M))
  · have hA : (fun ω ↦ if A s ω = c then 1 else 0) = (fun a : α ↦ if a = c then 1 else 0) ∘
        (fun y : (Fin r → α × ℝ) × (Fin (M - r) → α) ↦ y.2 ⟨s - r, by omega⟩) ∘
          batchObs A Y r M := by
      funext ω
      simp [batchObs, Nat.add_sub_cancel' hsr]
    rw [hA]
    exact hi.comp (((measurable_pi_apply _).comp measurable_snd).comp
      (comap_measurable (batchObs A Y r M)))

section Setting

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- **The change of measure of the last batch** [INC-P012, Lemma `lem:fluct`, Steps 3 and 4]. Let
`U` be the event that the counts at `t_{ℓ-1}` and `t_ℓ` are in `S`, and let `T, G ∈ σ(O_ℓ)`. If the
log-likelihood ratios against `ρ 0` and `ρ 1` are at most `s` on `U ∩ T`, then
`P_θ(U) ≤ 𝐐_ℓ(Tᶜ) + e^s (P_{ρ 1}(G) + P_{ρ 0}(Gᶜ))`. -/
lemma measureReal_le_of_logLikelihoodRatio_le {Θ : Set (Kernel α ℝ)} (hΘ : IsStructuredClass Θ)
    (g : Grid (Fintype.card α)) (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (θ l0 : Kernel α ℝ) [IsMarkovKernel θ] [IsMarkovKernel l0] (hθ : θ ∈ Θ)
    (hl0 : ∀ c, l0 c ∈ unitLaws) (hl0a : l0 (bestArm θ) = θ (bestArm θ)) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (ρ : Fin 2 → Kernel α ℝ) [∀ i, IsMarkovKernel (ρ i)] {gd hd : Fin 2 → α → ℝ → ℝ≥0}
    (hρ : ∀ i, IsTiltComparable θ l0 (ρ i) (bestArm θ) (gd i) (hd i))
    (S : Set (α → ℕ × ℕ)) {T G : Set (ℕ → Round Unit α ℝ)}
    (hT : MeasurableSet[MeasurableSpace.comap
      (batchObs IT.action IT.feedback (g.t ℓ) (g.t (ℓ + 1))) inferInstance] T)
    (hG : MeasurableSet[MeasurableSpace.comap
      (batchObs IT.action IT.feedback (g.t ℓ) (g.t (ℓ + 1))) inferInstance] G) {s : ℝ}
    (hs : ∀ ω, (fun c ↦ (pullCount IT.action c (g.t (ℓ - 1)) ω, pullCount IT.action c (g.t ℓ) ω)) ∈
      S → ω ∈ T → ∀ i, logLikelihoodRatio IT.action IT.feedback (gd i)
          (Finset.range (g.t (ℓ - 1))) ω +
        logLikelihoodRatio IT.action IT.feedback (hd i) (Finset.Ico (g.t (ℓ - 1)) (g.t ℓ)) ω ≤
          (s : EReal)) :
    (trajMeasure alg (Environment.bandit θ)).real {ω | (fun c ↦
        (pullCount IT.action c (g.t (ℓ - 1)) ω, pullCount IT.action c (g.t ℓ) ω)) ∈ S} ≤
      (tiltedMeasure alg g ℓ θ l0).real Tᶜ +
        Real.exp s * ((trajMeasure alg (Environment.bandit (ρ 1))).real G +
          (trajMeasure alg (Environment.bandit (ρ 0))).real Gᶜ) := by
  set Q := tiltedMeasure alg g ℓ θ l0
  set U := {ω : ℕ → Round Unit α ℝ | (fun c ↦
    (pullCount IT.action c (g.t (ℓ - 1)) ω, pullCount IT.action c (g.t ℓ) ω)) ∈ S} with hU
  have hr₀r : g.t (ℓ - 1) ≤ g.t ℓ := g.strictMono.monotone (Nat.sub_le ℓ 1)
  have hrM : g.t ℓ ≤ g.t (ℓ + 1) := g.strictMono.monotone (Nat.le_succ ℓ)
  have hO : ∀ r M, Measurable
      (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback r M) := fun r M ↦ by
    unfold batchObs
    fun_prop
  -- `U` is an event of `σ(O_{ℓ-1})` and of `σ(O_ℓ)`
  have hUm : ∀ r M, g.t ℓ ≤ M → MeasurableSet[MeasurableSpace.comap
      (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback r M) inferInstance] U :=
    fun r M hM ↦ by
      let _ : MeasurableSpace (ℕ → Round Unit α ℝ) := MeasurableSpace.comap
        (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback r M) inferInstance
      exact (measurable_pi_iff.2 fun c ↦
        (measurable_comap_pullCount_of_le c r (hr₀r.trans hM)).prodMk
          (measurable_comap_pullCount_of_le c r hM)) (Set.to_countable S).measurableSet
  -- `P_θ(U) = 𝐐(U)`
  have hUQ : (trajMeasure alg (Environment.bandit θ)).real U = Q.real U := by
    have hlaw := (tiltedMeasure_change_of_measure hΘ g alg hb θ l0 hθ hl0 hl0a hℓ (ρ 0) (hρ 0)
      rfl).1
    obtain ⟨B, hB, hBU⟩ := hUm (g.t (ℓ - 1)) (g.t ℓ) le_rfl
    rw [measureReal_def, measureReal_def, ← hBU, ← Measure.map_apply (hO _ _) hB, ← hlaw,
      Measure.map_apply (hO _ _) hB]
  -- the change of measure on `U ∩ T`
  have key : ∀ i F, MeasurableSet[MeasurableSpace.comap
      (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback (g.t ℓ) (g.t (ℓ + 1)))
        inferInstance] F →
      Q.real (U ∩ T ∩ F) ≤ Real.exp s * (trajMeasure alg (Environment.bandit (ρ i))).real F := by
    intro i F hF
    have hV := ((hUm _ _ hrM).inter hT).inter hF
    have h := (tiltedMeasure_change_of_measure hΘ g alg hb θ l0 hθ hl0 hl0a hℓ (ρ i) (hρ i)
      rfl).2.2.2 _ hV
    have h1 : ENNReal.ofReal (Real.exp (-s)) * Q (U ∩ T ∩ F) ≤
        trajMeasure alg (Environment.bandit (ρ i)) F := by
      rw [← setLIntegral_const]
      refine (setLIntegral_mono' ((hO _ _).comap_le _ hV) fun ω hω ↦ ?_).trans
        (h.trans (measure_mono Set.inter_subset_right))
      rw [← EReal.exp_coe, EReal.coe_neg]
      exact EReal.exp_monotone (EReal.neg_le_neg_iff.2 (hs ω hω.1.1 hω.1.2 i))
    have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos s)] at h2
    exact h2
  have hcover : U ⊆ Tᶜ ∪ (U ∩ T ∩ G ∪ U ∩ T ∩ Gᶜ) := fun ω hω ↦ by
    by_cases h1 : ω ∈ T
    · by_cases h2 : ω ∈ G
      · exact Or.inr (Or.inl ⟨⟨hω, h1⟩, h2⟩)
      · exact Or.inr (Or.inr ⟨⟨hω, h1⟩, h2⟩)
    · exact Or.inl h1
  rw [hUQ, mul_add]
  exact (measureReal_mono hcover).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl
    ((measureReal_union_le _ _).trans (add_le_add (key 1 G hG) (key 0 Gᶜ hG.compl)))))

/-- **Two instances cannot both explain the observations cheaply** [INC-P012, Lemma `lem:fluct`, the
goal of the proof]. Let the counts of `θ` be logarithmic, let the tilt `λ⁰` have `λ⁰_a = θ_a`,
`a = a⋆(θ)`, and let `ρ 0, ρ 1 ∈ Θ` give `a` the law of `θ`, with finite divergences from `θ` and
`λ⁰`, `a⋆(ρ 0) = a` and `a⋆(ρ 1) ≠ a`. Then, for every `ε > 0` and `ℓ` large, the `P_θ`-probability
that `∑_{c ≠ a} (N_c(t_{ℓ-1}) KL(θ_c, ρ_c) + M_{ℓ,c} KL(λ⁰_c, ρ_c)) ≤ (1 - ε) log t_{ℓ+1}` for both
`ρ ∈ {ρ 0, ρ 1}` is at most `ε`. -/
lemma eventually_measureReal_forall_sum_le {Θ : Set (Kernel α ℝ)} (hΘ : IsStructuredClass Θ)
    (g : Grid (Fintype.card α)) (alg : Algorithm Unit α ℝ) (hb : IsBatched alg g)
    (hc : IsConsistentAtBatchEnds alg g Θ) (θ l0 : Kernel α ℝ) [IsMarkovKernel θ]
    [IsMarkovKernel l0] (hθ : θ ∈ Θ) {c' : ℝ}
    (hlog : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ b, b ≠ bestArm θ → ∫ ω, (pullCount IT.action b (g.t ℓ) ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit θ)) ≤ c' * Real.log (g.t ℓ))
    (hl0 : ∀ c, l0 c ∈ unitLaws) (hl0a : l0 (bestArm θ) = θ (bestArm θ))
    (ρ : Fin 2 → Kernel α ℝ) (hρ : ∀ i, ρ i ∈ Θ) (hρa : ∀ i, ρ i (bestArm θ) = θ (bestArm θ))
    (hρ0 : bestArm (ρ 0) = bestArm θ) (hρ1 : bestArm (ρ 1) ≠ bestArm θ)
    (hρθ : ∀ i c, klDiv (θ c) (ρ i c) ≠ ∞) (hρl : ∀ i c, klDiv (l0 c) (ρ i c) ≠ ∞)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ in atTop, (trajMeasure alg (Environment.bandit θ)).real {ω | ∀ i,
      ∑ c ∈ Finset.univ.filter (· ≠ bestArm θ),
        ((pullCount IT.action c (g.t (ℓ - 1)) ω : ℝ) * (klDiv (θ c) (ρ i c)).toReal +
          ((pullCount IT.action c (g.t ℓ) ω : ℝ) - pullCount IT.action c (g.t (ℓ - 1)) ω) *
            (klDiv (l0 c) (ρ i c)).toReal) ≤ (1 - ε) * Real.log (g.t (ℓ + 1))} ≤ ε := by
  set a := bestArm θ with ha_def
  have : ∀ i, IsMarkovKernel (ρ i) := fun i ↦ ⟨fun c ↦ ((hΘ.1 (hρ i)).1 c).1⟩
  have hK : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  -- the constants: `P_θ(N_ℓ > C L_ℓ) ≤ ε / 3`, `ε_H C = ε / 4`, `p_T(β) < ε / 3`
  set D := Fintype.card α * |c'| + 1 with hD_def
  have hD : 0 < D := by positivity
  set C := 3 * D / ε with hC_def
  have hC : 0 < C := by positivity
  set εH := ε / (4 * C) with hεH_def
  have hεH : 0 < εH := by positivity
  obtain ⟨pT, hpT, hTb⟩ := tilted_typical_values hΘ θ l0 hθ hl0 hl0a ρ
    (fun i ↦ (hΘ.1 (hρ i)).1) hρa hρθ hρl hεH
  obtain ⟨β, hβT, hβ⟩ := (((tendsto_order.1 hpT).2 (ε / 3) (by positivity)).and
    (eventually_gt_atTop 0)).exists
  choose gd hd hgh using fun i ↦ exists_isTiltComparable (hΘ.1 (hρ i)).1 hl0a (hρa i) (hρθ i)
    (hρl i)
  -- consistency under `ρ 1` (for `a`) and `ρ 0` (for the other arms)
  obtain ⟨a0, ha0⟩ := hΘ.2 _ (hρ 0)
  obtain ⟨a1, ha1⟩ := hΘ.2 _ (hρ 1)
  rw [bestArm_eq_of_forall_gap_pos ha0] at hρ0
  rw [bestArm_eq_of_forall_gap_pos ha1] at hρ1
  subst hρ0
  set δc := 1 / (8 * (Fintype.card α : ℝ)) with hδc_def
  have hδc : 0 < δc := by positivity
  have hδcK : (Fintype.card α : ℝ) * δc ≤ 1 / 8 := by
    rw [hδc_def]
    exact le_of_eq (by field_simp)
  have hp0 : 0 < ε / 4 := by positivity
  have hA := (tendsto_order.1 ((hc _ (hρ 1) _ (ha1 _ hρ1.symm) (ε / 4) hp0).comp
    (tendsto_add_atTop_nat 1))).2 δc hδc
  have hB : ∀ᶠ ℓ in atTop, ∀ b, b ≠ bestArm θ →
      (∫ ω, (pullCount IT.action b (g.t (ℓ + 1)) ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (ρ 0)))) / (g.t (ℓ + 1) : ℝ) ^ (ε / 4) < δc := by
    refine eventually_all.2 fun b ↦ ?_
    by_cases hba : b = bestArm θ
    · exact Eventually.of_forall fun _ h ↦ absurd hba h
    · exact ((tendsto_order.1 ((hc _ (hρ 0) b (ha0 b hba) (ε / 4) hp0).comp
        (tendsto_add_atTop_nat 1))).2 δc hδc).mono fun _ h _ ↦ h
  -- large horizons
  have hL : Tendsto (fun ℓ ↦ ε / 4 * Real.log (g.t (ℓ + 1))) atTop atTop :=
    (g.tendsto_logEnd_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop hp0
  have hsmall := (tendsto_order.1 (Real.tendsto_exp_neg_atTop_nhds_zero.comp hL)).2 (ε / 3)
    (by positivity)
  filter_upwards [hA, hB, hsmall, hL.eventually_ge_atTop (2 * (Fintype.card α * β)),
    eventually_ge_atTop 2] with ℓ hAℓ hBℓ hsmallℓ hLℓ hℓ
  set M := g.t (ℓ + 1) with hM_def
  have hM : 0 < M := lt_of_lt_of_le two_pos (g.two_le_t (by omega))
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hlogM : 0 < Real.log M := g.logEnd_pos (ℓ := ℓ + 1) (by omega)
  set P := trajMeasure alg (Environment.bandit θ)
  set F := Finset.univ.filter (· ≠ bestArm θ) with hF
  -- the event `Υ`, in terms of the counts
  set S : Set (α → ℕ × ℕ) := {N | (∀ i, ∑ c ∈ F, (((N c).1 : ℝ) * (klDiv (θ c) (ρ i c)).toReal +
    (((N c).2 : ℝ) - (N c).1) * (klDiv (l0 c) (ρ i c)).toReal) ≤ (1 - ε) * Real.log M) ∧
      ∑ c ∈ F, ((N c).2 : ℝ) ≤ C * Real.log M} with hS
  obtain ⟨hTm, hTp⟩ := hTb g alg hb ℓ hℓ β hβ gd hd hgh _ rfl
  -- the other part of the bad event is rare (Markov's inequality)
  have hN : P.real {ω | C * Real.log M ≤ ∑ c ∈ F, (pullCount IT.action c (g.t ℓ) ω : ℝ)} ≤
      ε / 3 := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (f := fun ω ↦ ∑ c ∈ F, (pullCount IT.action c (g.t ℓ) ω : ℝ))
      (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      (integrable_finsetSum _ fun c _ ↦ integrable_pullCount IT.measurable_action c _)
      (C * Real.log M)
    have hle : ∫ ω, ∑ c ∈ F, (pullCount IT.action c (g.t ℓ) ω : ℝ) ∂P ≤ D * Real.log M := by
      rw [integral_finsetSum _ fun c _ ↦ integrable_pullCount IT.measurable_action c _]
      calc ∑ c ∈ F, ∫ ω, (pullCount IT.action c (g.t ℓ) ω : ℝ) ∂P
          ≤ ∑ c ∈ F, |c'| * Real.log M := Finset.sum_le_sum fun c hcF ↦
            (hlog ℓ (by omega) c (Finset.mem_filter.1 hcF).2).trans
              (mul_le_mul (le_abs_self _) (g.logEnd_monotone (Nat.le_succ ℓ))
                (Real.log_natCast_nonneg _) (abs_nonneg _))
        _ = F.card * (|c'| * Real.log M) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Fintype.card α * (|c'| * Real.log M) := by
            gcongr
            exact Finset.card_le_univ _
        _ ≤ D * Real.log M := by
            rw [hD_def]
            nlinarith
    have hCD : D * Real.log M = C * Real.log M * (ε / 3) := by
      rw [hC_def]
      field_simp
    exact le_of_mul_le_mul_left (hmk.trans (hle.trans_eq hCD)) (by positivity)
  -- the event `Υ` is rare: the likelihood ratios are at most `(1 - ε/2) L_ℓ` on `Υ ∩ T_β`
  have hU := measureReal_le_of_logLikelihoodRatio_le hΘ g alg hb θ l0 hθ hl0 hl0a hℓ ρ hgh S hTm
    (G := {ω | (M : ℝ) ≤ 2 * (pullCount IT.action (bestArm θ) M ω : ℝ)})
    (s := (1 - ε / 2) * Real.log M) ?_ ?_
  · have hG := (add_le_add
      (measureReal_le_two_mul_integral_pullCount_div alg (Environment.bandit (ρ 1)) (bestArm θ) hM)
      (measureReal_compl_le_two_mul_sub_integral_pullCount_div alg (Environment.bandit (ρ 0))
        (bestArm θ) hM)).trans
      (two_mul_integral_pullCount_div_add_le_rpow_div alg (ρ 1) (ρ 0) (bestArm θ) hM hδc.le hδcK
        ((div_lt_iff₀ (Real.rpow_pos_of_pos hMpos _)).1 hAℓ).le
        fun b hba ↦ ((div_lt_iff₀ (Real.rpow_pos_of_pos hMpos _)).1 (hBℓ b hba)).le)
    have hexp : Real.exp ((1 - ε / 2) * Real.log M) * ((M : ℝ) ^ (ε / 4) / M / 2) =
        Real.exp (-(ε / 4 * Real.log M)) / 2 := by
      have h1 : (M : ℝ) ^ (ε / 4) / M = Real.exp (Real.log M * (ε / 4) - Real.log M) := by
        rw [Real.exp_sub, Real.exp_log hMpos, Real.rpow_def_of_pos hMpos]
      rw [h1, mul_div_assoc', ← Real.exp_add]
      congr 2
      ring
    have hQ := ENNReal.toReal_lt_of_lt_ofReal (hTp.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hβT))
    have h3 := (mul_le_mul_of_nonneg_left hG (Real.exp_pos ((1 - ε / 2) * Real.log M)).le).trans_eq
      hexp
    have h4 := Real.exp_pos (-(ε / 4 * Real.log M))
    simp only [Function.comp_apply] at hsmallℓ
    refine (measureReal_mono (s₂ := {ω | (fun c ↦ (pullCount IT.action c (g.t (ℓ - 1)) ω,
      pullCount IT.action c (g.t ℓ) ω)) ∈ S} ∪
        {ω | C * Real.log M ≤ ∑ c ∈ F, (pullCount IT.action c (g.t ℓ) ω : ℝ)}) fun ω hω ↦ ?_).trans
      ((measureReal_union_le _ _).trans ?_)
    · rcases le_total (∑ c ∈ F, (pullCount IT.action c (g.t ℓ) ω : ℝ)) (C * Real.log M) with h | h
      · exact Or.inl ⟨hω, h⟩
      · exact Or.inr h
    · simp only [measureReal_def] at hU h3 hN ⊢
      linarith
  · let _ : MeasurableSpace (ℕ → Round Unit α ℝ) := MeasurableSpace.comap
      (batchObs (IT.action (𝓞 := Unit) (𝓐 := α) (𝓨 := ℝ)) IT.feedback (g.t ℓ) M) inferInstance
    exact measurable_comap_pullCount_of_le (Y := IT.feedback) (bestArm θ) (g.t ℓ) (le_refl M)
      (MeasurableSet.of_discrete (s := {n : ℕ | (M : ℝ) ≤ 2 * (n : ℝ)}))
  · intro ω hω hT i
    refine (add_le_add (hT i).1 (hT i).2).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have h1 := hω.1 i
    have h2 : εH * ∑ c ∈ F, (pullCount IT.action c (g.t ℓ) ω : ℝ) ≤ ε / 4 * Real.log M := by
      refine (mul_le_mul_of_nonneg_left hω.2 hεH.le).trans_eq ?_
      rw [hεH_def]
      field_simp
    have h3 : ∑ c ∈ F, (pullCount IT.action c (g.t (ℓ - 1)) ω : ℝ) *
          ((klDiv (θ c) (ρ i c)).toReal + εH) +
        ∑ c ∈ F, ((pullCount IT.action c (g.t ℓ) ω : ℝ) - pullCount IT.action c (g.t (ℓ - 1)) ω) *
          ((klDiv (l0 c) (ρ i c)).toReal + εH) =
        ∑ c ∈ F, ((pullCount IT.action c (g.t (ℓ - 1)) ω : ℝ) * (klDiv (θ c) (ρ i c)).toReal +
          ((pullCount IT.action c (g.t ℓ) ω : ℝ) - pullCount IT.action c (g.t (ℓ - 1)) ω) *
            (klDiv (l0 c) (ρ i c)).toReal) +
          εH * ∑ c ∈ F, (pullCount IT.action c (g.t ℓ) ω : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    linarith

end Setting

/-- [INC-P012, Lemma `lem:fluct`] Let `Θ` satisfy Assumption `ass:class`, let a learner be batched
on a grid with ratio limit `x > 1` and consistent at its batch ends on `Θ`, and let `θ ∈ Θ` have
counts `E_θ[N_b(t_ℓ)] ≤ c' log t_ℓ` for `b ≠ a⋆(θ)` and `ℓ ≥ 1`. Let `λ ∈ Λ(θ)` have finite
`KL(θ_c, λ_c)`, and let the tilt `λ⁰`, `λ⁰_a = θ_a`, have finite `KL(λ⁰_c, θ_c)` and
`KL(λ⁰_c, λ_c)`. Then
`liminf_ℓ (∑_c (E_θ[N_c(t_{ℓ-1})] KL(θ_c, λ_c) + E_θ[M_{ℓ,c}] (KL(λ⁰_c, θ_c) + KL(λ⁰_c, λ_c)))) /
log t_{ℓ+1} ≥ 1`. The ratio limit is not used; its hypotheses are named `_hx` and `_hg`. -/
theorem last_batch_both_instances {α : Type*} [Fintype α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Θ : Set (ProbabilityTheory.Kernel α ℝ)} (hΘ : Incognita.BatchedBandits.IsStructuredClass Θ)
    (g : Incognita.BatchedBandits.Grid (Fintype.card α)) {x : ℝ} (_hx : 1 < x)
    (_hg : Filter.Tendsto g.ratio Filter.atTop (nhds x)) (alg : Learning.Algorithm Unit α ℝ)
    (hb : Incognita.BatchedBandits.IsBatched alg g)
    (hc : Incognita.BatchedBandits.IsConsistentAtBatchEnds alg g Θ)
    (θ : ProbabilityTheory.Kernel α ℝ) [ProbabilityTheory.IsMarkovKernel θ] (hθ : θ ∈ Θ)
    {c' : ℝ}
    (hlog : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ b, b ≠ Bandits.bestArm θ →
      ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ)) ≤
        c' * Real.log (g.t ℓ))
    {l : ProbabilityTheory.Kernel α ℝ} (hl : l ∈ Incognita.BatchedBandits.confusing Θ θ)
    (hθl : ∀ c, InformationTheory.klDiv (θ c) (l c) ≠ ⊤)
    {l0 : ProbabilityTheory.Kernel α ℝ} (hl0 : ∀ c, l0 c ∈ Incognita.BatchedBandits.unitLaws)
    (hl0a : l0 (Bandits.bestArm θ) = θ (Bandits.bestArm θ))
    (hl0θ : ∀ c, InformationTheory.klDiv (l0 c) (θ c) ≠ ⊤)
    (hl0l : ∀ c, InformationTheory.klDiv (l0 c) (l c) ≠ ⊤) :
    1 ≤ Filter.liminf (fun ℓ : ℕ ↦
        (∑ c, (ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action c (g.t (ℓ - 1)) ω : ℝ)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) *
            InformationTheory.klDiv (θ c) (l c) +
          ENNReal.ofReal (∫ ω, ((Learning.pullCount Learning.IT.action c (g.t ℓ) ω : ℝ) -
              Learning.pullCount Learning.IT.action c (g.t (ℓ - 1)) ω)
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit θ))) *
            (InformationTheory.klDiv (l0 c) (θ c) + InformationTheory.klDiv (l0 c) (l c)))) /
        ENNReal.ofReal (Real.log (g.t (ℓ + 1)))) Filter.atTop := by
  have : IsMarkovKernel l0 := ⟨fun c ↦ (hl0 c).1⟩
  refine le_of_forall_lt fun c hc1 ↦ ?_
  obtain ⟨u, hcu, hu1⟩ := exists_between hc1
  refine hcu.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  have hutop : u ≠ ∞ := (hu1.trans ENNReal.one_lt_top).ne
  have hur : u.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hutop ENNReal.one_ne_top).2 hu1
  -- the margin `ε = (1 - u) / 2`
  set ε := (1 - u.toReal) / 2 with hε_def
  have hε : 0 < ε := by linarith
  have hε1 : ε < 1 := by linarith [ENNReal.toReal_nonneg (a := u)]
  have hbad := eventually_measureReal_forall_sum_le hΘ g alg hb hc θ l0 hθ hlog hl0 hl0a ![θ, l]
    (by simpa [Fin.forall_fin_two] using ⟨hθ, hl.1.1⟩)
    (by simpa [Fin.forall_fin_two] using hl.1.2) rfl (bestArm_ne_of_mem_confusing hl)
    (by simpa [Fin.forall_fin_two] using hθl)
    (by simpa [Fin.forall_fin_two] using ⟨hl0θ, hl0l⟩) hε
  filter_upwards [hbad] with ℓ hℓ
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, klDiv_self,
    ENNReal.toReal_zero, mul_zero, zero_add] at hℓ
  set P := trajMeasure alg (Environment.bandit θ)
  set L := Real.log (g.t (ℓ + 1)) with hL_def
  have hL : 0 < L := g.logEnd_pos (ℓ := ℓ + 1) (by omega)
  set F := Finset.univ.filter (· ≠ bestArm θ) with hF
  set N : ℕ → α → (ℕ → Round Unit α ℝ) → ℝ := fun j c ω ↦ (pullCount IT.action c (g.t j) ω : ℝ)
    with hN_def
  have hNi : ∀ j c, Integrable (N j c) P := fun j c ↦ integrable_pullCount IT.measurable_action c _
  have hN0 : ∀ j c ω, 0 ≤ N j c ω := fun _ _ _ ↦ Nat.cast_nonneg _
  have hNm : ∀ c ω, 0 ≤ N ℓ c ω - N (ℓ - 1) c ω := fun c ω ↦ sub_nonneg.2
    (Nat.cast_le.2 (pullCount_mono _ (g.strictMono.monotone (Nat.sub_le ℓ 1)) ω))
  -- the total cost `I_ℓ + J_ℓ`, whose expectation is the sum of the statement
  set W : (ℕ → Round Unit α ℝ) → ℝ := fun ω ↦ ∑ c ∈ F, (N (ℓ - 1) c ω * (klDiv (θ c) (l c)).toReal +
    (N ℓ c ω - N (ℓ - 1) c ω) * ((klDiv (l0 c) (θ c)).toReal + (klDiv (l0 c) (l c)).toReal))
    with hW_def
  have hW0 : ∀ ω, 0 ≤ W ω := fun ω ↦ Finset.sum_nonneg fun c _ ↦
    add_nonneg (mul_nonneg (hN0 _ _ _) ENNReal.toReal_nonneg)
      (mul_nonneg (hNm _ _) (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  have hWi1 : ∀ c, Integrable (fun ω ↦ N (ℓ - 1) c ω * (klDiv (θ c) (l c)).toReal) P :=
    fun c ↦ (hNi _ c).mul_const _
  have hWi2 : ∀ c, Integrable (fun ω ↦ (N ℓ c ω - N (ℓ - 1) c ω) *
      ((klDiv (l0 c) (θ c)).toReal + (klDiv (l0 c) (l c)).toReal)) P :=
    fun c ↦ ((hNi _ c).sub (hNi _ c)).mul_const _
  have hWi : ∀ c, Integrable (fun ω ↦ N (ℓ - 1) c ω * (klDiv (θ c) (l c)).toReal +
      (N ℓ c ω - N (ℓ - 1) c ω) * ((klDiv (l0 c) (θ c)).toReal + (klDiv (l0 c) (l c)).toReal)) P :=
    fun c ↦ (hWi1 c).add (hWi2 c)
  have hsum : ∑ c, (ENNReal.ofReal (∫ ω, N (ℓ - 1) c ω ∂P) * klDiv (θ c) (l c) +
      ENNReal.ofReal (∫ ω, (N ℓ c ω - N (ℓ - 1) c ω) ∂P) *
        (klDiv (l0 c) (θ c) + klDiv (l0 c) (l c))) = ENNReal.ofReal (∫ ω, W ω ∂P) := by
    rw [hW_def, integral_finsetSum _ fun c _ ↦ hWi c,
      ENNReal.ofReal_sum_of_nonneg fun c _ ↦ integral_nonneg fun ω ↦
        add_nonneg (mul_nonneg (hN0 _ _ _) ENNReal.toReal_nonneg)
          (mul_nonneg (hNm _ _) (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)),
      ← Finset.sum_filter_of_ne (p := (· ≠ bestArm θ)) fun c _ h hca ↦ h ?_]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      have h1 : 0 ≤ ∫ ω, N (ℓ - 1) c ω ∂P := integral_nonneg (hN0 _ _)
      have h2 : 0 ≤ ∫ ω, (N ℓ c ω - N (ℓ - 1) c ω) ∂P := integral_nonneg (hNm _)
      rw [integral_add (hWi1 c) (hWi2 c), integral_mul_const, integral_mul_const,
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul h1,
        ENNReal.ofReal_mul h2, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hθl c), ENNReal.ofReal_toReal (hl0θ c),
        ENNReal.ofReal_toReal (hl0l c)]
    · subst hca
      rw [hl.1.2, hl0a, klDiv_self]
      simp
  -- off the bad event, the total cost exceeds `(1 - ε) L_ℓ`
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P) (ae_of_all _ hW0)
    (integrable_finsetSum _ fun c _ ↦ hWi c) ((1 - ε) * L)
  have hcover : 1 - ε ≤ P.real {ω | (1 - ε) * L ≤ W ω} := by
    have h1 : (1 : ℝ) ≤ P.real {ω | ∑ c ∈ F, (N ℓ c ω - N (ℓ - 1) c ω) *
        (klDiv (l0 c) (θ c)).toReal ≤ (1 - ε) * L ∧ ∑ c ∈ F, (N (ℓ - 1) c ω *
          (klDiv (θ c) (l c)).toReal + (N ℓ c ω - N (ℓ - 1) c ω) * (klDiv (l0 c) (l c)).toReal) ≤
            (1 - ε) * L} + P.real {ω | (1 - ε) * L ≤ W ω} := by
      refine (probReal_univ (μ := P)).ge.trans
        ((measureReal_mono fun ω _ ↦ ?_).trans (measureReal_union_le _ _))
      have hW : W ω = ∑ c ∈ F, (N ℓ c ω - N (ℓ - 1) c ω) * (klDiv (l0 c) (θ c)).toReal +
          ∑ c ∈ F, (N (ℓ - 1) c ω * (klDiv (θ c) (l c)).toReal +
            (N ℓ c ω - N (ℓ - 1) c ω) * (klDiv (l0 c) (l c)).toReal) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
      have h0 : 0 ≤ ∑ c ∈ F, (N ℓ c ω - N (ℓ - 1) c ω) * (klDiv (l0 c) (θ c)).toReal :=
        Finset.sum_nonneg fun c _ ↦ mul_nonneg (hNm _ _) ENNReal.toReal_nonneg
      have h0' : 0 ≤ ∑ c ∈ F, (N (ℓ - 1) c ω * (klDiv (θ c) (l c)).toReal +
          (N ℓ c ω - N (ℓ - 1) c ω) * (klDiv (l0 c) (l c)).toReal) :=
        Finset.sum_nonneg fun c _ ↦ add_nonneg (mul_nonneg (hN0 _ _ _) ENNReal.toReal_nonneg)
          (mul_nonneg (hNm _ _) ENNReal.toReal_nonneg)
      by_cases h : (1 - ε) * L ≤ W ω
      · exact Or.inr h
      · exact Or.inl ⟨by linarith, by linarith⟩
    linarith
  have hfin : u.toReal * L ≤ ∫ ω, W ω ∂P := by
    refine le_trans ?_ hmk
    have h1 : (1 - ε) * L * (1 - ε) ≤ (1 - ε) * L * P.real {ω | (1 - ε) * L ≤ W ω} := by
      gcongr
    have h2 : u.toReal = 1 - 2 * ε := by rw [hε_def]; ring
    rw [h2]
    nlinarith [mul_pos hL (mul_pos hε hε)]
  rw [hsum, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hL)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_toReal hutop, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hfin

end Incognita.P012
