/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferOptimalArm
public import Incognita.TransferBandits.LawTransferSource
public import Incognita.TransferBandits.OnlineKL
public import Incognita.TransferBandits.Wald

/-! # The finite-horizon bound of KL-UCB-`d`-Transfer

[INC-P002, proof of thm:main (i), first display] (paper `P002-transfer-drift-between-laws`): for an
optimal arm `i` with `d(ν_i, ν'_i) < L_i`, an arm `a`, `ε ∈ (0, 1]` and `0 < x < K_S(ν_a, μ⋆ - ε)`,
there is a finite `C` such that, whatever the deterministic source sizes, for every horizon
`T ≥ 3`, `E[N_a(T)] ≤ C (2 + log log T) + δ_T / x`. Dividing by `log T` and letting `x` tend to
`K_S(ν_a, μ⋆ - ε)`, then `ε` to `0` (lem:lsc), gives thm:main (i).

## Main statements

* `iIndepFun_stack_sourceMeasure`: the values of the stack of an arm are independent under
  `P'_{ν'}`.
* `lintegral_onlineCount_gameMeasure`: `E[N_a(T)]` under the law of the game, source by source.
* `exists_lintegral_onlineCount_le`: the finite-horizon bound.

## Implementation notes

For a fixed source data `s`, the learner is a section `alg` of LML (`exists_algorithm_section`),
and the online law is that of its trajectory. Along it, the decomposition
(`lintegral_pullCount_le_one_add_sum_add_sum`, lem:decomposition) splits at the level `μ⋆ - ε`;
the optimal arm term is bounded by `sum_measure_statIndex_le_le_log_log` (lem:optimal-arm) with the
source cost `Λ = N'_i inf {KL(ν̂'_i, q') : d(ν'_i, q') ≤ η / 2}`, `η = min (1, L_i - d(ν_i, ν'_i))`,
and a minimiser `q'` of it (`exists_mem_vecKL_eq_iInf`); the suboptimal arm term by the reduction
(`sum_measure_action_eq_and_lt_statIndex_le_vecKs`, lem:sub-reduction) and lem:sub-kl. The factor
`e^Λ` is integrated over the source space by lem:source. As in the paper, the bound holds for
every arm `a`; it says something only when `m(ν_a) < μ⋆ - ε`, where `K_S(ν_a, μ⋆ - ε) > 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset

open scoped ENNReal

namespace Incognita.TransferBandits

variable {α : Type*} [MeasurableSpace α]

/-- Under `P'_{ν'}`, the values `X'_{k,j}` (`j ∈ ℕ`) of the stack of an arm `k` are independent. -/
lemma iIndepFun_stack_sourceMeasure (ν' : Kernel α ℝ) [IsMarkovKernel ν'] (k : α) :
    iIndepFun (fun (j : ℕ) (ω : SourceSpace α) ↦ ω.2 k j) (sourceMeasure ν') := by
  have h := (iIndepFun_stacks ν').precomp (g := fun j : ℕ ↦ (k, j))
    fun j j' hjj ↦ (Prod.mk.inj hjj).2
  have hpre {B : Set (α → ℕ → ℝ)} (hB : MeasurableSet B) :
      sourceMeasure ν' (Prod.snd ⁻¹' B) =
        Measure.infinitePi (fun a : α ↦ Measure.infinitePi fun _ : ℕ ↦ ν' a) B := by
    rw [← Measure.map_apply measurable_snd hB, sourceMeasure, Measure.map_snd_prod, measure_univ,
      one_smul]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro J sets hsets
  have hm (j : ℕ) (hj : j ∈ J) : MeasurableSet ((fun z : α → ℕ → ℝ ↦ z k j) ⁻¹' sets j) :=
    (by fun_prop : Measurable fun z : α → ℕ → ℝ ↦ z k j) (hsets j hj)
  have e : ⋂ j ∈ J, (fun ω : SourceSpace α ↦ ω.2 k j) ⁻¹' sets j =
      Prod.snd ⁻¹' ⋂ j ∈ J, (fun z : α → ℕ → ℝ ↦ z k j) ⁻¹' sets j := by
    ext ω
    simp
  rw [e, hpre (Finset.measurableSet_biInter J hm), h J hsets]
  refine prod_congr rfl fun j hj ↦ ?_
  rw [← hpre (hm j hj)]
  rfl

/-- **The expected number of pulls, source by source**: under the law of the game,
`E[N_a(T)] = ∫ E_{κ^T_{π,ν}(D(ω))}[N_a(T)] dP'_{ν'}(ω)`, `D` the source data of the size map. -/
lemma lintegral_onlineCount_gameMeasure [MeasurableSingletonClass α]
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) (ν' ν : Kernel α ℝ) [IsMarkovKernel ν']
    [IsMarkovKernel ν] (π : TransferAlgorithm α) (T : ℕ) (a : α) :
    ∫⁻ p, (onlineCount a p.2 : ℝ≥0∞) ∂(gameMeasure ν' N ν π T) =
      ∫⁻ ω, ∫⁻ h, (onlineCount a h : ℝ≥0∞) ∂(onlineKernel π ν T (sourceData N ω))
        ∂(sourceMeasure ν') := by
  have hc : Measurable fun h : Fin T → α × ℝ ↦ (onlineCount a h : ℝ≥0∞) :=
    measurable_from_top.comp (measurable_onlineCount a)
  rw [gameMeasure, Measure.lintegral_compProd (f := fun p ↦ (onlineCount a p.2 : ℝ≥0∞))
      (hc.comp measurable_snd), sourceLaw,
    lintegral_map hc.lintegral_kernel (measurable_sourceData hN)]

/-- **The finite-horizon bound of thm:main (i)** [INC-P002, proof of thm:main (i), first display].
Let `i` be an optimal arm with `d(ν_i, ν'_i) < L_i`, `a` an arm, `ε ∈ (0, 1]` and `x > 0` with
`x < K_S(ν_a, μ⋆ - ε)` (the paper's `x = K_ε - ξ`). There is a finite `C` such that, for all
deterministic source sizes `n` and every horizon `T ≥ 3`, KL-UCB-`d`-Transfer has
`E[N_a(T)] ≤ C (2 + log log T) + δ_T / x`. -/
lemma exists_lintegral_onlineCount_le [Fintype α] [Nonempty α] [MeasurableSingletonClass α]
    {S : Finset ℝ} (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) {𝓕 : Set (S → ℝ)} (h𝓕 : IsTestClass 𝓕)
    {L : α → ℝ} {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α)
    (hν' : ν' ∈ supportBandits S α) {i : α} (hi : (ν i)[id] = bestMean ν)
    (hdi : ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i) (a : α) {ε x : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hx : 0 < x)
    (hxK : ENNReal.ofReal x < vecKs S (lawVec S (ν a)) (bestMean ν - ε)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (n : α → ℕ) {T : ℕ}, 3 ≤ T →
      ∫⁻ p, (onlineCount a p.2 : ℝ≥0∞) ∂(gameMeasure ν' (constSize n) ν (klucbLawTransfer 𝓕 L) T)
        ≤ C * ENNReal.ofReal (2 + Real.log (Real.log T)) +
          ENNReal.ofReal (explorationRate T / x) := by
  classical
  obtain ⟨hνm, hνS⟩ := hν
  obtain ⟨hν'm, hν'S⟩ := hν'
  -- lem:sub-kl, for the rewards of `a` in the stream
  obtain ⟨ρ, hρ, hsubkl⟩ := exists_sum_measure_mul_vecKs_le (μ := Bandits.streamMeasure ν)
    (P := ν a) (X := fun j x ↦ x j a) (hνS a) (fun j ↦ by fun_prop)
    (fun j ↦ (Bandits.hasLaw_eval_eval_streamMeasure ν j a).map_eq)
    (Bandits.iIndepFun_eval_streamMeasure'' ν a) hx hxK
  -- the margin of the optimal arm and the constants
  set η := min 1 (L i - ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i))) with hη_def
  have hη0 : 0 < η := lt_min one_pos (sub_pos.2 hdi)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηL : ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) ≤ L i - η := by
    have := min_le_right 1 (L i - ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)))
    linarith
  set θ := min (ε / 2) (η / 2) with hθ_def
  have hθ : 0 < θ := lt_min (half_pos hε) (half_pos hη0)
  set C₁ := 1 + ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ S.card *
    ENNReal.ofReal (Real.exp (-(m * (η / 2 * ((η / 2) ^ 2 / 2))))) with hC₁_def
  set C₂ := ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ S.card *
    ENNReal.ofReal (Real.exp (-(m * (θ * (θ ^ 2 / 2))))) with hC₂_def
  set C₃ := ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ S.card *
    ENNReal.ofReal (Real.exp (-(m * (ρ ^ 2 / 2)))) with hC₃_def
  have hC₁ : C₁ ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.one_ne_top, tsum_add_one_pow_mul_exp_neg_ne_top _ (by positivity)⟩
  have hC₂ : C₂ ≠ ∞ := tsum_add_one_pow_mul_exp_neg_ne_top _ (by positivity)
  have hC₃ : C₃ ≠ ∞ := tsum_add_one_pow_mul_exp_neg_ne_top _ (by positivity)
  refine ⟨2 + C₃ + C₁ + ENNReal.ofReal (Real.exp 1) * C₁ * C₂, ?_, fun n T hT ↦ ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨by simp, hC₃⟩, hC₁⟩,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC₁) hC₂⟩
  -- `log T ≥ 1` and `δ_T ≥ 0`
  have hlogT : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h3 : (3 : ℝ) ≤ T := by exact_mod_cast hT
    linarith [Real.exp_one_lt_d9]
  set Lg := ENNReal.ofReal (2 + Real.log (Real.log T)) with hLg_def
  have hLg : 1 ≤ Lg := by
    rw [hLg_def, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.log_nonneg hlogT])
  have hδ0 : 0 ≤ explorationRate T := by
    have hm : (3 : ℝ) ≤ max (T : ℝ) 3 := le_max_right _ _
    have hl : 1 ≤ Real.log (max (T : ℝ) 3) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      linarith [Real.exp_one_lt_d9]
    rw [explorationRate]
    linarith [Real.log_nonneg hl]
  -- the mean of the optimal arm
  have hmi : vecMean (lawVec S (ν i)) = bestMean ν := (integral_id_eq_vecMean (hνS i)).symm.trans hi
  -- the source cost of `i`
  set p' := lawVec S (ν' i) with hp'_def
  have hp' : p' ∈ probVecs S := lawVec_mem_probVecs (hν'S i)
  set Λe : SourceSpace α → ℝ≥0∞ := fun ω ↦ (n i : ℝ≥0∞) *
    ⨅ q' ∈ {q' ∈ probVecs S | ipm 𝓕 p' q' ≤ η / 2}, vecKL (empVec (fun y : S ↦
      ∑ j ∈ range (n i), if ω.2 i j = (y : ℝ) then 1 else 0) (n i)) q' with hΛe
  -- the bound at a source sample, almost surely
  have hpt : ∀ᵐ ω ∂(sourceMeasure ν'), ∫⁻ h, (onlineCount a h : ℝ≥0∞)
      ∂(onlineKernel (klucbLawTransfer 𝓕 L) ν T (sourceData (constSize n) ω)) ≤
        2 + C₃ + ENNReal.ofReal (explorationRate T / x) +
          ENNReal.ofReal (Real.exp (Λe ω).toReal) *
            (1 + ENNReal.ofReal (Real.exp 1) * Lg * C₂) := by
    filter_upwards [ae_forall_mem_lawVec_pos (hν'S i) (X := fun j ω ↦ ω.2 i j)
      (μ := sourceMeasure ν') (fun j ↦ by fun_prop) (fun j ↦ map_eval_sourceMeasure ν' i j)]
      with ω hω
    set s := sourceData (constSize n) ω with hs
    obtain ⟨alg, halg⟩ := exists_algorithm_section (klucbLawTransfer 𝓕 L) s
    have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
    -- the source sample of `i`, read on `s`
    have hsrcvec : (fun z : S ↦ ∑ j ∈ range (s.1 i), if s.2 i j = (z : ℝ) then 1 else 0) =
        fun z : S ↦ ∑ j ∈ range (n i), if ω.2 i j = (z : ℝ) then 1 else 0 := by
      funext z
      refine sum_congr rfl fun j hj ↦ ?_
      simp [hs, sourceData_constSize, mem_range.1 hj]
    have hs1 : s.1 i = n i := rfl
    -- a law `q'` within `η / 2` of `ν'_i` that realises the source cost
    obtain ⟨q', hq', hdq', hsrc, hΛ⟩ : ∃ q' ∈ probVecs S, ipm 𝓕 p' q' ≤ η / 2 ∧
        (s.1 i : ℝ≥0∞) * vecKL (empVec (fun z : S ↦ ∑ j ∈ range (s.1 i),
          if s.2 i j = (z : ℝ) then 1 else 0) (s.1 i)) q' ≤ ENNReal.ofReal (Λe ω).toReal ∧
        0 ≤ (Λe ω).toReal := by
      rw [hsrcvec, hs1]
      rcases Nat.eq_zero_or_pos (n i) with hn0 | hn
      · refine ⟨p', hp', by rw [ipm_self]; positivity, by simp [hn0], ENNReal.toReal_nonneg⟩
      set r := empVec (fun y : S ↦ ∑ j ∈ range (n i), if ω.2 i j = (y : ℝ) then 1 else 0) (n i)
      have hr : r ∈ probVecs S := empVec_mem_probVecs hn.ne' fun j ↦ (hω j).imp fun _ h ↦ h.1
      have hrp : ∀ y, 0 < r y → 0 < p' y := fun y hy ↦
        pos_of_empVec_pos (x := fun j ↦ ω.2 i j) hω hy
      obtain ⟨q', ⟨hq', hdq'⟩, hq'eq⟩ :=
        exists_mem_vecKL_eq_iInf h𝓕 hp' hr (by positivity : 0 ≤ η / 2)
      have hfin : Λe ω ≠ ∞ := by
        refine ne_top_of_le_ne_top ?_ (mul_iInf_vecKL_le h𝓕 hp' hr hrp hη0 hη1 (n i))
        split_ifs <;> simp
      refine ⟨q', hq', hdq', le_of_eq ?_, ENNReal.toReal_nonneg⟩
      rw [ENNReal.ofReal_toReal hfin, hΛe]
      simp only
      rw [hq'eq]
    have hd : ipm 𝓕 (lawVec S (ν i)) q' ≤ L i - η / 2 := by
      linarith [ipm_triangle h𝓕 (lawVec S (ν i)) p' q']
    -- the expected pulls of `a` are those of the run of the section
    have hQ : Measurable fun ω : ℕ → Round Unit α ℝ ↦ histPairs (IT.hist T ω) :=
      (measurable_histPairs T).comp (IT.measurable_hist T)
    have hc : Measurable fun h : Fin T → α × ℝ ↦ (onlineCount a h : ℝ≥0∞) :=
      measurable_from_top.comp (measurable_onlineCount a)
    rw [onlineKernel_apply_eq_map_trajMeasure _ ν s alg halg T, lintegral_map hc hQ]
    simp_rw [onlineCount_histPairs_hist]
    -- the decomposition at the level `μ⋆ - ε`, then lem:optimal-arm and lem:sub-reduction, sub-kl
    have hdec := lintegral_pullCount_le_one_add_sum_add_sum (S := S) (𝓕 := 𝓕) (L := L) halg hseq
      a i ((bestMean ν - ε : ℝ) : EReal) T
    have hopt := sum_measure_statIndex_le_le_log_log (𝓕 := 𝓕) (L := L) hS h𝓕 hseq (hνS i) hε hε1
      (half_pos hη0) hq' hd hΛ hsrc hT
    rw [hmi] at hopt
    have hred := (sum_measure_action_eq_and_lt_statIndex_le_vecKs (𝓕 := 𝓕) (L := L) (s := s)
      hseq a (bestMean ν - ε) T).trans (hsubkl T hδ0)
    refine hdec.trans ((add_le_add (add_le_add le_rfl hopt) hred).trans (le_of_eq ?_))
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  -- integrate over the source space, with lem:source
  have hsource : ∫⁻ ω, ENNReal.ofReal (Real.exp (Λe ω).toReal) ∂(sourceMeasure ν') ≤ C₁ := by
    refine (lintegral_exp_mul_iInf_vecKL_le (μ := sourceMeasure ν') (P := ν' i)
      (X := fun j ω ↦ ω.2 i j) (hν'S i) (fun j ↦ by fun_prop)
      (fun j ↦ map_eval_sourceMeasure ν' i j)
      (iIndepFun_stack_sourceMeasure ν' i) h𝓕 hη0 hη1 (n i)).trans ?_
    exact add_le_add le_rfl (_root_.le_tsum (f := fun m : ℕ ↦ ((m : ℝ≥0∞) + 1) ^ S.card *
      ENNReal.ofReal (Real.exp (-(m * (η / 2 * ((η / 2) ^ 2 / 2)))))) (n i))
  rw [lintegral_onlineCount_gameMeasure (N := constSize n) measurable_const]
  calc ∫⁻ ω, ∫⁻ h, (onlineCount a h : ℝ≥0∞)
        ∂(onlineKernel (klucbLawTransfer 𝓕 L) ν T (sourceData (constSize n) ω)) ∂(sourceMeasure ν')
  _ ≤ ∫⁻ ω, (2 + C₃ + ENNReal.ofReal (explorationRate T / x) +
        ENNReal.ofReal (Real.exp (Λe ω).toReal) * (1 + ENNReal.ofReal (Real.exp 1) * Lg * C₂))
        ∂(sourceMeasure ν') := lintegral_mono_ae hpt
  _ = 2 + C₃ + ENNReal.ofReal (explorationRate T / x) +
        (∫⁻ ω, ENNReal.ofReal (Real.exp (Λe ω).toReal) ∂(sourceMeasure ν')) *
          (1 + ENNReal.ofReal (Real.exp 1) * Lg * C₂) := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_mul_const' _ _ (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hC₂⟩)]
  _ ≤ 2 + C₃ + ENNReal.ofReal (explorationRate T / x) +
        C₁ * (1 + ENNReal.ofReal (Real.exp 1) * Lg * C₂) := by
    gcongr
  _ = (2 + C₃ + C₁) * 1 + ENNReal.ofReal (Real.exp 1) * C₁ * C₂ * Lg +
        ENNReal.ofReal (explorationRate T / x) := by ring
  _ ≤ (2 + C₃ + C₁) * Lg + ENNReal.ofReal (Real.exp 1) * C₁ * C₂ * Lg +
        ENNReal.ofReal (explorationRate T / x) := by gcongr
  _ = _ := by ring

end Incognita.TransferBandits
