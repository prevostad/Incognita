/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ExactUpper
public import Incognita.P018.PoleLaws
import Incognita.P018.PriceLower
import Incognita.P018.ValueJensen
import Incognita.TransferBandits.UnitStacks
import LMLExplore.Data.EReal.BigOperators

/-! # P018, `prop:literal`: the realised value fails for infinite classes

The parameters are `[0, 1] ∪ {2} ⊂ ℝ`, and `θ = 2`. The arm `false` has the law `Ber(1/2)`. The arm
`true` has the law `Ber(3/10)` under `θ`, and `Ber(7/10)` under every `u ∈ [0, 1]`. The source has
the laws of `exists_pole_laws`. After one source sample `x ∈ [0, 1]`, the alternative `u = x` has
the likelihood ratio `0`, so the realised value is infinite: the limit `u → x` of the paper is not
needed. The value of the sizes is finite, and `exact_upper` gives the regret of the learner.

## Main statements

* `value_lt_value_zero`: informative source samples decrease the value.
* `realisedValue_eq_top`: the realised value is infinite if an alternative has the ratio `0`.
* `tendsto_lintegral_abs_ceil`: the regret of the learner for the sizes `⌈c log T⌉`.
* `exists_literal_model`: the model.
* `literal_failure` [INC-P018, prop:literal]. -/

@[expose] public section

open MeasureTheory InformationTheory Bandits Filter Incognita.TransferBandits

open Incognita.BatchedBandits (allocationCost)

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P018

section General

variable {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α] [Nonempty α]
  [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {M : StructuredModel Θ α ι} {θ : Θ}

/-- **Informative source samples decrease the value.** If the source samples give the information
`δ ∈ (0, 1]` against every alternative, and if there is one, then `V_θ(c) < V_θ(0)`: an optimal
allocation without sources can be multiplied by `1 - δ`. -/
lemma value_lt_value_zero (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hθ : θ ∈ M.uniqueOptimal) (hA : (M.alternatives θ).Nonempty) {c : ι → ℝ≥0∞} {δ : ℝ≥0}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδ : ∀ ϑ ∈ M.alternatives θ, (δ : ℝ≥0∞) ≤ ∑ j, c j * M.sourceKL j θ ϑ) :
    M.value θ c < M.value θ 0 := by
  classical
  obtain ⟨-, x, hx, hxc, -⟩ := (value_attained hK hM hθ (D := M.alternatives θ)
    fun _ h ↦ ⟨subset_closure h.1, h.2⟩).2 0
  have hinfo (ϑ : Θ) : M.information θ x 0 ϑ =
      ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), x k * M.targetKL k θ ϑ := by
    simp [StructuredModel.information]
  have hcost0 : 0 ≤ allocationCost x (M.target θ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (x k).coe_nonneg gap_nonneg
  have hcost : 0 < allocationCost x (M.target θ) := by
    refine lt_of_le_of_ne hcost0 fun h ↦ ?_
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (x k).coe_nonneg gap_nonneg).1 h.symm
    obtain ⟨ϑ, hϑ⟩ := hA
    have h1 := hx ϑ hϑ
    rw [hinfo, Finset.sum_eq_zero fun k hk ↦ ?_] at h1
    · exact absurd h1 (by simp)
    · have h2 := (mul_eq_zero.1 (h0 k (Finset.mem_univ k))).resolve_right
        (hθ k (Finset.ne_of_mem_erase hk)).ne'
      rw [NNReal.coe_eq_zero.1 h2, ENNReal.coe_zero, zero_mul]
  refine lt_of_le_of_lt (iInf₂_le (fun k ↦ (1 - δ) * x k) fun ϑ hϑ ↦ ?_)
    (lt_of_lt_of_eq ?_ hxc)
  · have h1 := hx ϑ hϑ
    rw [hinfo] at h1
    calc (1 : ℝ≥0∞) = ((1 - δ : ℝ≥0) : ℝ≥0∞) * 1 + δ := by
          rw [mul_one, ← ENNReal.coe_add, tsub_add_cancel_of_le hδ1, ENNReal.coe_one]
      _ ≤ _ := by
          refine (add_le_add (mul_le_mul_right h1 _) (hδ ϑ hϑ)).trans_eq ?_
          simp only [StructuredModel.information, Finset.mul_sum, ENNReal.coe_mul, mul_assoc]
  · have h1 : allocationCost (fun k ↦ (1 - δ) * x k) (M.target θ) =
        (1 - δ) * allocationCost x (M.target θ) := by
      simp only [allocationCost, Finset.mul_sum, NNReal.coe_mul, NNReal.coe_sub hδ1,
        NNReal.coe_one, mul_assoc]
    rw [h1, ENNReal.ofReal_lt_ofReal_iff hcost]
    have : (0 : ℝ) < δ := hδ0
    nlinarith

omit [MeasurableSingletonClass α] [Fintype ι] [MeasurableSingletonClass ι] [CompactSpace Θ] in
/-- [INC-P018, proof of Proposition `prop:literal`, Step 5] The realised value is infinite as soon
as one alternative has the log-likelihood ratio `-∞`. -/
lemma realisedValue_eq_top (hM : M.HasContinuousDivergences) {T : ℕ} {lam : Θ → EReal} {ϑ : Θ}
    (hϑ : ϑ ∈ M.alternatives θ) (hlam : lam ϑ = ⊥) : M.realisedValue θ T lam = ∞ := by
  classical
  refine iInf₂_eq_top.2 fun x hx ↦ absurd (hx ϑ hϑ) ?_
  rw [hlam, EReal.coe_sub_bot, top_le_iff, EReal.coe_ennreal_eq_top_iff]
  exact ENNReal.sum_ne_top.2 fun k _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top
    (hM.targetKL_ne_top k θ ϑ)

/-- [INC-P018, proof of Proposition `prop:literal`, Step 4] For a regular parameter and the sizes
`⌈c log T⌉`, the regret of `Plan-Test-Commit`, divided by `log T`, converges in `L¹` to the value at
`c`. -/
lemma tendsto_lintegral_abs_ceil [Nonempty Θ] (hK : 2 ≤ Fintype.card α)
    (hM : M.HasContinuousDivergences) {S : Schedule α} (hS : M.IsSlowSchedule S)
    (e : Fin (Fintype.card α) ≃ α) (hθ : M.IsRegular θ) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun T : ℕ ↦ ∫⁻ x, ENNReal.ofReal |onlineRegret (M.target θ) x.2 / Real.log T -
          (M.value θ fun _ ↦ ENNReal.ofReal c).toReal|
        ∂(priorGame (M.sourcePrior (fun T ↦ constSize fun _ ↦ ⌈c * Real.log T⌉₊) T θ)
          (M.target θ) (M.sourcePlanTestCommit e S 0 T) T)) atTop (𝓝 0) := by
  have hex := (exact_upper hK hM hS e (ρ := fun T ↦ constSize fun _ ↦ ⌈c * Real.log T⌉₊)
    fun _ ↦ isSizeRule_constSize _).2.2 θ hθ
  let v : ℕ → ℝ≥0∞ := fun T ↦ M.value θ fun _ ↦ ENNReal.ofReal (⌈c * Real.log T⌉₊ / Real.log T)
  have hv : Tendsto v atTop (𝓝 (M.value θ fun _ ↦ ENNReal.ofReal c)) := by
    simp only [v, hθ.2]
    refine ((continuous_closedValue hK hM hθ.1).tendsto _).comp (tendsto_pi_nhds.2 fun j ↦ ?_)
    exact (ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_nat_ceil_mul_div_atTop hc).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hv' : Tendsto (fun T ↦ ENNReal.ofReal
      |(v T).toReal - (M.value θ fun _ ↦ ENNReal.ofReal c).toReal|) atTop (𝓝 0) := by
    have h := ((ENNReal.tendsto_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (value_le_valueBound hK hM hθ.1 _))).comp hv).sub_const
        (M.value θ fun _ ↦ ENNReal.ofReal c).toReal
    rw [sub_self] at h
    simpa using ENNReal.tendsto_ofReal h.abs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hex.add hv') (fun _ ↦ zero_le) fun T ↦ ?_
  refine (lintegral_mono_ae (g := fun x ↦ ENNReal.ofReal
    |onlineRegret (M.target θ) x.2 / Real.log T - (M.value θ (sizeRatio T x.1)).toReal| +
      ENNReal.ofReal |(v T).toReal - (M.value θ fun _ ↦ ENNReal.ofReal c).toReal|) ?_).trans ?_
  · filter_upwards [ae_sourceCount_eq (M := M) (fun T _ ↦ ⌈c * Real.log T⌉₊)
      (M.sourcePlanTestCommit e S 0 T) T θ] with x hx
    have h : M.value θ (sizeRatio T x.1) = v T := by
      simp only [v]
      congr 1
      funext j
      rw [sizeRatio, hx j]
    rw [h, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
  · rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

end General

/-- [INC-P018, proof of Proposition `prop:literal`, Steps 1 and 3] **The model**, for given laws
`ν_t` of the source with finite and continuous divergences: the alternatives of `θ = 2` are the
parameters of `[0, 1]`, and `θ` is regular. -/
lemma exists_literal_model {S : Set ℝ} (hS : S = Set.Icc 0 1 ∪ {2}) {θ : S} (hθ : (θ : ℝ) = 2)
    {ν : S → Measure ℝ} (hP : ∀ t, IsProbabilityMeasure (ν t))
    (hI : ∀ t, ∀ᵐ x ∂(ν t), x ∈ Set.Icc (0 : ℝ) 1) (hfin : ∀ s t, klDiv (ν s) (ν t) ≠ ∞)
    (hcont : Continuous fun p : S × S ↦ klDiv (ν p.1) (ν p.2)) :
    ∃ M : StructuredModel S Bool Unit, (∀ t, M.source t () = ν t) ∧ M.HasContinuousDivergences ∧
      M.IsRegular θ ∧ M.alternatives θ = {t : S | (t : ℝ) ∈ Set.Icc (0 : ℝ) 1} := by
  have hcase (t : S) : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∨ (t : ℝ) = 2 := hS.subset t.property
  -- the means of the arms
  let m : ℝ → Bool → ℝ := fun t b ↦ if b then 7 / 10 - 2 / 5 * max 0 (t - 1) else 1 / 2
  have hmf (t : ℝ) : m t false = 1 / 2 := by simp [m]
  have hm1 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : m t true = 7 / 10 := by
    simp [m, max_eq_left (sub_nonpos.2 ht.2)]
  have hm2 : m 2 true = 3 / 10 := by norm_num [m]
  have hmI (t : S) (b : Bool) : m t b ∈ Set.Ioo (0 : ℝ) 1 := by
    cases b
    · rw [hmf]; norm_num
    · rcases hcase t with h | h
      · rw [hm1 h]; norm_num
      · rw [h, hm2]; norm_num
  let p : S → Bool → I := fun t b ↦ ⟨m t b, Set.Ioo_subset_Icc_self (hmI t b)⟩
  let p' : S → Unit → I := fun _ _ ↦ ⟨1 / 2, by norm_num⟩
  let M₀ : StructuredModel S Bool Unit := bernoulliSourceModel p p'
  have hM₀ : M₀.HasContinuousDivergences := by
    refine hasContinuousDivergences_bernoulliSourceModel (fun b ↦ ?_) (fun _ ↦ continuous_const) hmI
      fun _ _ ↦ by norm_num
    cases b <;> simp only [p, m, ite_true, Bool.false_eq_true, ite_false] <;> fun_prop
  let M : StructuredModel S Bool Unit :=
    { target := M₀.target
      source := fun t ↦ ProbabilityTheory.Kernel.const Unit (ν t)
      target_mem := M₀.target_mem
      source_mem := fun t ↦ ⟨inferInstance, fun _ ↦ hI t⟩ }
  have hM : M.HasContinuousDivergences :=
    ⟨hM₀.targetKL_ne_top, fun _ ↦ hfin, hM₀.continuous_targetKL, fun _ ↦ hcont⟩
  have hgapθ (k : Bool) : gap (M.target θ) k = 1 / 2 - m 2 k := by
    refine (gap_bernoulliSourceModel p p' (a := false) (fun k ↦ ?_) k).trans ?_
    · rw [← Subtype.coe_le_coe]
      cases k
      · exact le_rfl
      · simp only [p, hθ, hm2, hmf]; norm_num
    · simp only [p, hθ, hmf]
  have hpos : ∀ k ≠ false, 0 < gap (M.target θ) k := fun k hk ↦ by
    rw [hgapθ, Bool.eq_true_of_ne_false hk, hm2]
    norm_num
  have hbest : bestArm (M.target θ) = false := BatchedBandits.bestArm_eq_of_forall_gap_pos hpos
  have hopt : θ ∈ M.uniqueOptimal := fun k hk ↦ hpos k (hbest ▸ hk)
  have hsub : M.suboptimalAt (bestArm (M.target θ)) = {t : S | (t : ℝ) ∈ Set.Icc (0 : ℝ) 1} := by
    ext t
    rw [hbest]
    rcases hcase t with h | h
    · refine iff_of_true ?_ h
      have hg : gap (M.target t) false = 7 / 10 - 1 / 2 := by
        refine (gap_bernoulliSourceModel p p' (a := true) (fun k ↦ ?_) false).trans ?_
        · rw [← Subtype.coe_le_coe]
          cases k
          · simp only [p, hm1 h, hmf]; norm_num
          · exact le_rfl
        · simp only [p, hm1 h, hmf]
      rw [StructuredModel.suboptimalAt, Set.mem_ofPred, hg]
      norm_num
    · have ht : t = θ := Subtype.ext (h.trans hθ.symm)
      refine iff_of_false (fun h' ↦ ?_) fun h' ↦ ?_
      · rw [StructuredModel.suboptimalAt, Set.mem_ofPred, ht, hgapθ, hmf, sub_self] at h'
        exact lt_irrefl _ h'
      · have := (Set.mem_ofPred.1 h').2
        rw [h] at this
        norm_num at this
  have hkeep (t : S) : M.targetKL (bestArm (M.target θ)) θ t = 0 := by
    rw [hbest]
    refine (targetKL_bernoulliSourceModel p p' false θ t).trans ?_
    simp only [p, hmf, LMLExplore.klBer_self]
  have hclosed : IsClosed {t : S | (t : ℝ) ∈ Set.Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage continuous_subtypeVal
  have halt : M.alternatives θ = {t : S | (t : ℝ) ∈ Set.Icc (0 : ℝ) 1} := by
    rw [StructuredModel.alternatives, hsub]
    exact Set.sep_eq_self_iff_mem_true.2 fun t _ ↦ hkeep t
  have : CompactSpace S := isCompact_iff_compactSpace.1
    (hS ▸ isCompact_Icc.union isCompact_singleton)
  refine ⟨M, fun _ ↦ rfl, hM, (regular_of_dense (by simp) hM hopt).2.1 ?_, halt⟩
  rw [halt, StructuredModel.closedAlternatives, hsub, hclosed.closure_eq]
  exact (Set.sep_eq_self_iff_mem_true.2 fun t _ ↦ hkeep t).symm

/-- [INC-P018, Proposition `prop:literal`, claims (i) and (ii)] There is a model with `K = 2` and
one source, satisfying `ass:model`, and a regular `θ ∈ Θ_1`, such that, for the constant sizes
`N'(T) = ⌈c log T⌉` with `c > 0`:
(i) `v_T(Z_T) = ∞` for every `T ≥ 2`, `ℙ_θ`-almost surely, where `λ_T(ϑ)` is the sum over the source
samples of the logarithms of the version of `dν'_{θ,1}/dν'_{ϑ,1}` that is continuous on `[0, 1]`;
(ii) `Plan-Test-Commit` is consistent and `R_T / log T` converges in `L¹(ℙ_θ)` to
`V_θ(c) < V_θ(0) < ∞`. The source laws differ from those of the paper (`exists_pole_laws`). -/
theorem literal_failure :
    ∃ (Θ : Type) (_ : MetricSpace Θ) (_ : CompactSpace Θ) (_ : Nonempty Θ)
      (M : StructuredModel Θ Bool Unit) (θ : Θ),
      M.HasContinuousDivergences ∧ M.IsRegular θ ∧
      (∃ q : Θ → ℝ → ℝ≥0∞, ∀ ϑ, ContinuousOn (q ϑ) (Set.Icc 0 1) ∧
        q ϑ =ᵐ[M.source ϑ ()] (M.source θ ()).rnDeriv (M.source ϑ ())) ∧
      ∀ c : ℝ, 0 < c →
        (∀ q : Θ → ℝ → ℝ≥0∞, (∀ ϑ, ContinuousOn (q ϑ) (Set.Icc 0 1) ∧
            q ϑ =ᵐ[M.source ϑ ()] (M.source θ ()).rnDeriv (M.source ϑ ())) →
          ∀ T : ℕ, 2 ≤ T →
            ∀ᵐ s ∂(M.sourcePrior (fun T ↦ constSize fun _ ↦ ⌈c * Real.log T⌉₊) T θ),
              M.realisedValue θ T (fun ϑ ↦ ∑ i ∈ Finset.range (sourceCount () s),
                ENNReal.log (q ϑ (s.2 () i))) = ∞) ∧
        (∀ S : Schedule Bool, M.IsSlowSchedule S → ∀ e : Fin (Fintype.card Bool) ≃ Bool,
          M.IsConsistentLearner (M.sourcePrior fun T ↦ constSize fun _ ↦ ⌈c * Real.log T⌉₊)
            (M.sourcePlanTestCommit e S 0) ∧
          Tendsto (fun T : ℕ ↦
            ∫⁻ x, ENNReal.ofReal |onlineRegret (M.target θ) x.2 / Real.log T -
                (M.value θ fun _ ↦ ENNReal.ofReal c).toReal|
              ∂(priorGame (M.sourcePrior (fun T ↦ constSize fun _ ↦ ⌈c * Real.log T⌉₊) T θ)
                (M.target θ) (M.sourcePlanTestCommit e S 0 T) T)) atTop (𝓝 0)) ∧
        (M.value θ fun _ ↦ ENNReal.ofReal c) < M.value θ 0 ∧ M.value θ 0 < ∞ := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = Set.Icc 0 1 ∪ {2} := ⟨_, rfl⟩
  have hmem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : x ∈ S := hS ▸ .inl hx
  obtain ⟨θ, hθ⟩ : ∃ θ : S, (θ : ℝ) = 2 := ⟨⟨2, hS ▸ .inr rfl⟩, rfl⟩
  have hcomp : CompactSpace S := isCompact_iff_compactSpace.1
    (hS ▸ isCompact_Icc.union isCompact_singleton)
  have hne : Nonempty S := ⟨θ⟩
  obtain ⟨ν, hP, hI, hfin, hcont, hex, hzero⟩ := exists_pole_laws hS hθ
  obtain ⟨M, hsrc, hM, hreg, halt⟩ := exists_literal_model hS hθ hP hI hfin hcont
  have hK : 2 ≤ Fintype.card Bool := by simp
  -- the divergence of the source from the alternatives is bounded below
  have hpos : ∀ t ∈ M.alternatives θ, M.sourceKL () θ t ≠ 0 := fun t ht h0 ↦ by
    rw [halt] at ht
    rw [StructuredModel.sourceKL, hsrc, hsrc, klDiv_eq_zero_iff] at h0
    refine one_ne_zero (hzero t ht (fun _ ↦ 1) continuousOn_const ?_)
    rw [h0]
    exact (Measure.rnDeriv_self (ν t)).symm
  obtain ⟨u, hu, hmin⟩ : ∃ u ∈ M.alternatives θ, ∀ t ∈ M.alternatives θ,
      M.sourceKL () θ u ≤ M.sourceKL () θ t := by
    have hA : IsClosed (M.alternatives θ) := by
      rw [halt]
      exact isClosed_Icc.preimage continuous_subtypeVal
    refine hA.isCompact.exists_isMinOn ?_
      ((hM.continuous_sourceKL ()).comp (Continuous.prodMk_right θ)).continuousOn
    rw [halt]
    exact ⟨⟨0, hmem (by simp)⟩, by simp⟩
  refine ⟨S, inferInstance, hcomp, hne, M, θ, hM, hreg, ?_, fun c hc ↦ ⟨fun q hq T hT ↦ ?_,
    fun R hR e ↦ ⟨(exact_upper hK hM hR e fun _ ↦ isSizeRule_constSize _).1,
      tendsto_lintegral_abs_ceil hK hM hR e hreg hc.le⟩, ?_, ?_⟩⟩
  · choose q hq using hex
    exact ⟨q, fun t ↦ by simpa only [hsrc] using hq t⟩
  · -- the first source sample is an alternative of likelihood ratio `0`
    have hn : 0 < ⌈c * Real.log T⌉₊ :=
      Nat.ceil_pos.2 (mul_pos hc (Real.log_pos (by exact_mod_cast hT)))
    have hsample : ∀ᵐ s ∂(M.sourcePrior (fun T ↦ constSize fun _ ↦ ⌈c * Real.log T⌉₊) T θ),
        s.1 () = ⌈c * Real.log T⌉₊ ∧ s.2 () 0 ∈ Set.Icc (0 : ℝ) 1 := by
      rw [StructuredModel.sourcePrior, sourceLaw, ae_map_iff
        (measurable_sourceData (isSizeRule_constSize _).measurable).aemeasurable]
      · filter_upwards [ae_mem_unitSourceSpace (M.source_mem θ).2] with ω hω
        refine ⟨rfl, ?_⟩
        simp only [sourceData, constSize, hn, ite_true]
        exact hω () 0
      · exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter
          (measurableSet_Icc.preimage (by fun_prop))
    filter_upwards [hsample] with s ⟨hs1, hs2⟩
    refine realisedValue_eq_top hM (ϑ := ⟨s.2 () 0, hmem hs2⟩) (by rw [halt]; exact hs2) ?_
    by_contra hbot
    refine EReal.sum_ne_bot.1 hbot 0 (Finset.mem_range.2 ?_) ?_
    · rw [sourceCount, hs1]
      exact hn
    · have h := hzero ⟨s.2 () 0, hmem hs2⟩ hs2 _ (hq _).1 (by simpa only [hsrc] using (hq _).2)
      rw [ENNReal.log_eq_bot_iff]
      exact h
  · -- the source samples give some information against every alternative
    have hm0 := hpos u hu
    have hmtop := hM.sourceKL_ne_top () θ u
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ≥0, (δ : ℝ≥0∞) = min 1 (ENNReal.ofReal c * M.sourceKL () θ u) :=
      ⟨_, ENNReal.coe_toNNReal (by simp)⟩
    refine value_lt_value_zero hK hM hreg.1 ⟨u, hu⟩ (δ := δ) ?_ ?_ fun t ht ↦ ?_
    · rw [← ENNReal.coe_pos, hδ]
      exact lt_min one_pos (ENNReal.mul_pos (by simpa using hc) hm0)
    · rw [← ENNReal.coe_le_one_iff, hδ]
      exact min_le_left _ _
    · rw [hδ, Fintype.sum_unique]
      refine (min_le_right _ _).trans ?_
      gcongr
      exact hmin t ht
  · exact (value_le_valueBound hK hM hreg.1 0).trans_lt ENNReal.ofReal_lt_top

end Incognita.P018
