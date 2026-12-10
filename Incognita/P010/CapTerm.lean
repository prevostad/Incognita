/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Moments.Hoeffding
public import Incognita.TransferBandits.BlockCappedUCB
public import Incognita.TransferBandits.LawTransferUpper
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.ZetaValues

/-! # P010, `lem:termB`: the cap is valid for fixed sizes

Proof of [INC-P010, Lemma `lem:termB`], following the paper: with fixed sizes `n`, the block of
the last `b_t` source values of the optimal arm `k⋆` is a block of `b_t` independent values of law
`ν'_{k⋆}`, and Hoeffding's inequality at the deviation `w` gives `P'(Γ_{k⋆}(t) < μ⋆) ≤ e^{-2 b_t w²}
≤ t^{-2}`; summing over `t ≥ 2` gives at most `π²/6 - 1 ≤ 0.65`.

## Main statements

* `Incognita.P010.bcucbMargin_pos`: `w > 0` when `L ∈ (0,1)^K`.
* `Incognita.P010.measureReal_bcucbCap_lt_le`: the bound `t^{-2}` at one round.
* `Incognita.P010.sum_Ico_one_div_sq_le`: `∑_{t = K}^{T-1} t^{-2} ≤ 0.65` for `K ≥ 2`.
* `Incognita.P010.cap_term`: the frozen statement `Incognita.Statements.P010.cap_term`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Incognita.TransferBandits

namespace Incognita.P010

section Steps

variable {α : Type*}

/-- The margin `w = (1 - max_k L_k) / 4` of `BC-UCB` is positive when `L ∈ (0,1)^K`
[INC-P010, Section `sec:main`]. -/
lemma bcucbMargin_pos [Finite α] [Nonempty α] {L : α → ℝ} (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) :
    0 < bcucbMargin L := by
  obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := L)
  have := (hL k).2
  unfold bcucbMargin
  rw [← hk]
  linarith

/-- `∑_{t = K}^{T-1} t^{-2} ≤ ∑_{t ≥ 2} t^{-2} = π²/6 - 1 ≤ 0.65` for `K ≥ 2`
[INC-P010, proof of Lemma `lem:termB`, last line]. -/
lemma sum_Ico_one_div_sq_le {K : ℕ} (hK : 2 ≤ K) (T : ℕ) :
    ∑ t ∈ Ico K T, 1 / (t : ℝ) ^ 2 ≤ 0.65 := by
  have hf : ∀ t : ℕ, 0 ≤ 1 / (t : ℝ) ^ 2 := fun t ↦ by positivity
  have hsub : Ico K T ⊆ Ico 2 (T + 2) := fun t ht ↦ by
    simp only [mem_Ico] at ht ⊢
    omega
  have hrange := sum_range_add_sum_Ico (fun t : ℕ ↦ 1 / (t : ℝ) ^ 2) (by omega : 2 ≤ T + 2)
  have hzeta := sum_le_hasSum (range (T + 2)) (fun t _ ↦ hf t) hasSum_zeta_two
  have hpi : Real.pi ^ 2 < 3.1416 ^ 2 :=
    pow_lt_pow_left₀ Real.pi_lt_d4 Real.pi_pos.le two_ne_zero
  have h2 : ∑ t ∈ range 2, 1 / (t : ℝ) ^ 2 = 1 := by simp [sum_range_succ]
  calc ∑ t ∈ Ico K T, 1 / (t : ℝ) ^ 2 ≤ ∑ t ∈ Ico 2 (T + 2), 1 / (t : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ hf t
    _ ≤ 0.65 := by linarith

variable [Fintype α] [MeasurableSpace α]

omit [Fintype α] [MeasurableSpace α] in
/-- The cap of the arm `k` at the round `t`, for the source data of the constant sizes `n`, is a
measurable function of the source point. -/
lemma measurable_bcucbCap_constSize (L : α → ℝ) (n : α → ℕ) (t : ℕ) (k : α) :
    Measurable fun ω : SourceSpace α ↦ bcucbCap L (sourceData (constSize n) ω) t k := by
  have hD : Measurable (sourceData (constSize n) : SourceSpace α → Source α) :=
    measurable_sourceData measurable_const
  unfold bcucbCap
  refine Measurable.ite ?_ (measurable_coe_real_ereal.comp
    ((((measurable_blockMean _ k).comp hD).add_const _).add_const _)) measurable_const
  exact measurableSet_le measurable_const ((measurable_pi_apply k).comp (measurable_fst.comp hD))

omit [Fintype α] in
/-- [INC-P010, proof of Lemma `lem:termB`, display] For fixed sizes `n`, a law `ν'` on `[0, 1]`, a
level `m ≤ μ'_k + L_k`, `w > 0` and `t ≥ 2`, the cap of `k` at the round `t` is below `m` with
`P'_{ν'}`-probability at most `t^{-2}`: Hoeffding's inequality on the last `b_t` values of the
sample of `k`, which are `b_t` independent values of law `ν'_k`. -/
lemma measureReal_bcucbCap_lt_le {L : α → ℝ} (hw : 0 < bcucbMargin L) {ν' : Kernel α ℝ}
    (hν' : ν' ∈ unitBandits α) {k : α} {m : ℝ} (hm : m - L k ≤ (ν' k)[id]) (n : α → ℕ) {t : ℕ}
    (ht : 2 ≤ t) :
    (sourceMeasure ν').real {ω | bcucbCap L (sourceData (constSize n) ω) t k < (m : EReal)} ≤
      1 / (t : ℝ) ^ 2 := by
  have := hν'.1
  set b := bcucbBlock L t with hb_def
  set w := bcucbMargin L with hw_def
  have ht1 : (1 : ℝ) < t := by exact_mod_cast ht
  have hlog : 0 < Real.log t := Real.log_pos ht1
  have hw2 : 0 < w ^ 2 := by positivity
  have hbw : Real.log t ≤ b * w ^ 2 := by
    rw [← div_le_iff₀ hw2]
    exact Nat.le_ceil _
  have hbpos : (0 : ℝ) < b := by
    have : 0 < (b : ℝ) * w ^ 2 := hlog.trans_le hbw
    exact pos_of_mul_pos_left this hw2.le
  by_cases hb : b ≤ n k
  swap
  · have hempty : {ω : SourceSpace α | bcucbCap L (sourceData (constSize n) ω) t k <
        (m : EReal)} = ∅ := by
      ext ω
      simp [bcucbCap, sourceData, constSize, ← hb_def, hb]
    rw [hempty, measureReal_empty]
    positivity
  -- the block of the last `b` values of the sample of `k`
  set Z : ℕ → SourceSpace α → ℝ := fun i ω ↦ ω.2 k (n k - b + i) with hZ
  have hind : iIndepFun Z (sourceMeasure ν') :=
    (iIndepFun_stack_sourceMeasure ν' k).precomp fun i j hij ↦ by simpa using hij
  have hmeas : ∀ i, Measurable (Z i) := fun i ↦ by fun_prop
  have hbound : ∀ i, ∀ᵐ ω ∂(sourceMeasure ν'), Z i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    have h := hν'.2 k
    rw [← map_eval_sourceMeasure ν' k (n k - b + i)] at h
    exact ae_of_ae_map (hmeas i).aemeasurable h
  have hmean : ∀ i, (sourceMeasure ν')[Z i] = (ν' k)[id] := fun i ↦ by
    rw [← map_eval_sourceMeasure ν' k (n k - b + i),
      integral_map (hmeas i).aemeasurable aestronglyMeasurable_id]
    rfl
  have hsubset : {ω : SourceSpace α | bcucbCap L (sourceData (constSize n) ω) t k <
      (m : EReal)} ⊆ {ω | ∑ i ∈ range b, Z i ω ≤ b * (ν' k)[id] - b * w} := by
    intro ω hω
    have hcap : bcucbCap L (sourceData (constSize n) ω) t k =
        ((blockMean (sourceData (constSize n) ω) b k + L k + w : ℝ) : EReal) := by
      unfold bcucbCap
      split_ifs with h
      · rfl
      · exact absurd hb h
    have hmean_eq : blockMean (sourceData (constSize n) ω) b k = (∑ i ∈ range b, Z i ω) / b := by
      change (∑ j ∈ Ico (n k - b) (n k), (if j < n k then ω.2 k j else 0)) / (b : ℝ) = _
      congr 1
      rw [sum_Ico_eq_sum_range, Nat.sub_sub_self hb]
      refine sum_congr rfl fun i hi ↦ ?_
      have : n k - b + i < n k := by
        simp only [mem_range] at hi
        omega
      simp [this, hZ]
    simp only [Set.mem_ofPred_eq, hcap, EReal.coe_lt_coe_iff, hmean_eq] at hω
    simp only [Set.mem_ofPred_eq]
    have h1 : (∑ i ∈ range b, Z i ω) / b < m - L k - w := by linarith
    rw [div_lt_iff₀ hbpos] at h1
    nlinarith
  calc (sourceMeasure ν').real {ω | bcucbCap L (sourceData (constSize n) ω) t k < (m : EReal)}
      ≤ (sourceMeasure ν').real {ω | ∑ i ∈ range b, Z i ω ≤ b * (ν' k)[id] - b * w} :=
        measureReal_mono hsubset
    _ ≤ Real.exp (-2 * (b * w) ^ 2 / b) :=
        Incognita.measureReal_sum_range_le_sub_le hind (fun i ↦ (hmeas i).aemeasurable)
          hbound hmean b (by positivity)
    _ ≤ Real.exp (-(2 * Real.log t)) := by
        gcongr
        rw [show -2 * ((b : ℝ) * w) ^ 2 / b = -(2 * (b * w ^ 2)) by field_simp]
        linarith
    _ = 1 / (t : ℝ) ^ 2 := by
        rw [Real.exp_neg, show 2 * Real.log t = Real.log ((t : ℝ) ^ 2) by
          rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity), one_div]

end Steps

/-- [INC-P010, Lemma `lem:termB`] Let `K ≥ 2`, `L ∈ (0,1)^K`, `(ν, ν') ∈ 𝒫_L`, `a` a suboptimal
arm, `k⋆` an optimal arm and `T ≥ 3`. For every `n ∈ ℕ^K` and every `t ≥ 2`, with the source data
`D` of the constant size rule `N' ≡ n`, `P'_{ν'}(Γ_{k⋆}(t) < μ⋆) ≤ t^{-2}`; hence
`E'_{ν'}[E_cap] ≤ ∑_{t ≥ 2} t^{-2} ≤ 0.65`. The suboptimal arm `a` and `T ≥ 3` are not used. -/
@[nolint unusedArguments]
theorem cap_term {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {L : α → ℝ}
    (hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1) {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L)
    {a k₀ : α}
    (_ha : ∃ b, (ν a)[id] < (ν b)[id]) (hk₀ : (ν k₀)[id] = bestMean ν) {T : ℕ} (_hT : 3 ≤ T)
    (n : α → ℕ) :
    (∀ t : ℕ, 2 ≤ t →
      (sourceMeasure ν').real
          {ω | bcucbCap L (sourceData (constSize n) ω) t k₀ < (bestMean ν : EReal)} ≤
        1 / (t : ℝ) ^ 2) ∧
      ∫ ω, (capTerm L (sourceData (constSize n) ω) k₀ (bestMean ν) T : ℝ)
          ∂(sourceMeasure ν') ≤ 0.65 := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hν' := hνν'.2.1
  have := hν'.1
  have hw := bcucbMargin_pos hL
  have hm : bestMean ν - L k₀ ≤ (ν' k₀)[id] := by
    have := (abs_le.mp (hνν'.2.2 k₀)).2
    rw [hk₀] at this
    linarith
  have h1 : ∀ t : ℕ, 2 ≤ t →
      (sourceMeasure ν').real
          {ω | bcucbCap L (sourceData (constSize n) ω) t k₀ < (bestMean ν : EReal)} ≤
        1 / (t : ℝ) ^ 2 :=
    fun t ht ↦ measureReal_bcucbCap_lt_le hw hν' hm n ht
  refine ⟨h1, ?_⟩
  set E : ℕ → Set (SourceSpace α) :=
    fun t ↦ {ω | bcucbCap L (sourceData (constSize n) ω) t k₀ < (bestMean ν : EReal)} with hE
  have hEm : ∀ t, MeasurableSet (E t) := fun t ↦
    measurableSet_lt (measurable_bcucbCap_constSize L n t k₀) measurable_const
  have hcap : ∀ ω, (capTerm L (sourceData (constSize n) ω) k₀ (bestMean ν) T : ℝ) =
      ∑ t ∈ Ico (Fintype.card α) T, (E t).indicator 1 ω := by
    intro ω
    rw [capTerm, card_filter]
    push_cast
    refine sum_congr rfl fun t _ ↦ ?_
    simp only [Set.indicator_apply, hE, Set.mem_ofPred_eq, Pi.one_apply]
  simp_rw [hcap]
  rw [integral_finsetSum (f := fun t ω ↦ (E t).indicator 1 ω) _
    fun t _ ↦ (integrable_const 1).indicator (hEm t)]
  calc ∑ t ∈ Ico (Fintype.card α) T, ∫ ω, (E t).indicator 1 ω ∂(sourceMeasure ν')
      = ∑ t ∈ Ico (Fintype.card α) T, (sourceMeasure ν').real (E t) :=
        sum_congr rfl fun t _ ↦ integral_indicator_one (hEm t)
    _ ≤ ∑ t ∈ Ico (Fintype.card α) T, 1 / (t : ℝ) ^ 2 :=
        sum_le_sum fun t ht ↦ h1 t (by simp only [mem_Ico] at ht; omega)
    _ ≤ 0.65 := sum_Ico_one_div_sq_le hK T

end Incognita.P010
