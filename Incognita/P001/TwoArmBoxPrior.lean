/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.TwoArmData
public import Incognita.P001.FourBatched

/-! # P001, `lem:K2-box`: the proper prior is almost carried by boxes

The proof of the frozen statement `Incognita.Statements.P001.twoArm_box_prior`, as in the paper:

* on the support of `Π_{λ,d}` the gap is `2d`, so the risk of a discrete policy is at most `2d`
  (`risk_le_ofReal_spread`, `spread_le_of_mem_Icc`), and `|m| ≤ M - d` puts `h = (m + v, m - v)`
  in the box `H_M = [-M, M]²`; hence, for every discrete policy `π` and every `M`,
  `∫ r(π, h) Π_{λ,d}(dh) ≤ sup_{h ∈ H_M} r(π, h) + 2d ℙ(|m| > M - d)`
  (`lintegral_risk_twoPointPrior_le`);
* taking the infimum over the batched policies and letting `M → ∞`,
  `B^♭(Π_{λ,d}) ≤ sup_M V^♭(H_M)` (`bayes_twoPointPrior_le_iSup_batchedValueOn`).

* the last line, `V_2 = sup_M V^♭(H_M)`, is the second claim of `prop:four`(b)
  (`Incognita.P001.four_batched`).

## Main statements

* `Incognita.P001.lintegral_risk_twoPointPrior_le`, the inequality of the paper's proof.
* `Incognita.P001.bayes_twoPointPrior_le_iSup_batchedValueOn`: `B^♭(Π_{λ,d}) ≤ sup_M V^♭(H_M)`.
* `Incognita.P001.twoArm_box_prior` [INC-P001, Lemma `lem:K2-box`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

/-- The risk of a discrete policy is at most the spread `max h - min h` (the time on the arms sums
to `1`). -/
lemma risk_le_ofReal_spread {α : Type*} [Fintype α] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (U : Ω → ℝ)
    (Y : Ω → α → C(ℝ≥0, ℝ)) (π : DiscretePolicy α) (h : α → ℝ) :
    π.risk P U Y h ≤ ENNReal.ofReal ((⨆ k, h k) - ⨅ k, h k) := by
  calc π.risk P U Y h ≤ ∫⁻ _, ENNReal.ofReal ((⨆ k, h k) - ⨅ k, h k) ∂P :=
        lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (loss_le (alloc_mem_allocations π _ _) h)
    _ = _ := by simp

/-- If every `h k` lies in `[m - d, m + d]`, the spread of `h` is at most `2d`. -/
lemma spread_le_of_mem_Icc {α : Type*} [Nonempty α] {h : α → ℝ} {m d : ℝ}
    (hh : ∀ k, h k ∈ Set.Icc (m - d) (m + d)) : (⨆ k, h k) - ⨅ k, h k ≤ 2 * d := by
  have h1 : (⨆ k, h k) ≤ m + d := ciSup_le fun k ↦ (hh k).2
  have h2 : m - d ≤ ⨅ k, h k := le_ciInf fun k ↦ (hh k).1
  linarith

/-- `Π_{λ,d}` is a probability measure. -/
lemma isProbabilityMeasure_twoPointPrior (lam d : ℝ) :
    IsProbabilityMeasure (TwoArm.twoPointPrior lam d) := by
  have hv : IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • (Measure.dirac d + Measure.dirac (-d))) := by
    constructor
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, measure_univ,
      smul_eq_mul]
    rw [one_add_one_eq_two, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  unfold TwoArm.twoPointPrior
  infer_instance

/-- The pointwise bound behind `lintegral_risk_twoPointPrior_le`: for `|v| ≤ d`, the spread of
`h = (m + v, m - v)` outside the box `[-M, M]²` is at most `2d 1{|m| > M - d}`. -/
lemma indicator_spread_le (M d m v : ℝ) (hv : |v| ≤ d) :
    (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-M) M)ᶜ.indicator
        (fun h : Fin 2 → ℝ ↦ ENNReal.ofReal ((⨆ k, h k) - ⨅ k, h k)) ![m + v, m - v] ≤
      {m : ℝ | M - d < |m|}.indicator (fun _ ↦ ENNReal.ofReal (2 * d)) m := by
  have hv' := abs_le.1 hv
  have hmem : ∀ k, (![m + v, m - v] : Fin 2 → ℝ) k ∈ Set.Icc (m - d) (m + d) := by
    intro k
    fin_cases k <;> simp <;> constructor <;> linarith
  by_cases hm : M - d < |m|
  · rw [Set.indicator_of_mem (show m ∈ {m : ℝ | M - d < |m|} from hm)]
    refine (Set.indicator_le_self _ _ _).trans ?_
    exact ENNReal.ofReal_le_ofReal (spread_le_of_mem_Icc hmem)
  · have hm' := abs_le.1 (not_lt.1 hm)
    have hin : (![m + v, m - v] : Fin 2 → ℝ) ∈ Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-M) M := by
      rw [Set.mem_univ_pi]
      intro k
      fin_cases k <;> simp <;> constructor <;> linarith
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hin)]
    exact bot_le

/-- **The inequality of the paper's proof of `lem:K2-box`**: for every discrete policy `π` and
every `M`, `∫ r(π, h) Π_{λ,d}(dh) ≤ sup_{h ∈ [-M, M]²} r(π, h) + 2d 𝒩(0, 1/λ)(|m| > M - d)`. On the
support of `Π_{λ,d}` the gap is `2d`, so `r(π, h) ≤ 2d`, and `|m| ≤ M - d` puts `h` in the box. -/
lemma lintegral_risk_twoPointPrior_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (U : Ω → ℝ) (Y : Ω → Fin 2 → C(ℝ≥0, ℝ))
    (π : DiscretePolicy (Fin 2)) (lam d M : ℝ) (hd : 0 ≤ d) :
    ∫⁻ h, π.risk P U Y h ∂TwoArm.twoPointPrior lam d ≤
      (⨆ h ∈ Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-M) M, π.risk P U Y h) +
        ENNReal.ofReal (2 * d) * gaussianReal 0 (1 / lam).toNNReal {m | M - d < |m|} := by
  set H : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-M) M with hH
  set S := ⨆ h ∈ H, π.risk P U Y h with hS
  set sp : (Fin 2 → ℝ) → ℝ≥0∞ := fun h ↦ ENNReal.ofReal ((⨆ k, h k) - ⨅ k, h k) with hsp
  have hHm : MeasurableSet H := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hspm : Measurable sp := ENNReal.measurable_ofReal.comp continuous_spread.measurable
  have hfm : Measurable fun p : ℝ × ℝ ↦ (![p.1 + p.2, p.1 - p.2] : Fin 2 → ℝ) := by fun_prop
  have hle : ∀ h, π.risk P U Y h ≤ S + Hᶜ.indicator sp h := by
    intro h
    by_cases hh : h ∈ H
    · exact (le_iSup₂ (f := fun h (_ : h ∈ H) ↦ π.risk P U Y h) h hh).trans le_self_add
    · rw [Set.indicator_of_mem (Set.mem_compl hh)]
      exact (risk_le_ofReal_spread U Y π h).trans le_add_self
  have := isProbabilityMeasure_twoPointPrior lam d
  have hbound : ∫⁻ h, Hᶜ.indicator sp h ∂TwoArm.twoPointPrior lam d ≤
      ENNReal.ofReal (2 * d) * gaussianReal 0 (1 / lam).toNNReal {m | M - d < |m|} := by
    have hgm : Measurable (Hᶜ.indicator sp) := hspm.indicator hHm.compl
    rw [TwoArm.twoPointPrior, lintegral_map hgm hfm,
      lintegral_prod (fun p : ℝ × ℝ ↦ Hᶜ.indicator sp ![p.1 + p.2, p.1 - p.2])
        (hgm.comp hfm).aemeasurable,
      ← lintegral_indicator_const (measurableSet_lt measurable_const continuous_abs.measurable)]
    refine lintegral_mono fun m ↦ ?_
    rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    have h1 := indicator_spread_le M d m d (by rw [abs_of_nonneg hd])
    have h2 := indicator_spread_le M d m (-d) (by rw [abs_neg, abs_of_nonneg hd])
    calc (1 / 2 : ℝ≥0∞) • (Hᶜ.indicator sp ![m + d, m - d] + Hᶜ.indicator sp ![m + -d, m - -d])
        ≤ (1 / 2 : ℝ≥0∞) • ({m : ℝ | M - d < |m|}.indicator (fun _ ↦ ENNReal.ofReal (2 * d)) m +
            {m : ℝ | M - d < |m|}.indicator (fun _ ↦ ENNReal.ofReal (2 * d)) m) := by
          gcongr
      _ = {m : ℝ | M - d < |m|}.indicator (fun _ ↦ ENNReal.ofReal (2 * d)) m := by
          rw [← two_mul, smul_eq_mul, ← mul_assoc, one_div,
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  calc ∫⁻ h, π.risk P U Y h ∂TwoArm.twoPointPrior lam d
      ≤ ∫⁻ h, S + Hᶜ.indicator sp h ∂TwoArm.twoPointPrior lam d := lintegral_mono hle
    _ = S + ∫⁻ h, Hᶜ.indicator sp h ∂TwoArm.twoPointPrior lam d := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := add_le_add le_rfl hbound

/-- **`B^♭(Π_{λ,d}) ≤ sup_M V^♭([-M, M]²)`** [INC-P001, Lemma `lem:K2-box`, the proof without its
last line]: the infimum over the batched policies of `lintegral_risk_twoPointPrior_le`, with
`M = n + d` and `𝒩(0, 1/λ)(|m| > n) → 0`. With `V_2 = sup_M V^♭([-M, M]²)` (`prop:four`(b), the
frozen statement `four_batched`) it is `twoArm_box_prior`. -/
lemma bayes_twoPointPrior_le_iSup_batchedValueOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → ℝ} {Y : Ω → Fin 2 → C(ℝ≥0, ℝ)} (hP : IsStrongModel (Fin 2) P U Y)
    (lam d : ℝ) (hd : 0 < d) :
    ⨅ (π : DiscretePolicy (Fin 2)) (_ : π.IsBatched),
        ∫⁻ h, π.risk P U Y h ∂TwoArm.twoPointPrior lam d ≤
      ⨆ (M : ℝ) (_ : 0 < M),
        batchedValueOn (Fin 2) P U Y (Set.univ.pi fun _ ↦ Set.Icc (-M) M) := by
  have := hP.isProbabilityMeasure
  set L := ⨆ (M : ℝ) (_ : 0 < M),
    batchedValueOn (Fin 2) P U Y (Set.univ.pi fun _ ↦ Set.Icc (-M) M) with hL
  set γ := gaussianReal 0 (1 / lam).toNNReal with hγ
  set c := ENNReal.ofReal (2 * d) with hc
  have hstep : ∀ n : ℕ, ⨅ (π : DiscretePolicy (Fin 2)) (_ : π.IsBatched),
      ∫⁻ h, π.risk P U Y h ∂TwoArm.twoPointPrior lam d ≤ L + c * γ {m | (n : ℝ) < |m|} := by
    intro n
    have hM : (0 : ℝ) < n + d := by positivity
    have hV : batchedValueOn (Fin 2) P U Y (Set.univ.pi fun _ ↦ Set.Icc (-(n + d)) (n + d)) ≤
        L :=
      le_iSup₂ (f := fun (M : ℝ) (_ : 0 < M) ↦
        batchedValueOn (Fin 2) P U Y (Set.univ.pi fun _ ↦ Set.Icc (-M) M)) ((n : ℝ) + d) hM
    refine le_trans ?_ (add_le_add hV le_rfl)
    unfold batchedValueOn
    rw [ENNReal.iInf_add]
    refine le_iInf fun π ↦ ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun hπ ↦ (iInf₂_le π hπ).trans ?_
    have := lintegral_risk_twoPointPrior_le (P := P) U Y π lam d ((n : ℝ) + d) hd.le
    rwa [add_sub_cancel_right] at this
  have h0 := tendsto_measure_iInter_atTop (μ := γ) (s := fun n : ℕ ↦ {m : ℝ | (n : ℝ) < |m|})
    (fun _ ↦ (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet)
    (fun _ _ hij _ hm ↦ by
      simp only [Set.mem_ofPred_eq] at hm ⊢
      exact lt_of_le_of_lt (Nat.cast_le.2 hij) hm) ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ n : ℕ, {m : ℝ | (n : ℝ) < |m|}) = ∅ := by
    ext m
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    exact exists_nat_ge |m|
  rw [hempty, measure_empty] at h0
  have htend : Tendsto (fun n : ℕ ↦ L + c * γ {m | (n : ℝ) < |m|}) atTop (𝓝 (L + c * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.ofReal_ne_top))
  rw [mul_zero, add_zero] at htend
  exact ge_of_tendsto' htend hstep

/-- [INC-P001, Lemma `lem:K2-box`] Let `λ, d > 0`. Then `V_2 ≥ B^♭(Π_{λ,d})`, where `Π_{λ,d}` is the
law of `h = (m + v, m - v)` when `m ∼ 𝒩(0, 1/λ)` and `v = ±d` with probability `½` each,
independently, and `B^♭(Π) = inf_{π batched} ∫ r(π, h) Π(dh)`. As in the paper:
`B^♭(Π_{λ,d}) ≤ sup_M V^♭([-M, M]²)` (`bayes_twoPointPrior_le_iSup_batchedValueOn`) `= V_2`
(`four_batched`). The hypothesis `0 < λ` is not used (`nolint unusedArguments`: the signature is
fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem twoArm_box_prior
    {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (U : Ω → ℝ)
    (Y : Ω → Fin 2 → ContinuousMap NNReal ℝ)
    (hP : Incognita.StochasticBandits.LimitGame.IsStrongModel (Fin 2) P U Y)
    (lam d : ℝ) (_hlam : 0 < lam) (hd : 0 < d) :
    ⨅ (π : Incognita.StochasticBandits.LimitGame.DiscretePolicy (Fin 2)) (_ : π.IsBatched),
        ∫⁻ h, π.risk P U Y h ∂Incognita.StochasticBandits.TwoArm.twoPointPrior lam d ≤
      Incognita.StochasticBandits.LimitGame.value (Fin 2) :=
  (bayes_twoPointPrior_le_iSup_batchedValueOn hP lam d hd).trans (four_batched P U Y hP).2.ge

end Incognita.P001
