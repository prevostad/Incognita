/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.KInf.Shift
public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.StrictConvex
public import Incognita.P013.ProgrammeShape
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import TauCeti.InformationTheory.KullbackLeibler.Variational

/-! # P013: the projection on the laws of mean at least `μ`

[INC-P013, Lemma `lem:projection`]. For a law `P` on `[0, 1]` and `μ ∈ (m(P), 1)`, the divergence
`𝒦_inf(P, μ)` is in `(0, ∞)`, and exactly one law `Q⋆` of mean at least `μ` attains it; its mean is
`μ`.

Uniqueness: two minimisers `Q₁`, `Q₂` coincide on a set `A` with `P(A) = 1`, by the equality case of
the convexity of `KL(P, ·)`. Let `φ` be the identity on `A` and `1` off `A`. Then `φ` leaves `P`
unchanged, so by data processing the image of `Q_i` by `φ` is a minimiser too, and all minimisers
have mean `μ`. As `φ(x) ≥ x`, this forces `φ(x) = x` for `Q_i`-almost every `x`: off `A`, both laws
are carried by `{1}`, with the same mass. This replaces the Lebesgue decompositions of the
paper, and the discussion of whether `P` has an atom at `1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P013

/-- A mixture of two laws of `[0, 1]` is a law of `[0, 1]`, whose mean is the mixture of the
means: `Incognita.BatchedBandits.mix_mem_unitLaws` for `ProbabilityMeasure ℝ`, with weights in
`ℝ≥0`. -/
lemma exists_mem_unitIntervalLaws_mix {Q R : ProbabilityMeasure ℝ} (hQ : Q ∈ unitIntervalLaws)
    (hR : R ∈ unitIntervalLaws) {a b : ℝ≥0} (hab : a + b = 1) :
    ∃ S ∈ unitIntervalLaws, (S : Measure ℝ) = a • (Q : Measure ℝ) + b • (R : Measure ℝ) ∧
      (S : Measure ℝ)[id] = (a : ℝ) * (Q : Measure ℝ)[id] + (b : ℝ) * (R : Measure ℝ)[id] := by
  have ha : (1 : ℝ) - b = a := by
    rw [← NNReal.coe_one, ← hab]
    push_cast
    ring
  have h := BatchedBandits.mix_mem_unitLaws
    ⟨inferInstance, mem_unitIntervalLaws_iff.1 hQ⟩ ⟨inferInstance, mem_unitIntervalLaws_iff.1 hR⟩
    b.coe_nonneg (by linarith [a.coe_nonneg] : (b : ℝ) ≤ 1)
  rw [ha, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal] at h
  exact ⟨⟨_, h.1.1⟩, mem_unitIntervalLaws_iff.2 h.1.2, rfl, h.2⟩

variable {P : ProbabilityMeasure ℝ} {μ : ℝ}

/-- [INC-P013, Lemma `lem:projection`], finiteness: `𝒦_inf(P, μ) < ∞` for `μ < 1`, whatever the
mean of `P`: it is at most `dInf unitLaws P μ`, which is finite. -/
lemma kInfUpper_unitIntervalLaws_lt_top (hP : P ∈ unitIntervalLaws) (hμ1 : μ < 1) :
    kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) P μ < ∞ :=
  (BatchedBandits.Relations.kInfUpper_unitIntervalLaws_le_dInf_unitLaws P μ).trans_lt
    (BatchedBandits.dInf_unitLaws_ne_top
      ⟨inferInstance, mem_unitIntervalLaws_iff.1 hP⟩ hμ1).lt_top

/-- [INC-P013, Lemma `lem:projection`], existence: `𝒦_inf(P, μ)` is attained. -/
lemma exists_klDiv_eq_kInfUpper (P : ProbabilityMeasure ℝ) (hμ1 : μ ≤ 1) :
    ∃ Q ∈ unitIntervalLaws, μ ≤ (Q : Measure ℝ)[id] ∧ klDiv (P : Measure ℝ) Q =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) P μ := by
  have hcpt : IsCompact (unitIntervalLaws ∩
      (fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ)[id]) ⁻¹' Set.Ici μ) :=
    isCompact_unitIntervalLaws.of_isClosed_subset
      (continuousOn_integral_id_unitIntervalLaws.preimage_isClosed_of_isClosed
        isCompact_unitIntervalLaws.isClosed isClosed_Ici) Set.inter_subset_left
  have hne : (unitIntervalLaws ∩ (fun Q : ProbabilityMeasure ℝ ↦ (Q : Measure ℝ)[id]) ⁻¹'
      Set.Ici μ).Nonempty :=
    ⟨diracProba 1, diracProba_one_mem_unitIntervalLaws, by
      rw [Set.mem_preimage, Set.mem_Ici]
      simpa [diracProba] using hμ1⟩
  obtain ⟨Q, hQ, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn
    (f := fun Q : ProbabilityMeasure ℝ ↦ klDiv (P : Measure ℝ) Q) hne hcpt
    ((TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
      (g := fun Q ↦ (P, Q)) (by fun_prop)).lowerSemicontinuousOn _)
  exact ⟨Q, hQ.1, hQ.2, le_antisymm (le_kInfUpper_iff.2 fun R hR hμR ↦ hmin ⟨hR, hμR⟩)
    (kInfUpper_le hQ.1 hQ.2)⟩

section Minimiser

variable {Q Q₁ Q₂ : ProbabilityMeasure ℝ}

/-- [INC-P013, Lemma `lem:projection`]: every minimiser has mean `μ`. -/
lemma integral_id_eq_of_klDiv_eq_kInfUpper (hP : P ∈ unitIntervalLaws)
    (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) (hQ : Q ∈ unitIntervalLaws)
    (hQμ : μ ≤ (Q : Measure ℝ)[id]) (hQK : klDiv (P : Measure ℝ) Q =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ) :
    (Q : Measure ℝ)[id] = μ := by
  by_contra hne
  have hlt : μ < (Q : Measure ℝ)[id] := lt_of_le_of_ne hQμ (Ne.symm hne)
  have hpos := kInfUpper_unitIntervalLaws_pos hP hμ hμ1.le
  have htop := kInfUpper_unitIntervalLaws_lt_top hP hμ1
  set m := (P : Measure ℝ)[id] with hm
  set q := (Q : Measure ℝ)[id] with hq
  have hqm : 0 < q - m := by linarith
  -- the mixture of `P` and `Q` of mean `μ` has a smaller divergence
  set t : ℝ≥0 := ⟨(μ - m) / (q - m), div_nonneg (by linarith) hqm.le⟩ with ht
  have ht1 : t < 1 := by
    rw [← NNReal.coe_lt_coe]
    exact (div_lt_one hqm).2 (by linarith)
  obtain ⟨S, hS, hSeq, hSm⟩ := exists_mem_unitIntervalLaws_mix hP hQ (tsub_add_cancel_of_le ht1.le)
  have hmean : μ ≤ (S : Measure ℝ)[id] := by
    have h2 : (t : ℝ) * (q - m) = μ - m := div_mul_cancel₀ _ hqm.ne'
    rw [hSm, NNReal.coe_sub ht1.le, NNReal.coe_one, ← hm, ← hq]
    linarith
  have h := TauCeti.klDiv_smul_add_smul_smul_add_smul_le (μ₁ := (P : Measure ℝ))
    (μ₂ := (P : Measure ℝ)) (ν₁ := (P : Measure ℝ)) (ν₂ := (Q : Measure ℝ)) (1 - t) t
  rw [← add_smul, tsub_add_cancel_of_le ht1.le, one_smul, klDiv_self, mul_zero, zero_add,
    ← hSeq, hQK] at h
  have hle : kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) P μ ≤ klDiv (P : Measure ℝ) S := kInfUpper_le hS hmean
  refine (hle.trans h).not_gt ?_
  calc _ < 1 * _ := ENNReal.mul_lt_mul_left hpos.ne' htop.ne (by exact_mod_cast ht1)
    _ = _ := one_mul _

/-- [INC-P013, Lemma `lem:projection`], uniqueness: two minimisers are equal. -/
lemma eq_of_klDiv_eq_kInfUpper (hP : P ∈ unitIntervalLaws)
    (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1)
    (hQ₁ : Q₁ ∈ unitIntervalLaws) (hQμ₁ : μ ≤ (Q₁ : Measure ℝ)[id])
    (hQK₁ : klDiv (P : Measure ℝ) Q₁ =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ)
    (hQ₂ : Q₂ ∈ unitIntervalLaws) (hQμ₂ : μ ≤ (Q₂ : Measure ℝ)[id])
    (hQK₂ : klDiv (P : Measure ℝ) Q₂ =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ) :
    Q₁ = Q₂ := by
  classical
  have htop := (kInfUpper_unitIntervalLaws_lt_top hP hμ1).ne
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by rw [← two_mul, mul_inv_cancel₀ two_ne_zero]
  -- the two minimisers coincide on a set `A` of full `P`-measure
  obtain ⟨S, hS, hSeq, hSm⟩ := exists_mem_unitIntervalLaws_mix hQ₁ hQ₂ hhalf
  have hSμ : μ ≤ (S : Measure ℝ)[id] := by
    rw [hSm]
    push_cast
    linarith
  obtain ⟨A, hA, hPA, hres⟩ := exists_restrict_eq_of_klDiv_add_klDiv_le
    (hQK₁.trans_ne htop) (hQK₂.trans_ne htop) (by
      rw [hQK₁, hQK₂, ← hSeq, two_mul]
      exact add_le_add (kInfUpper_le hS hSμ) (kInfUpper_le hS hSμ))
  have hφm : Measurable (A.piecewise id fun _ ↦ (1 : ℝ)) :=
    measurable_id.piecewise hA measurable_const
  have hPφ : (P : Measure ℝ).map (A.piecewise id fun _ ↦ (1 : ℝ)) = P := by
    conv_rhs => rw [← Measure.map_id (μ := (P : Measure ℝ))]
    refine Measure.map_congr ?_
    filter_upwards [show ∀ᵐ x ∂(P : Measure ℝ), x ∈ A from hPA] with x hx
    rw [Set.piecewise_eq_of_mem _ _ _ hx]
  -- a minimiser is its own image by `φ`: off `A`, it is carried by `{1}`
  have key : ∀ {Q : ProbabilityMeasure ℝ}, Q ∈ unitIntervalLaws → μ ≤ (Q : Measure ℝ)[id] →
      klDiv (P : Measure ℝ) Q = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) P μ →
      (Q : Measure ℝ) = (Q : Measure ℝ).restrict A +
        (1 - (Q : Measure ℝ) A) • Measure.dirac (1 : ℝ) := by
    intro Q hQ hQμ hQK
    have hQ' := mem_unitIntervalLaws_iff.1 hQ
    have hle : ∀ᵐ x ∂(Q : Measure ℝ), x ≤ A.piecewise id (fun _ ↦ (1 : ℝ)) x ∧
        A.piecewise id (fun _ ↦ (1 : ℝ)) x ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [hQ'] with x hx
      by_cases h : x ∈ A
      · simpa [Set.piecewise_eq_of_mem _ _ _ h] using hx
      · simpa [Set.piecewise_eq_of_notMem _ _ _ h] using hx.2
    set R : ProbabilityMeasure ℝ := ⟨(Q : Measure ℝ).map (A.piecewise id fun _ ↦ (1 : ℝ)),
      ⟨by rw [Measure.map_apply hφm .univ, Set.preimage_univ, measure_univ]⟩⟩
    have hRe : (R : Measure ℝ) = (Q : Measure ℝ).map (A.piecewise id fun _ ↦ (1 : ℝ)) := rfl
    have hRmem : R ∈ unitIntervalLaws := by
      rw [mem_unitIntervalLaws_iff, hRe, ae_map_iff hφm.aemeasurable
        (p := (· ∈ Set.Icc (0 : ℝ) 1)) measurableSet_Icc]
      exact hle.mono fun x hx ↦ hx.2
    have hφi : Integrable (A.piecewise id fun _ ↦ (1 : ℝ)) (Q : Measure ℝ) :=
      .of_mem_Icc 0 1 hφm.aemeasurable (hle.mono fun x hx ↦ hx.2)
    have hRm : (R : Measure ℝ)[id] = ∫ x, A.piecewise id (fun _ ↦ (1 : ℝ)) x ∂(Q : Measure ℝ) := by
      rw [hRe, integral_map hφm.aemeasurable (by fun_prop)]
      rfl
    have hQi := integrable_id_of_mem_unitIntervalLaws hQ
    have hRμ : μ ≤ (R : Measure ℝ)[id] :=
      hQμ.trans (hRm ▸ integral_mono_ae hQi hφi (hle.mono fun x hx ↦ hx.1))
    have hRK : klDiv (P : Measure ℝ) R = kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
        (fun Q ↦ (Q : Measure ℝ)[id]) P μ := by
      refine le_antisymm ?_ (kInfUpper_le hRmem hRμ)
      rw [← hQK, hRe]
      conv_lhs => rw [← hPφ]
      exact klDiv_map_le _ _ hφm
    have heq := (integral_eq_iff_of_ae_le hQi hφi (hle.mono fun x hx ↦ hx.1)).1 (by
      rw [← hRm, integral_id_eq_of_klDiv_eq_kInfUpper hP hμ hμ1 hRmem hRμ hRK,
        integral_id_eq_of_klDiv_eq_kInfUpper hP hμ hμ1 hQ hQμ hQK])
    calc (Q : Measure ℝ) = (Q : Measure ℝ).map (A.piecewise id fun _ ↦ (1 : ℝ)) := by
          rw [← Measure.map_congr heq, Measure.map_id]
      _ = ((Q : Measure ℝ).restrict A).map (A.piecewise id fun _ ↦ (1 : ℝ)) +
          ((Q : Measure ℝ).restrict Aᶜ).map (A.piecewise id fun _ ↦ (1 : ℝ)) := by
          rw [← Measure.map_add _ _ hφm, Measure.restrict_add_restrict_compl hA]
      _ = _ := by
          rw [Measure.map_congr (piecewise_ae_eq_restrict hA.nullMeasurableSet),
            Measure.map_congr (piecewise_ae_eq_restrict_compl hA.nullMeasurableSet), Measure.map_id,
            Measure.map_const, Measure.restrict_apply_univ, prob_compl_eq_one_sub hA]
  refine ProbabilityMeasure.toMeasure_injective ?_
  have hmass : (Q₁ : Measure ℝ) A = (Q₂ : Measure ℝ) A := by
    simpa only [Measure.restrict_apply_univ] using congrArg (fun ν : Measure ℝ ↦ ν Set.univ) hres
  rw [key hQ₁ hQμ₁ hQK₁, key hQ₂ hQμ₂ hQK₂, hres, hmass]

end Minimiser

/-- [INC-P013, Lemma `lem:projection`] For `m(P) < μ < 1`, `𝒦_inf(P, μ)` is positive and finite and
is attained by exactly one law of mean at least `μ`, whose mean is `μ`. -/
theorem projection {P : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) {μ : ℝ}
    (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ < 1) {K : ℝ≥0∞}
    (hK : K =
      kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ) :
    0 < K ∧ K < ∞ ∧ ∃ Q ∈ unitIntervalLaws, (Q : Measure ℝ)[id] = μ ∧ klDiv (P : Measure ℝ) Q = K ∧
      ∀ Q' ∈ unitIntervalLaws, μ ≤ (Q' : Measure ℝ)[id] → klDiv (P : Measure ℝ) Q' = K →
        Q' = Q := by
  subst hK
  obtain ⟨Q, hQ, hQμ, hQK⟩ := exists_klDiv_eq_kInfUpper P hμ1.le
  exact ⟨kInfUpper_unitIntervalLaws_pos hP hμ hμ1.le, kInfUpper_unitIntervalLaws_lt_top hP hμ1,
    Q, hQ, integral_id_eq_of_klDiv_eq_kInfUpper hP hμ hμ1 hQ hQμ hQK, hQK, fun Q' hQ' hμ' hK' ↦
      eq_of_klDiv_eq_kInfUpper hP hμ hμ1 hQ' hμ' hK' hQ hQμ hQK⟩

end Incognita.P013
