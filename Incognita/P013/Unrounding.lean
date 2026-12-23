/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P013.Rounding
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # P013: un-rounding a law on the grid

[INC-P013, Lemma `lem:unround`]. A law `q` on the grid `S_M` is within `1/M` in `W₁` of a law `Q` on
`[0, 1]` with `KL(P, Q) ≤ KL(P ρ_M, q)`.

As in the paper, `Q` is obtained by drawing the rounded value from `q`, then the original value from
its conditional law given the rounded value. The conditional laws are Mathlib's `condKernel` of the
law of `(r_M(X, W), X)`, replaced by Dirac masses at the rounded values for which they are not
carried by the points of `[0, 1]` within `1/M` (`exists_unrounding_kernel`). The bound on the
divergence is then data processing, and does not need `KL(P ρ_M, q) < ∞` (`exists_unround`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

variable {M : ℕ} {P q : ProbabilityMeasure ℝ}

/-- [INC-P013, proof of Lemma `lem:unround`] A Markov kernel that brings `P ρ_M` back to `P` and
moves every point of `[0, 1]` by at most `1/M`, inside `[0, 1]`. -/
lemma exists_unrounding_kernel (hM : 1 ≤ M) (hP : P ∈ unitIntervalLaws) :
    ∃ κ : Kernel ℝ ℝ, IsMarkovKernel κ ∧ κ ∘ₘ roundLaw M (P : Measure ℝ) = P ∧
      ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ x ∂κ r, x ∈ Set.Icc (0 : ℝ) 1 ∧ |x - r| ≤ 1 / (M : ℝ) := by
  classical
  have hU : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hround := isProbabilityMeasure_roundLaw M (P : Measure ℝ)
  -- the law `ρ` of the pair (rounded value, value)
  have hm : Measurable fun p : ℝ × ℝ ↦ (roundPoint M p.1 p.2, p.1) :=
    (measurable_roundPoint M).prodMk measurable_fst
  set ρ : Measure (ℝ × ℝ) := ((P : Measure ℝ).prod (volume.restrict (Set.Icc (0 : ℝ) 1))).map
    fun p ↦ (roundPoint M p.1 p.2, p.1) with hρ
  have hρprob : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hfst : ρ.fst = roundLaw M (P : Measure ℝ) :=
    Measure.fst_map_prodMk (measurable_roundPoint M) measurable_fst
  have hsnd : ρ.snd = P := by
    rw [hρ, Measure.snd_map_prodMk (measurable_roundPoint M) measurable_fst]
    exact Measure.fst_prod
  have hdis : roundLaw M (P : Measure ℝ) ⊗ₘ ρ.condKernel = ρ := hfst ▸ ρ.disintegrate ρ.condKernel
  set B : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ |p.2 - p.1| ≤ 1 / (M : ℝ)} with hBdef
  have hB : MeasurableSet B := (measurable_snd measurableSet_Icc).inter
    (measurableSet_le (f := fun p : ℝ × ℝ ↦ |p.2 - p.1|) (by fun_prop) measurable_const)
  have hρB : ∀ᵐ p ∂ρ, p ∈ B := by
    refine (ae_map_iff (p := (· ∈ B)) hm.aemeasurable hB).2 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (mem_unitIntervalLaws_iff.1 hP),
      Measure.quasiMeasurePreserving_snd.ae ae_mem_Ico_uniform] with p h1 h2
    exact ⟨h1, abs_sub_comm (roundPoint M p.1 p.2) p.1 ▸ abs_roundPoint_sub_le hM h1 h2⟩
  -- the rounded values whose conditional law is carried by the section of `B`
  set S : Set ℝ := {r | ρ.condKernel r (Prod.mk r ⁻¹' Bᶜ) = 0} with hSdef
  have hS : MeasurableSet S :=
    Kernel.measurable_kernel_prodMk_left hB.compl (measurableSet_singleton 0)
  have hSae : ∀ᵐ r ∂(roundLaw M (P : Measure ℝ)), r ∈ S :=
    Measure.ae_ae_of_ae_compProd (hdis.symm ▸ hρB)
  refine ⟨Kernel.piecewise hS ρ.condKernel Kernel.id, inferInstance, ?_, fun r hr ↦ ?_⟩
  · refine (Measure.comp_congr (η := ρ.condKernel)
      (hSae.mono fun r hr ↦ by rw [Kernel.piecewise_apply, ite_eq_left hr])).trans ?_
    rw [← Measure.snd_compProd, hdis, hsnd]
  · rw [Kernel.piecewise_apply]
    split_ifs with h
    · exact h
    · rw [Kernel.id_apply]
      exact (ae_dirac_iff (p := fun x ↦ (r, x) ∈ B) (hB.preimage measurable_prodMk_left)).2
        ⟨hr, by simp⟩

/-- [INC-P013, Lemma `lem:unround`], without the hypothesis `KL(P ρ_M, q) < ∞`. -/
lemma exists_unround (hM : 1 ≤ M) (hP : P ∈ unitIntervalLaws)
    (hq : (q : Measure ℝ) (↑(unitGrid M) : Set ℝ)ᶜ = 0) :
    ∃ Q ∈ unitIntervalLaws, klDiv (P : Measure ℝ) Q ≤ klDiv (roundLaw M (P : Measure ℝ)) q ∧
      unitIpm unitW1Class Q q ≤ 1 / (M : ℝ) := by
  obtain ⟨κ, hκ, hκP, hκB⟩ := exists_unrounding_kernel hM hP
  have hround := isProbabilityMeasure_roundLaw M (P : Measure ℝ)
  have hq' := mem_unitIntervalLaws_iff.1
    (mem_unitIntervalLaws_of_compl_eq_zero (fun _ ↦ mem_Icc_of_mem_unitGrid M) hq)
  -- the coupling of `q` and `Q`
  have hγ : ∀ᵐ p ∂((q : Measure ℝ) ⊗ₘ κ), p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      |p.2 - p.1| ≤ 1 / (M : ℝ) :=
    Measure.ae_compProd_of_ae_ae ((measurable_fst measurableSet_Icc).inter
      ((measurable_snd measurableSet_Icc).inter (measurableSet_le
        (f := fun p : ℝ × ℝ ↦ |p.2 - p.1|) (by fun_prop) measurable_const)))
      (hq'.mono fun r hr ↦ (hκB r hr).mono fun x hx ↦ ⟨hr, hx⟩)
  have hQ : ∀ᵐ x ∂(κ ∘ₘ (q : Measure ℝ)), x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← Measure.snd_compProd, Measure.snd]
    exact (ae_map_iff (p := (· ∈ Set.Icc (0 : ℝ) 1)) measurable_snd.aemeasurable
      measurableSet_Icc).2 (hγ.mono fun p hp ↦ hp.2.1)
  refine ⟨⟨κ ∘ₘ (q : Measure ℝ), inferInstance⟩, mem_unitIntervalLaws_iff.2 hQ, ?_,
    Real.iSup_le (fun ⟨f, hf⟩ ↦ ?_) (by positivity)⟩
  · conv_lhs => rw [← hκP]
    exact klDiv_comp_right_le _ _ κ
  · have h1 : ∫ x, f x ∂(κ ∘ₘ (q : Measure ℝ)) = ∫ p, f p.2 ∂((q : Measure ℝ) ⊗ₘ κ) := by
      rw [← Measure.snd_compProd, Measure.snd,
        integral_map measurable_snd.aemeasurable hf.1.aestronglyMeasurable]
    have h2 : ∫ x, f x ∂(q : Measure ℝ) = ∫ p, f p.1 ∂((q : Measure ℝ) ⊗ₘ κ) := by
      conv_lhs => rw [← Measure.fst_compProd (q : Measure ℝ) κ, Measure.fst,
        integral_map measurable_fst.aemeasurable hf.1.aestronglyMeasurable]
    have i1 : Integrable (fun p : ℝ × ℝ ↦ f p.2) ((q : Measure ℝ) ⊗ₘ κ) :=
      .of_mem_Icc 0 1 (hf.1.comp measurable_snd).aemeasurable (hγ.mono fun p hp ↦ hf.2.1 _ hp.2.1)
    have i2 : Integrable (fun p : ℝ × ℝ ↦ f p.1) ((q : Measure ℝ) ⊗ₘ κ) :=
      .of_mem_Icc 0 1 (hf.1.comp measurable_fst).aemeasurable (hγ.mono fun p hp ↦ hf.2.1 _ hp.1)
    dsimp only [ProbabilityMeasure.coe_mk]
    rw [h1, h2, ← integral_sub i1 i2, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1 / (M : ℝ)) (hγ.mono fun p hp ↦ ?_)).trans_eq
      (by rw [probReal_univ, mul_one])
    have h := hf.2.2.dist_le_mul _ hp.2.1 _ hp.1
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
    exact h.trans hp.2.2

/-- [INC-P013, Lemma `lem:unround`] A law `q` on the grid is within `1/M` in `W₁` of a law `Q` on
`[0, 1]` that is no further from `P` in divergence than `q` is from `P ρ_M`. -/
theorem unrounding {M : ℕ} (hM : 1 ≤ M) {P q : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws)
    (hq : (q : Measure ℝ) (↑(unitGrid M) : Set ℝ)ᶜ = 0)
    (_hfin : klDiv (roundLaw M (P : Measure ℝ)) q < ∞) :
    ∃ Q ∈ unitIntervalLaws, klDiv (P : Measure ℝ) Q ≤ klDiv (roundLaw M (P : Measure ℝ)) q ∧
      unitIpm unitW1Class Q q ≤ 1 / (M : ℝ) ∧
      |(Q : Measure ℝ)[id] - (q : Measure ℝ)[id]| ≤ 1 / (M : ℝ) := by
  obtain ⟨Q, hQ, hK, hW⟩ := exists_unround hM hP hq
  have hsub : unitW1Class ⊆ unitTvClass := fun f hf ↦ ⟨hf.1, hf.2.1⟩
  exact ⟨Q, hQ, hK, hW, (abs_integral_sub_le_unitIpm hsub hQ
    (mem_unitIntervalLaws_of_compl_eq_zero (fun _ ↦ mem_Icc_of_mem_unitGrid M) hq)
    id_mem_unitW1Class).trans hW⟩

end Incognita.P013
