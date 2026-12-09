/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawDriftChecks
public import TauCeti.InformationTheory.KullbackLeibler.Basic

/-! # Laws carried by a finite support and their vectors

[INC-P002, def:laws] identifies a law carried by a finite set `S ⊂ ℝ` with its probability vector.
This file proves the two directions of the identification that the lower bound
[INC-P002, prop:lower] needs: a probability vector `q ∈ 𝒫_S` is the vector of the law
`∑_y q(y) δ_y` on `ℝ`, and the divergence `klDiv` of two laws carried by `S` is the divergence
`vecKL` of their vectors.

## Main statements

* `isProbabilityMeasure_sum_smul_dirac`, `sum_smul_dirac_compl`, `lawVec_sum_smul_dirac`: the law
  `∑_y q(y) δ_y` of a probability vector `q` is a probability measure carried by `S`, with
  vector `q`.
* `klDiv_eq_vecKL`: `klDiv P Q = KL(lawVec S P, lawVec S Q)` for probability measures `P`, `Q`,
  `P` carried by `S`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory

open scoped ENNReal

namespace Incognita.TransferBandits

variable {S : Finset ℝ}

/-- The law `∑_y q(y) δ_y` of a vector `q` on `S` charges the point `y` with `q(y)⁺`. -/
lemma sum_smul_dirac_singleton (q : S → ℝ) (y : S) :
    (∑ z : S, ENNReal.ofReal (q z) • Measure.dirac (z : ℝ)) {(y : ℝ)} = ENNReal.ofReal (q y) := by
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    have : (z : ℝ) ∉ ({(y : ℝ)} : Set ℝ) := fun h ↦ hz (Subtype.ext h)
    simp [this]
  · simp

/-- The law `∑_y q(y) δ_y` of a vector `q` on `S` is carried by `S`. -/
lemma sum_smul_dirac_compl (q : S → ℝ) :
    (∑ z : S, ENNReal.ofReal (q z) • Measure.dirac (z : ℝ)) (↑S : Set ℝ)ᶜ = 0 := by
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  have : (z : ℝ) ∉ (↑S : Set ℝ)ᶜ := fun h ↦ h (Finset.mem_coe.2 z.property)
  simp [Measure.dirac_apply, this]

/-- The law `∑_y q(y) δ_y` of a probability vector `q ∈ 𝒫_S` is a probability measure. -/
lemma isProbabilityMeasure_sum_smul_dirac {q : S → ℝ} (hq : q ∈ probVecs S) :
    IsProbabilityMeasure (∑ z : S, ENNReal.ofReal (q z) • Measure.dirac (z : ℝ)) := by
  constructor
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hq.1 z, hq.2, ENNReal.ofReal_one]

/-- The vector of the law `∑_y q(y) δ_y` of a nonnegative vector `q` is `q`. -/
lemma lawVec_sum_smul_dirac {q : S → ℝ} (hq : ∀ y, 0 ≤ q y) :
    lawVec S (∑ z : S, ENNReal.ofReal (q z) • Measure.dirac (z : ℝ)) = q := by
  funext y
  rw [lawVec, sum_smul_dirac_singleton, ENNReal.toReal_ofReal (hq y)]

/-- **Divergence of laws carried by `S`**: for probability measures `P`, `Q` on `ℝ` with `P`
carried by the finite set `S`, `klDiv P Q` is the divergence `KL(p, q)` of [INC-P002, def:laws]
between their vectors `p = lawVec S P` and `q = lawVec S Q`. (`Q` need not be carried by `S`.) -/
lemma klDiv_eq_vecKL {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P (↑S : Set ℝ)ᶜ = 0) :
    klDiv P Q = vecKL (lawVec S P) (lawVec S Q) := by
  classical
  have hpos : ∀ (R : Measure ℝ) [IsFiniteMeasure R] (y : S), 0 < lawVec S R y ↔ R {(y : ℝ)} ≠ 0 :=
    fun R _ y ↦ by
      rw [lawVec, ENNReal.toReal_pos_iff, pos_iff_ne_zero]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, measure_lt_top R _⟩⟩
  by_cases hc : ∀ y, 0 < lawVec S P y → 0 < lawVec S Q y
  · -- `P ≪ Q`: a set of `Q`-measure zero meets `S` only at points of `P`-measure zero.
    have hac : P ≪ Q := by
      refine Measure.AbsolutelyContinuous.mk fun s _ hQs ↦ ?_
      have hfin : (s ∩ ↑S).Countable := (S.finite_toSet.subset Set.inter_subset_right).countable
      have hsS : P (s ∩ ↑S) = 0 := by
        rw [← Set.biUnion_of_singleton (s ∩ ↑S), measure_biUnion_null_iff hfin]
        intro y hy
        by_contra hPy
        have hQy : Q {y} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hy.1) hQs
        exact (hpos Q ⟨y, hy.2⟩).1 (hc ⟨y, hy.2⟩ ((hpos P ⟨y, hy.2⟩).2 hPy)) hQy
      refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hsS hP)
      by_cases hxS : x ∈ (↑S : Set ℝ)
      · exact Or.inl ⟨hx, hxS⟩
      · exact Or.inr hxS
    -- Integrals against `P` are sums over `S`.
    have hae : ∀ᵐ x ∂P, x ∈ (↑S : Set ℝ) := by rw [ae_iff]; exact hP
    have hrestr : P.restrict (↑S : Set ℝ) = P := Measure.restrict_eq_self_of_ae_mem hae
    have hint : IntegrableOn (llr P Q) (↑S : Set ℝ) P := by
      rw [← Set.biUnion_of_singleton (↑S : Set ℝ)]
      exact (integrableOn_finset_iUnion (s := S)).mpr fun y _ ↦ integrableOn_singleton
    have hint' : Integrable (llr P Q) P := by have h := hint; rwa [IntegrableOn, hrestr] at h
    have hset : ∫ x, llr P Q x ∂P = ∫ x in (↑S : Set ℝ), llr P Q x ∂P := by rw [hrestr]
    unfold vecKL
    split_ifs
    rw [klDiv_of_ac_of_integrable hac hint', hset, setIntegral_finset S hint,
      probReal_univ, probReal_univ, add_sub_cancel_right, ← Finset.sum_coe_sort S]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hPy : P.real {(y : ℝ)} = lawVec S P y := rfl
    have hQy : Q.real {(y : ℝ)} = lawVec S Q y := rfl
    split_ifs with hy
    · rw [smul_eq_mul, Measure.llr_eq_log_real_div_real_singleton P Q _
        ((hpos Q y).1 (hc y hy)) (measure_ne_top Q _), hPy, hQy]
    · have h0 : lawVec S P y = 0 := le_antisymm (not_lt.1 hy) ENNReal.toReal_nonneg
      rw [smul_eq_mul, hPy, h0, zero_mul]
  · -- Some point charged by `P` is not charged by `Q`: both divergences are `∞`.
    push Not at hc
    obtain ⟨y, hPy, hQy⟩ := hc
    have hQ0 : Q {(y : ℝ)} = 0 := by
      by_contra h
      exact hQy.not_gt ((hpos Q y).2 h)
    have hnac : ¬ P ≪ Q := fun h ↦ (hpos P y).1 hPy (h hQ0)
    have hn : ¬ ∀ z, 0 < lawVec S P z → 0 < lawVec S Q z := fun h ↦ hQy.not_gt (h y hPy)
    rw [klDiv_of_not_ac hnac]
    unfold vecKL
    split_ifs
    rfl

end Incognita.TransferBandits
