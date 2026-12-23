/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P012.FEML.Upper
public import Incognita.P012.Midpoint
public import Incognita.P012.WitnessesTilt
public import Statlib.Divergence.Renyi.Order.Limits

/-! # P012, Corollary `cor:twofull`: two Bernoulli instances with full support

The class is `Θ_{q,r} = {θ^q, θ^r}`, `0 < q < 1/2 < r < 1`, with `θ^q = (Ber(1/2), Ber(q))`,
`Bh_{q,r} = Ch_{1/2}(Ber(q), Ber(r))` and `Ch⋆_{q,r} = max_s Ch_s(Ber(q), Ber(r))`.

* `continuousOn_chernoffCoeff`, `chernoffCoeff_le_two_mul_half`: for all probability measures,
  `s ↦ Ch_s(P, Q)` is continuous on `[0, 1]`, and `Ch_s(P, Q) ≤ 2 Ch_{1/2}(P, Q)`. Both come from
  Statlib's Rényi divergence (continuity and monotonicity in the order), in place of the paper's
  explicit formula and of the concavity of `s ↦ Ch_s`;
* `twoFull_constants`: the class, the constants and item (iii);
* `twoFull_feml`: item (ii), from the upper bounds of `FEML`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits
open Incognita.BatchedBandits

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P012

section Order

variable {𝓧 : Type*} [MeasurableSpace 𝓧] (P Q : Measure 𝓧) [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q]

/-- `s ↦ Ch_s(P, Q)` is continuous on `[0, 1)`, as `(1 - s) R_s(Q, P)`. -/
private lemma continuousWithinAt_chernoffCoeff {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    ContinuousWithinAt (fun s ↦ chernoffCoeff s P Q) (Set.Icc 0 1) s := by
  have h0 : Continuous fun s : ℝ ↦ ENNReal.ofReal (1 - s) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have h : ContinuousWithinAt (fun s ↦ ENNReal.ofReal (1 - s) * renyiDiv s Q P) (Set.Icc 0 1) s :=
    ENNReal.Tendsto.mul h0.continuousWithinAt (Or.inl (by simpa using hs.2))
      (continuousOn_renyiDiv_Icc s (Set.Ico_subset_Icc_self hs)) (Or.inr ENNReal.ofReal_ne_top)
  refine h.congr_of_eventuallyEq ?_ (chernoffCoeff_eq_mul_renyiDiv P Q hs.1 hs.2)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)] with u hu hu1
  exact chernoffCoeff_eq_mul_renyiDiv P Q hu.1 hu1

/-- The Chernoff coefficient `s ↦ Ch_s(P, Q)` of two probability measures is continuous on
`[0, 1]` [INC-P012, proof of Corollary `cor:twofull`, Step 3]. -/
lemma continuousOn_chernoffCoeff : ContinuousOn (fun s ↦ chernoffCoeff s P Q) (Set.Icc 0 1) := by
  intro s hs
  rcases hs.2.lt_or_eq with h | rfl
  · exact continuousWithinAt_chernoffCoeff P Q ⟨hs.1, h⟩
  · have h := (continuousWithinAt_chernoffCoeff Q P (s := 1 - 1) (by norm_num)).comp
      (f := fun s : ℝ ↦ 1 - s) (s := Set.Icc 0 1) (x := 1) (by fun_prop)
      fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine h.congr (fun u _ ↦ chernoffCoeff_comm u P Q) (chernoffCoeff_comm 1 P Q)

/-- `Ch_s(P, Q) ≤ 2 Ch_{1/2}(P, Q)` for `s ∈ [0, 1]` [INC-P012, Corollary `cor:twofull`(iii)]: for
`s ≥ 1/2`, `Ch_s(P, Q) = s R_{1-s}(P, Q) ≤ s R_{1/2}(P, Q) = 2 s Ch_{1/2}(P, Q)`. -/
lemma chernoffCoeff_le_two_mul_half {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    chernoffCoeff s P Q ≤ 2 * chernoffCoeff (1 / 2) P Q := by
  have key (P Q : Measure 𝓧) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {s : ℝ}
      (h : 1 / 2 ≤ s) (h1 : s ≤ 1) : chernoffCoeff s P Q ≤ 2 * chernoffCoeff (1 / 2) P Q := by
    rw [chernoffCoeff_eq_mul_renyiDiv_one_sub P Q (by linarith) h1,
      chernoffCoeff_eq_mul_renyiDiv_one_sub P Q (by norm_num) (by norm_num), ← mul_assoc]
    refine mul_le_mul' ?_ (renyiDiv_le_renyiDiv_of_le (by linarith) (by linarith))
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rcases le_total (1 / 2) s with h | h
  · exact key P Q h hs.2
  · rw [chernoffCoeff_comm s, chernoffCoeff_comm (1 / 2)]
    have := key Q P (s := 1 - s) (by linarith) (by linarith [hs.1])
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

end Order

/-- The hypotheses of [INC-P012, Corollary `cor:twofull`]: `Θ_{q,r}` satisfies Assumption
`ass:class`, `θ^r` is confusing for `θ^q`, and the laws `Ber(q)`, `Ber(r)` of the arm `false` are
distinct and mutually absolutely continuous. -/
lemma twoFull_setting {q r : I} (hq : 0 < (q : ℝ)) (hq2 : (q : ℝ) < 1 / 2) (hr2 : 1 / 2 < (r : ℝ))
    (hr : (r : ℝ) < 1) :
    IsStructuredClass {twoArmInstance q, twoArmInstance r} ∧
      twoArmInstance r ∈ confusing {twoArmInstance q, twoArmInstance r} (twoArmInstance q) ∧
      twoArmInstance r false ≠ twoArmInstance q false ∧
      twoArmInstance q false ≪ twoArmInstance r false ∧
      twoArmInstance r false ≪ twoArmInstance q false := by
  refine ⟨⟨?_, ?_⟩, twoArmInstance_mem_confusing_of_mem hq2 hr2 (Or.inr rfl), fun h ↦ ?_,
    (klDiv_ne_top_iff.1 (klDiv_twoArmInstance_ne_top q (by linarith) hr false)).1,
    (klDiv_ne_top_iff.1 (klDiv_twoArmInstance_ne_top r hq (by linarith) false)).1⟩
  · rintro θ (rfl | rfl)
    · exact twoArmInstance_mem_unitBandits (by linarith)
    · exact twoArmInstance_mem_unitBandits hr
  · rintro θ (rfl | rfl)
    · exact ⟨true, gap_pos_of_lt_half hq2⟩
    · exact ⟨false, gap_pos_of_half_lt hr2⟩
  · have h1 := meanVec_twoArmInstance q false
    have h2 := meanVec_twoArmInstance r false
    simp only [meanVec, Bool.false_eq_true, ite_false] at h1 h2
    rw [h, h1] at h2
    linarith

/-- [INC-P012, Corollary `cor:twofull`, the class and the constants, and (iii)] For
`0 < q < 1/2 < r < 1`, the class `Θ_{q,r}` satisfies Assumption `ass:class`,
`C(θ^q) = (1/2 - q) / kl(q, r)`, `0 < 2 Bh_{q,r} < kl(q, r)`, the maximum `Ch⋆_{q,r}` is attained
and `Bh_{q,r} ≤ Ch⋆_{q,r} ≤ 2 Bh_{q,r}`. -/
theorem twoFull_constants {q r : unitInterval}
    (hq : 0 < (q : ℝ)) (hq2 : (q : ℝ) < 1 / 2)
    (hr2 : 1 / 2 < (r : ℝ)) (hr : (r : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)}
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance q,
      Incognita.BatchedBandits.twoArmInstance r})
    {Bh : ENNReal} (hBh : Bh = Incognita.BatchedBandits.chernoffCoeff (1 / 2)
      (Incognita.BatchedBandits.twoArmInstance q false)
      (Incognita.BatchedBandits.twoArmInstance r false))
    {Chs : ENNReal} (hChs : Chs = ⨆ s ∈ Set.Icc (0 : ℝ) 1,
      Incognita.BatchedBandits.chernoffCoeff s
        (Incognita.BatchedBandits.twoArmInstance q false)
        (Incognita.BatchedBandits.twoArmInstance r false)) :
    Incognita.BatchedBandits.IsStructuredClass Θ ∧
    Incognita.BatchedBandits.structuredConstant Θ (Incognita.BatchedBandits.twoArmInstance q) =
      ENNReal.ofReal (1 / 2 - q) / LMLExplore.klBer q r ∧
    0 < 2 * Bh ∧ 2 * Bh < LMLExplore.klBer q r ∧
    -- the maximum of `def:qr` is attained
    (∃ s ∈ Set.Icc (0 : ℝ) 1, Incognita.BatchedBandits.chernoffCoeff s
      (Incognita.BatchedBandits.twoArmInstance q false)
      (Incognita.BatchedBandits.twoArmInstance r false) = Chs) ∧
    -- (iii)
    Bh ≤ Chs ∧ Chs ≤ 2 * Bh := by
  obtain ⟨hS, hconf, hne, hqr, hrq⟩ := twoFull_setting hq hq2 hr2 hr
  have hkl : klDiv (twoArmInstance q false) (twoArmInstance r false) = LMLExplore.klBer q r := by
    simp [klDiv_twoArmInstance]
  have hklt : klDiv (twoArmInstance q false) (twoArmInstance r false) ≠ ∞ :=
    klDiv_twoArmInstance_ne_top q (by linarith) hr false
  have hoth (a : Bool) (ha : a ≠ false) : twoArmInstance r a = twoArmInstance q a := by
    obtain rfl : a = true := by simpa using ha
    exact twoArmInstance_true _ _
  have hgap : gap (twoArmInstance q) false = 1 / 2 - q := by
    rw [gap_twoArmInstance, max_eq_left hq2.le]
    simp
  have hmem := (twoArmInstance_mem_unitBandits (q := q) (by linarith)).1 false
  have hmem' := (twoArmInstance_mem_unitBandits hr).1 false
  have hstrict := ((two_mul_chernoffCoeff_half_le_klDiv hS one_lt_two (Or.inl rfl) hconf hne hoth
    hklt).2.2.2 hqr hrq).1
  have hpos := chernoffCoeff_half_pos hmem hmem' hne.symm
  rw [← hBh] at hpos hstrict
  rw [hkl] at hstrict
  refine ⟨hΘ ▸ hS, ?_, ENNReal.mul_pos two_ne_zero hpos.ne', hstrict, ?_, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · -- the weight `1 / kl(q, r)` on the arm `false`
      rw [hkl] at hklt
      have hkl0 : LMLExplore.klBer q r ≠ 0 := (zero_le.trans_lt hstrict).ne'
      refine (iInf₂_le (fun b : Bool ↦ if b then 0 else (LMLExplore.klBer q r)⁻¹)
        fun l hl ↦ ?_).trans_eq ?_
      · have hl' : l = twoArmInstance r := by
          have h := hl.1.1
          rw [hΘ] at h
          rcases h with rfl | h
          · exact absurd hl (not_mem_confusing_self _ _)
          · exact h
        rw [hl', Fintype.sum_bool, hkl]
        simp [ENNReal.inv_mul_cancel hkl0 hklt]
      · rw [Fintype.sum_bool, hgap]
        simp [div_eq_mul_inv, mul_comm]
    · have h := div_klDiv_le_structuredConstant hconf hoth
      rwa [hkl, hgap, ← hΘ] at h
  · obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 zero_le_one)
      (continuousOn_chernoffCoeff (twoArmInstance q false) (twoArmInstance r false))
    exact ⟨s, hs, hChs ▸ le_antisymm (le_iSup₂ (f := fun s _ ↦ chernoffCoeff s
      (twoArmInstance q false) (twoArmInstance r false)) s hs) (iSup₂_le fun u hu ↦ hmax hu)⟩
  · rw [hBh, hChs]
    exact le_iSup₂ (f := fun s _ ↦ chernoffCoeff s
      (twoArmInstance q false) (twoArmInstance r false)) (1 / 2) (by norm_num)
  · rw [hBh, hChs]
    exact iSup₂_le fun u hu ↦ chernoffCoeff_le_two_mul_half _ _ hu

/-- [INC-P012, Corollary `cor:twofull`(ii)] For `0 < q < 1/2 < r < 1`, the allocation
`w = (0, 1 / Ch⋆_{q,r})` is covering for `Θ_{q,r}`, and `FEML(w, ε)`, which belongs to `𝓜_0`, is on
every grid with ratio limit `x > 1` consistent at the batch ends on `Θ_{q,r}`, with
`limsup_ℓ R_{θ^q}(t_ℓ) / log t_ℓ ≤ (1 + ε) x (1/2 - q) / Ch⋆_{q,r}`. -/
theorem twoFull_feml {q r : unitInterval}
    (hq : 0 < (q : ℝ)) (hq2 : (q : ℝ) < 1 / 2)
    (hr2 : 1 / 2 < (r : ℝ)) (hr : (r : ℝ) < 1)
    {Θ : Set (ProbabilityTheory.Kernel Bool ℝ)} [Nonempty Θ]
    (hΘ : Θ = {Incognita.BatchedBandits.twoArmInstance q,
      Incognita.BatchedBandits.twoArmInstance r})
    {Chs : ENNReal} (hChs : Chs = ⨆ s ∈ Set.Icc (0 : ℝ) 1,
      Incognita.BatchedBandits.chernoffCoeff s
        (Incognita.BatchedBandits.twoArmInstance q false)
        (Incognita.BatchedBandits.twoArmInstance r false))
    {w : Bool → NNReal} (hw : w = fun b ↦ if b then 0 else Chs.toNNReal⁻¹)
    {M : ℕ} (eΘ : Fin M ≃ Θ)
    (e : Fin (Fintype.card Bool) ≃ Bool) {ε : ℝ} (hε : 0 < ε) :
    Incognita.BatchedBandits.IsCovering Θ w ∧
    Incognita.BatchedBandits.InfoModel (0 : ℕ∞)
        (fun g : Incognita.BatchedBandits.Grid (Fintype.card Bool) ↦
          Incognita.BatchedBandits.feml eΘ e w ε g) ∧
    ∀ (g : Incognita.BatchedBandits.Grid (Fintype.card Bool)) (x : ℝ), 1 < x →
      Filter.Tendsto g.ratio Filter.atTop (nhds x) →
      Incognita.BatchedBandits.IsConsistentAtBatchEnds (Incognita.BatchedBandits.feml eΘ e w ε g) g
        Θ ∧
      Filter.limsup (fun ℓ : ℕ ↦
          ENNReal.ofReal ((∑ b, Bandits.gap (Incognita.BatchedBandits.twoArmInstance q) b *
              ∫ ω, (Learning.pullCount Learning.IT.action b (g.t ℓ) ω : ℝ)
                ∂(Learning.trajMeasure (Incognita.BatchedBandits.feml eΘ e w ε g)
                  (Learning.Environment.bandit (Incognita.BatchedBandits.twoArmInstance q)))) /
              Real.log (g.t ℓ))) Filter.atTop ≤
        ENNReal.ofReal ((1 + ε) * (x * (1 / 2 - q))) / Chs := by
  obtain ⟨hS, -, hBpos, hBlt, ⟨s, hs, hsmax⟩, hBC, hle⟩ :=
    twoFull_constants hq hq2 hr2 hr hΘ rfl hChs
  have hCt : Chs ≠ ∞ := ne_top_of_le_ne_top hBlt.ne_top hle
  have hC0 : Chs ≠ 0 := fun h ↦ hBpos.ne' (by simpa [h] using hBC)
  have hwC : ((Chs.toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) = Chs⁻¹ := by
    rw [ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.2 ⟨hC0, hCt⟩), ENNReal.coe_toNNReal hCt]
  have hcov : IsCovering Θ w := by
    have hsum (θ l : Kernel Bool ℝ) (s : ℝ) (h : chernoffCoeff s (θ false) (l false) = Chs) :
        1 ≤ ∑ b, (w b : ℝ≥0∞) * chernoffCoeff s (θ b) (l b) := by
      rw [Fintype.sum_bool, h, hw]
      simp only [Bool.false_eq_true, ite_false, hwC, ENNReal.inv_mul_cancel hC0 hCt]
      exact le_add_self
    rw [hΘ]
    rintro θ (rfl | rfl) l (rfl | rfl) hne
    · exact absurd rfl hne
    · exact ⟨s, hs, hsum _ _ s hsmax⟩
    · exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, hsum _ _ _
        (by rw [chernoffCoeff_comm, sub_sub_cancel, hsmax])⟩
    · exact absurd rfl hne
  refine ⟨hcov, (feml_infoModel_zero hS eΘ e hcov hε).2, fun g x hx hg ↦
    ⟨feml_isConsistent hS eΘ e hcov hε g hx.le hg, ?_⟩⟩
  refine (feml_limsup_regret hS eΘ e hcov hε g hx.le hg _ (hΘ ▸ Or.inl rfl)).trans_eq ?_
  have hcost : allocationCost w (twoArmInstance q) = Chs.toReal⁻¹ * (1 / 2 - q) := by
    rw [allocationCost, Fintype.sum_bool, gap_twoArmInstance q false, max_eq_left hq2.le, hw]
    simp [ENNReal.toReal]
  have hCr : 0 < Chs.toReal := ENNReal.toReal_pos hC0 hCt
  rw [hcost]
  nth_rw 2 [← ENNReal.ofReal_toReal hCt]
  rw [← ENNReal.ofReal_div_of_pos hCr]
  congr 1
  field_simp

end Incognita.P012
