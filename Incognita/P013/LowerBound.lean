/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Lower
public import Incognita.P008.Alternative
public import Incognita.P013.StrictAlternatives

/-! # P013, prop:lower: the lower bound `D_a(c̄_a)` on `Cons(N')`

Proof of [INC-P013, Proposition `prop:lower`], as in the paper. For `0 < x < D_a(c̄_a)`, the
programme satisfies `J_a(x, c̄_a) < 1`, so some alternative pair `(Q, Q')` has
`x KL(ν_a, Q) + c̄_a KL(ν'_a, Q') < 1` (Step 2). This forces `μ⋆ < 1` (Step 1,
`Incognita.BatchedBandits.integral_id_lt_one_of_klDiv_ne_top`). The mixtures of Lemma `lem:perturb`
(`strict_alternatives`) make the pair strict, at a cost that vanishes with `s`
(`exists_strict_pair`). Changing the arm `a` into this pair gives an instance of `Θ` in which `a` is
the only optimal arm; the change of measure and the consistency (Steps 3 to 5) are those of
[INC-P002, prop:lower], in the form `Incognita.P002.ofReal_le_liminf_of_exists_alternative`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

/-- [INC-P013, proof of Proposition `prop:lower`, Step 2] **Strict pairs.** If `J_a(x, c) < 1`,
`x > 0`, some pair of laws `(Q_s, Q'_s)` on `[0, 1]` has `m(Q_s) > μ⋆`, `d(Q_s, Q'_s) < L_a`,
`KL(ν'_a, Q'_s) < ∞` and `x KL(ν_a, Q_s) + c KL(ν'_a, Q'_s) < 1`. -/
lemma exists_strict_pair {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ}
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (hP' : P' ∈ unitIntervalLaws)
    (hPP' : unitIpm 𝓕 P P' < l) {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) {x c : ℝ} (hx : 0 < x)
    (hJ : unitProgramme 𝓕 l P P' μ x c < 1) :
    ∃ R R' : ProbabilityMeasure ℝ, R ∈ unitIntervalLaws ∧ R' ∈ unitIntervalLaws ∧
      μ < (R : Measure ℝ)[id] ∧ unitIpm 𝓕 R R' < l ∧ klDiv (P' : Measure ℝ) R' ≠ ∞ ∧
      ENNReal.ofReal x * klDiv (P : Measure ℝ) R + ENNReal.ofReal c * klDiv (P' : Measure ℝ) R' <
        1 := by
  obtain ⟨⟨Q, Q'⟩, ⟨hQ, hQ', hQμ, hd⟩, hlt⟩ := by
    simpa only [unitProgramme, iInf_lt_iff, exists_prop] using hJ
  have hfin : klDiv (P : Measure ℝ) Q ≠ ∞ := fun h ↦ by
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hx).ne', top_add] at hlt
    exact absurd hlt not_top_lt
  have hP1 : (P : Measure ℝ)[id] < 1 := (hμ.trans_le hQμ).trans_le
    (integral_mem_Icc_of_mem_unitTvClass (mem_unitIntervalLaws_iff.1 hQ) id_mem_unitTvClass).2
  have hμ1 : μ < 1 := hQμ.trans_lt (BatchedBandits.integral_id_lt_one_of_klDiv_ne_top
    ⟨inferInstance, mem_unitIntervalLaws_iff.1 hQ⟩ hfin hP1)
  -- the cost of the mixtures tends to that of `(Q, Q')`
  set η : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (Real.log (1 / (1 - s * (1 - μ) / 2 - s))) with hη
  have hη0 : Tendsto η (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt η 0 := by
      refine ENNReal.continuous_ofReal.continuousAt.comp (ContinuousAt.log ?_ (by simp))
      exact continuousAt_const.div (by fun_prop) (by simp)
    simpa [ContinuousAt, hη] using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hlim : Tendsto (fun s ↦ ENNReal.ofReal x * klDiv (P : Measure ℝ) Q +
      ENNReal.ofReal c * klDiv (P' : Measure ℝ) Q' + (ENNReal.ofReal x + ENNReal.ofReal c) * η s)
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal x * klDiv (P : Measure ℝ) Q +
        ENNReal.ofReal c * klDiv (P' : Measure ℝ) Q' +
          (ENNReal.ofReal x + ENNReal.ofReal c) * 0)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hη0
      (.inr (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)))
  rw [mul_zero, add_zero] at hlim
  obtain ⟨s, hs1, hs⟩ := ((hlim.eventually_lt_const hlt).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨Qs, hQs⟩ : ∃ S : Measure ℝ, S = ENNReal.ofReal (1 - s * (1 - μ) / 2 - s) •
    (Q : Measure ℝ) + ENNReal.ofReal (s * (1 - μ) / 2) • (P : Measure ℝ) +
      ENNReal.ofReal s • Measure.dirac 1 := ⟨_, rfl⟩
  obtain ⟨Qs', hQs'⟩ : ∃ S : Measure ℝ, S = ENNReal.ofReal (1 - s * (1 - μ) / 2 - s) •
    (Q' : Measure ℝ) + ENNReal.ofReal (s * (1 - μ) / 2) • (P' : Measure ℝ) +
      ENNReal.ofReal s • Measure.dirac 1 := ⟨_, rfl⟩
  have hm0 : 0 ≤ (P : Measure ℝ)[id] :=
    (integral_mem_Icc_of_mem_unitTvClass (mem_unitIntervalLaws_iff.1 hP) id_mem_unitTvClass).1
  have ht0 : 0 ≤ s * (1 - μ) / 2 := by
    have := hs.1
    have := sub_pos.2 hμ1
    positivity
  have ha0 : 0 ≤ 1 - s * (1 - μ) / 2 - s := by nlinarith [hs.1, hs.2]
  obtain ⟨hp, hpI, -⟩ := mix_dirac_one hQ hP ha0 ht0 hs.1.le (by ring) hQs
  obtain ⟨hp', hpI', -⟩ := mix_dirac_one hQ' hP' ha0 ht0 hs.1.le (by ring) hQs'
  obtain ⟨h1, h2, h3, h4⟩ := strict_alternatives h𝓕 hP hP' hPP' hμ hμ1 hQ hQ' hQμ hd hfin.lt_top hs
    rfl hQs hQs'
  refine ⟨⟨Qs, hp⟩, ⟨Qs', hp'⟩, mem_unitIntervalLaws_iff.2 hpI, mem_unitIntervalLaws_iff.2 hpI',
    h1, h2, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h4.trans (min_le_left _ _)),
    lt_of_le_of_lt ?_ hs1⟩
  calc ENNReal.ofReal x * klDiv (P : Measure ℝ) Qs + ENNReal.ofReal c * klDiv (P' : Measure ℝ) Qs'
      ≤ ENNReal.ofReal x * (klDiv (P : Measure ℝ) Q + η s) +
          ENNReal.ofReal c * (klDiv (P' : Measure ℝ) Q' + η s) := by
        gcongr
        exact h4.trans (min_le_right _ _)
    _ = _ := by ring

/-- [INC-P013, Proposition `prop:lower`] Every learner of `Cons(N')` pulls a suboptimal arm at least
`(D_a(c̄_a) - o(1)) log T` times in expectation. For `0 < x < D_a(c̄_a)`, a strict pair
(`exists_strict_pair`) gives the alternative instance of
`Incognita.P002.ofReal_le_liminf_of_exists_alternative`. The hypothesis `L_k > 0` (`_hL`) is not
used: it follows from `(ν, ν') ∈ Θ`. -/
theorem lower_bound {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ}
    (_hL : ∀ k, 0 < L k) (N' : ℕ → α → ℕ) {π : TransferAlgorithm α}
    (hπ : IsConsistentOnSizes (unitDriftClass 𝓕 L) N' π) {ν ν' : Kernel α ℝ}
    (hνν' : (ν, ν') ∈ unitDriftClass 𝓕 L) {a : α} (ha : (ν a)[id] < bestMean ν)
    (hcbar : limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop < ∞) :
    ENNReal.ofReal (unitArmConstant 𝓕 L ν ν' a
        (limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop).toReal) ≤
      liminf (fun T : ℕ ↦ (∫⁻ x, (onlineCount a x.2 : ℝ≥0∞)
          ∂(gameMeasure ν' (constSize (N' T)) ν π T)) /
        ENNReal.ofReal (Real.log T)) atTop := by
  set cbar := limsup (fun T : ℕ ↦ (N' T a : ℝ≥0∞) / ENNReal.ofReal (Real.log T)) atTop
    with hcbar_def
  have hθ := hνν'
  obtain ⟨hν, hν', hd⟩ := hνν'
  have := hν.1
  have := hν'.1
  refine P002.ofReal_le_liminf_of_exists_alternative hK (I := unitDriftClass 𝓕 L)
    (fun _ hp ↦ ⟨hp.1, hp.2.1⟩) hπ hθ ha hcbar_def.symm hcbar.ne fun x hx0 hx ↦ ?_
  -- `J_a(x, c̄_a) < 1`, as `x < D_a(c̄_a)`
  have hJ : unitProgramme 𝓕 (L a) (ν a) (ν' a) (bestMean ν) x cbar.toReal < 1 := by
    by_contra h
    exact hx.not_ge (csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hx0, not_lt.1 h⟩)
  obtain ⟨R, R', hR, hR', hRμ, hRR', hfin, hlt⟩ := exists_strict_pair h𝓕
    (P := ⟨ν a, inferInstance⟩) (P' := ⟨ν' a, inferInstance⟩)
    (mem_unitIntervalLaws_iff.2 (hν.2 a)) (mem_unitIntervalLaws_iff.2 (hν'.2 a)) (hd a) ha hx0 hJ
  rw [ENNReal.ofReal_toReal hcbar.ne] at hlt
  -- the instance with the pair of the arm `a` replaced by `(R, R')`
  obtain ⟨ν₂, hν₂, hν₂a, hν₂k⟩ := P008.exists_update hν a
    (Q := R) ⟨inferInstance, mem_unitIntervalLaws_iff.1 hR⟩
  obtain ⟨ν₂', hν₂', hν₂'a, hν₂'k⟩ := P008.exists_update hν' a
    (Q := R') ⟨inferInstance, mem_unitIntervalLaws_iff.1 hR'⟩
  refine ⟨ν₂, ν₂', ⟨hν₂, hν₂', fun k ↦ ?_⟩, hν₂k, hν₂'k, by rwa [hν₂a], by rwa [hν₂'a],
    by rwa [hν₂a, hν₂'a]⟩
  by_cases hk : k = a
  · rw [hk, hν₂a, hν₂'a]
    exact hRR'
  · rw [hν₂k k hk, hν₂'k k hk]
    exact hd k

end Incognita.P013
