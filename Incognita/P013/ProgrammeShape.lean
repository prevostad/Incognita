/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.UnitRelations

/-! # P013: shape and growth of the programme

[INC-P013, Lemmas `lem:D-limit` and `lem:growth`]. For an arm with `μ_a < μ⋆`, the programme
`x ↦ J_a(x, c)` is infinite on `(0, ∞)`, or finite, concave and strictly increasing there; it
exceeds `1` beyond the constant `D_a(c)`, with a linear growth of slope at least
`𝒦_inf(ν_a, μ⋆) > 0`.

The proof goes through `unitProgramme_add_le`:
`J_a(x₀, c) + (x - x₀) 𝒦_inf(ν_a, μ⋆) ≤ J_a(x, c)` for `0 ≤ x₀ ≤ x`, which holds pair by pair, since
`KL(ν_a, Q) ≥ 𝒦_inf(ν_a, μ⋆)`. It gives the strict increase, the crossing and the growth without the
chord bounds of the paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

/-- [INC-P013, proof of Lemma `lem:D-limit`] The divergence `𝒦_inf(P, μ)` to a level above the mean
of `P` is positive. -/
lemma kInfUpper_unitIntervalLaws_pos {P : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) {μ : ℝ}
    (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ ≤ 1) :
    0 < kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) P μ := by
  have hm := integral_mem_Icc_of_mem_unitTvClass (mem_unitIntervalLaws_iff.1 hP) id_mem_unitTvClass
  refine lt_of_lt_of_le ?_ (klBer_le_kInfUpper_of_subset_unitIntervalLaws subset_rfl hP hμ.le)
  rw [pos_iff_ne_zero, Ne, LMLExplore.klBer_eq_zero_iff hm ⟨hm.1.trans hμ.le, hμ1⟩]
  exact hμ.ne

section Programme

variable (𝓕 : Set (ℝ → ℝ)) (l : ℝ) (P : ProbabilityMeasure ℝ) (P' : Measure ℝ) (μ : ℝ)

/-- [INC-P013, proof of Lemma `lem:growth`] Between `x₀` and `x`, the programme grows by at least
`(x - x₀) 𝒦_inf(ν_a, μ⋆)`. -/
lemma unitProgramme_add_le (c : ℝ) {x₀ x : ℝ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x) :
    unitProgramme 𝓕 l P P' μ x₀ c + ENNReal.ofReal (x - x₀) *
        kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ ≤
      unitProgramme 𝓕 l P P' μ x c := by
  refine le_iInf₂ fun p hp ↦ ?_
  have h : ENNReal.ofReal x = ENNReal.ofReal x₀ + ENNReal.ofReal (x - x₀) := by
    rw [← ENNReal.ofReal_add hx₀ (sub_nonneg.2 hx), add_sub_cancel]
  rw [h, add_mul, add_right_comm]
  exact add_le_add (iInf₂_le p hp) (by gcongr; exact kInfUpper_le hp.1 hp.2.2.1)

/-- [INC-P013, proof of Lemma `lem:D-limit`] The programme is concave in the weight of the target:
it is an infimum of functions affine in this weight. -/
lemma le_unitProgramme_add (c : ℝ) {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal a * unitProgramme 𝓕 l P P' μ x c +
        ENNReal.ofReal b * unitProgramme 𝓕 l P P' μ y c ≤
      unitProgramme 𝓕 l P P' μ (a * x + b * y) c := by
  refine le_iInf₂ fun p hp ↦ ?_
  calc _ ≤ ENNReal.ofReal a * (ENNReal.ofReal x * klDiv (P : Measure ℝ) p.1 +
          ENNReal.ofReal c * klDiv P' p.2) +
        ENNReal.ofReal b * (ENNReal.ofReal y * klDiv (P : Measure ℝ) p.1 +
          ENNReal.ofReal c * klDiv P' p.2) := by
        gcongr <;> exact iInf₂_le p hp
    _ = ENNReal.ofReal (a * x + b * y) * klDiv (P : Measure ℝ) p.1 +
        ENNReal.ofReal (a + b) * (ENNReal.ofReal c * klDiv P' p.2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add ha hb,
          ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
        ring
    _ = _ := by rw [hab, ENNReal.ofReal_one, one_mul]

/-- [INC-P013, proof of Lemma `lem:D-limit`] The programme is infinite at every `x > 0` as soon as
it is at one. -/
lemma unitProgramme_eq_top_of_eq_top {c x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : unitProgramme 𝓕 l P P' μ x c = ∞) : unitProgramme 𝓕 l P P' μ y c = ∞ := by
  simp only [unitProgramme, iInf_eq_top, ENNReal.add_eq_top, ENNReal.mul_eq_top, ne_eq,
    ENNReal.ofReal_eq_zero, not_le, ENNReal.ofReal_ne_top, false_and, or_false, hx, hy,
    true_and] at h ⊢
  exact h

variable {P μ}

/-- [INC-P013, Lemma `lem:D-limit`]: the constant `D_a(c)` is finite, that is, the programme reaches
`1`. -/
lemma nonempty_setOf_one_le_unitProgramme (hP : P ∈ unitIntervalLaws)
    (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ ≤ 1) (c : ℝ) :
    {x : ℝ | 0 < x ∧ 1 ≤ unitProgramme 𝓕 l P P' μ x c}.Nonempty := by
  have hpos := kInfUpper_unitIntervalLaws_pos hP hμ hμ1
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hpos.ne' ENNReal.one_ne_top
  have hle := unitProgramme_add_le 𝓕 l P P' μ c le_rfl (Nat.cast_nonneg (α := ℝ) n)
  rw [sub_zero, ENNReal.ofReal_natCast] at hle
  refine ⟨n, Nat.cast_pos.2 (Nat.pos_of_ne_zero ?_), hn.le.trans (le_add_self.trans hle)⟩
  rintro rfl
  simp at hn

/-- [INC-P013, Lemma `lem:D-limit`], the crossing: `J_a(x, c) > 1` for `x > D_a(c)`. -/
lemma one_lt_unitProgramme (hP : P ∈ unitIntervalLaws)
    (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ ≤ 1) {c x : ℝ}
    (hx : unitDriftConstant 𝓕 l P P' μ c < x) : 1 < unitProgramme 𝓕 l P P' μ x c := by
  obtain ⟨y, ⟨hy, h1⟩, hyx⟩ := exists_lt_of_csInf_lt
    (nonempty_setOf_one_le_unitProgramme 𝓕 l P' hP hμ hμ1 c) hx
  refine lt_of_lt_of_le ?_ (unitProgramme_add_le 𝓕 l P P' μ c hy.le hyx.le)
  exact (ENNReal.lt_add_right ENNReal.one_ne_top (mul_ne_zero
    (ENNReal.ofReal_pos.2 (sub_pos.2 hyx)).ne'
    (kInfUpper_unitIntervalLaws_pos hP hμ hμ1).ne')).trans_le (by gcongr)

end Programme

/-- [INC-P013, Lemma `lem:D-limit`] `J_a(·, c)` is infinite on `(0, ∞)`, or finite, concave and
strictly increasing there; `D_a(c)` is finite, and `J_a(·, c) > 1` beyond it. -/
theorem programme_shape {𝓕 : Set (ℝ → ℝ)} (_h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (_hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (_hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ ≤ 1)
    {c : ℝ} (_hc : 0 ≤ c) :
    ((∀ x : ℝ, 0 < x → unitProgramme 𝓕 l P P' μ x c = ∞) ∨
      ((∀ x : ℝ, 0 < x → unitProgramme 𝓕 l P P' μ x c < ∞) ∧
        ConcaveOn ℝ (Set.Ioi 0) (fun x ↦ (unitProgramme 𝓕 l P P' μ x c).toReal) ∧
        StrictMonoOn (fun x ↦ unitProgramme 𝓕 l P P' μ x c) (Set.Ioi 0))) ∧
    {x : ℝ | 0 < x ∧ 1 ≤ unitProgramme 𝓕 l P P' μ x c}.Nonempty ∧
    ∀ x : ℝ, unitDriftConstant 𝓕 l P P' μ c < x → 1 < unitProgramme 𝓕 l P P' μ x c := by
  refine ⟨?_, nonempty_setOf_one_le_unitProgramme 𝓕 l P' hP hμ hμ1 c,
    fun x hx ↦ one_lt_unitProgramme 𝓕 l P' hP hμ hμ1 hx⟩
  by_cases h1 : unitProgramme 𝓕 l P P' μ 1 c = ∞
  · exact .inl fun x hx ↦ unitProgramme_eq_top_of_eq_top 𝓕 l P P' μ one_pos hx h1
  have hfin : ∀ x : ℝ, 0 < x → unitProgramme 𝓕 l P P' μ x c < ∞ := fun x hx ↦
    lt_top_iff_ne_top.2 fun h ↦ h1 (unitProgramme_eq_top_of_eq_top 𝓕 l P P' μ hx one_pos h)
  refine .inr ⟨hfin, ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩, fun x hx y _ hxy ↦ ?_⟩
  · have h := le_unitProgramme_add 𝓕 l P P' μ c ha hb hab (le_of_lt hx) (le_of_lt hy)
    have h' := ENNReal.toReal_mono (hfin _ ((convex_Ioi (0 : ℝ)) hx hy ha hb hab)).ne h
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin x hx).ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y hy).ne), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at h'
  · exact (ENNReal.lt_add_right (hfin x hx).ne (mul_ne_zero
      (ENNReal.ofReal_pos.2 (sub_pos.2 hxy)).ne'
      (kInfUpper_unitIntervalLaws_pos hP hμ hμ1).ne')).trans_le
      (unitProgramme_add_le 𝓕 l P P' μ c (le_of_lt hx) hxy.le)

/-- [INC-P013, Lemma `lem:growth`] Beyond `D_a(c)`, the programme grows at least linearly, with
slope `𝒦_inf(ν_a, μ⋆)`. -/
theorem programme_growth {𝓕 : Set (ℝ → ℝ)} (_h𝓕 : 𝓕 ∈ unitDistanceClasses) {l : ℝ} (_hl : 0 < l)
    {P P' : ProbabilityMeasure ℝ} (hP : P ∈ unitIntervalLaws) (_hP' : P' ∈ unitIntervalLaws)
    {μ : ℝ} (hμ : (P : Measure ℝ)[id] < μ) (hμ1 : μ ≤ 1)
    {c : ℝ} (_hc : 0 ≤ c) (hfin : ∀ x : ℝ, 0 < x → unitProgramme 𝓕 l P P' μ x c < ∞)
    {x : ℝ} (hx : unitDriftConstant 𝓕 l P P' μ c < x) :
    1 + ENNReal.ofReal (x - unitDriftConstant 𝓕 l P P' μ c) *
        kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws (fun Q ↦ (Q : Measure ℝ)[id]) P μ ≤
      unitProgramme 𝓕 l P P' μ x c := by
  have hKtop : kInfUpper ProbabilityMeasure.toMeasure unitIntervalLaws
      (fun Q ↦ (Q : Measure ℝ)[id]) P μ ≠ ∞ := by
    intro h
    have h1 := unitProgramme_add_le 𝓕 l P P' μ c le_rfl zero_le_one
    rw [h, sub_zero, ENNReal.ofReal_one, one_mul, add_top, top_le_iff] at h1
    exact (hfin 1 one_pos).ne h1
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sInf
    (nonempty_setOf_one_le_unitProgramme 𝓕 l (P' : Measure ℝ) hP hμ hμ1 c)
    ⟨0, fun _ hy ↦ hy.1.le⟩
  refine le_of_tendsto (tendsto_const_nhds.add (ENNReal.Tendsto.mul_const
    (ENNReal.tendsto_ofReal (tendsto_const_nhds.sub hu)) (.inr hKtop)))
    ((hu.eventually_lt_const hx).mono fun n hn ↦ ?_)
  exact (add_le_add_left (huS n).2 _).trans
    (unitProgramme_add_le 𝓕 l P P' μ c (huS n).1.le hn.le)

end Incognita.P013
