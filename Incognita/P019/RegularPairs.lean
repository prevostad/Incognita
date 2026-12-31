/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Box
public import Incognita.ForLML.InformationTheory.KullbackLeibler.Convex
public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.Basic
public import Incognita.P007.Gaussian

/-! # P019, `prop:regular`: three families of regular pairs

A pair `(P, u)` is regular in a class `F` when two laws of `F`, with means on both sides of `u`, are
almost as close to `P` as the class allows, and are both close to a third law `G`. In the three
cases of [INC-P019, Proposition `prop:regular`] the two laws are on a curve `x ↦ q x` of laws of `F`
whose mean crosses `u` at `x₀`, and `G = q x₀` (`exists_close_of_curve`):

* `regular_convex`: the segment from `P` to an almost optimal competitor, for a convex class;
* `regular_family`: the family itself, for a one-parameter family;
* `regular_gaussian`: the Gaussian laws of variance `v + (u - m)²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P019

/-- The two close laws of a regular pair, from a curve `q` of laws whose mean crosses `u` at `x₀`:
the laws `P^±` are `q x` for `x` close to `x₀` on each side, and `G = q x₀`. -/
lemma exists_close_of_curve {F : Set (Measure ℝ)} {P : Measure ℝ} {u : ℝ} {q : ℝ → Measure ℝ}
    {x₀ : ℝ} [IsProbabilityMeasure (q x₀)] {ε : ℝ≥0} (hF : ∀ᶠ x in 𝓝 x₀, q x ∈ F)
    (hl : ∀ᶠ x in 𝓝[<] x₀, (q x)[id] < u) (hr : ∀ᶠ x in 𝓝[>] x₀, u < (q x)[id])
    (hP : ∀ᶠ x in 𝓝 x₀, klDiv P (q x) ≤ dInf F P u + ε)
    (hG : ∀ᶠ x in 𝓝 x₀, klDiv (q x₀) (q x) ≤ ε) :
    ∃ Pm ∈ F, ∃ Pp ∈ F, ∃ G : Measure ℝ, IsProbabilityMeasure G ∧
      Pm[id] < u ∧ u < Pp[id] ∧ klDiv P Pm ≤ dInf F P u + ε ∧ klDiv P Pp ≤ dInf F P u + ε ∧
      klDiv G Pm ≤ ε ∧ klDiv G Pp ≤ ε := by
  have h := hF.and (hP.and hG)
  obtain ⟨x, ⟨hx1, hx2, hx3⟩, hx⟩ := ((h.filter_mono nhdsWithin_le_nhds).and hl).exists
  obtain ⟨y, ⟨hy1, hy2, hy3⟩, hy⟩ := ((h.filter_mono nhdsWithin_le_nhds).and hr).exists
  exact ⟨q x, hx1, q y, hy1, q x₀, inferInstance, hx, hy, hx2, hy2, hx3, hy3⟩

/-- Along a segment `q s = (1 - s) P + s Q` of probability measures, the relative entropy
`KL(q s₀, q s)` is at most any `ε > 0` for `s` close to `s₀ ∈ (0, 1)`: the density of `q s₀` with
respect to `q s` is at most `max ((1 - s₀) / (1 - s)) (s₀ / s)`. -/
private lemma eventually_klDiv_segment_le {P Q : Measure ℝ} {q : ℝ → Measure ℝ}
    (hq : ∀ s, q s = ENNReal.ofReal (1 - s) • P + ENNReal.ofReal s • Q)
    (hq1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, IsProbabilityMeasure (q s)) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, klDiv (q s₀) (q s) ≤ ε := by
  have h0 : 0 < s₀ := hs₀.1
  have h1 : 0 < 1 - s₀ := sub_pos.2 hs₀.2
  set c : ℝ → ℝ := fun s ↦ min ((1 - s) / (1 - s₀)) (s / s₀) with hc
  have hc₀ : c s₀ = 1 := by simp [hc, h0.ne', h1.ne']
  have hcont : ContinuousAt (fun s ↦ -Real.log (c s)) s₀ := by
    refine (ContinuousAt.log ?_ (by rw [hc₀]; exact one_ne_zero)).neg
    fun_prop
  have hlt : ∀ᶠ s in 𝓝 s₀, -Real.log (c s) < ε :=
    hcont.eventually_lt_const (by simpa [hc₀] using hε)
  filter_upwards [hlt, Ioo_mem_nhds hs₀.1 hs₀.2] with s hs hs1
  have := hq1 s hs1
  have := hq1 s₀ hs₀
  have hcs : 0 < c s := lt_min (div_pos (sub_pos.2 hs1.2) h1) (div_pos hs1.1 h0)
  have hle : (c s).toNNReal • q s₀ ≤ q s := by
    change ENNReal.ofReal (c s) • q s₀ ≤ q s
    rw [hq, hq, smul_add, smul_smul, smul_smul, ← ENNReal.ofReal_mul hcs.le,
      ← ENNReal.ofReal_mul hcs.le]
    gcongr
    · exact (le_div_iff₀ h1).1 (min_le_left _ _)
    · exact (le_div_iff₀ h0).1 (min_le_right _ _)
  refine (klDiv_le_ofReal_neg_log_of_smul_le (Real.toNNReal_pos.2 hcs) hle).trans ?_
  rw [Real.coe_toNNReal _ hcs.le]
  exact (ENNReal.ofReal_le_ofReal hs.le).trans_eq (ENNReal.ofReal_coe_nnreal)

/-- [INC-P019, Proposition `prop:regular`(i)] Let `F` be a class, `P ∈ F` and `u > m(P)`. If `F` is
convex and `𝒦(P, u) < ∞`, then `(P, u)` is regular in `F`. -/
theorem regular_convex {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {P : Measure ℝ} (hP : P ∈ F) {u : ℝ} (hu : P[id] < u) (hconv : Convex ℝ≥0∞ F)
    (hfin : LMLExplore.Bandits.dInf F P u ≠ ∞) : IsRegularPair F P u := by
  refine ⟨hP, hu, hfin, fun ε hε ↦ ?_⟩
  -- an almost optimal competitor `Q`
  obtain ⟨Q, hQ, hQu, hPQ⟩ := dInf_lt_iff.1
    (ENNReal.lt_add_right hfin (ENNReal.coe_pos.2 hε).ne')
  have := hF.isProbabilityMeasure P hP
  have := hF.isProbabilityMeasure Q hQ
  set q : ℝ → Measure ℝ := fun s ↦ ENNReal.ofReal (1 - s) • P + ENNReal.ofReal s • Q with hq
  have hmem {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : q s ∈ F := by
    refine hconv hP hQ zero_le zero_le ?_
    rw [← ENNReal.ofReal_add (sub_pos.2 hs.2).le hs.1.le]
    simp
  have hq1 (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) : IsProbabilityMeasure (q s) :=
    hF.isProbabilityMeasure _ (hmem hs)
  have hmean {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : (q s)[id] = P[id] + s * (Q[id] - P[id]) := by
    rw [hq, integral_add_measure ((hF.integrable P hP).smul_measure ENNReal.ofReal_ne_top)
      ((hF.integrable Q hQ).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal (sub_pos.2 hs.2).le,
      ENNReal.toReal_ofReal hs.1.le]
    simp only [smul_eq_mul]
    ring
  -- the level `u` is the mean of `q s₀`
  have hd : 0 < Q[id] - P[id] := sub_pos.2 (hu.trans hQu)
  set s₀ : ℝ := (u - P[id]) / (Q[id] - P[id]) with hs₀
  have hs₀1 : s₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.2 hu) hd, (div_lt_one hd).2 (sub_lt_sub_right hQu _)⟩
  have hs₀u : P[id] + s₀ * (Q[id] - P[id]) = u := by
    rw [hs₀, div_mul_cancel₀ _ hd.ne']
    ring
  have := hq1 s₀ hs₀1
  have hI : ∀ᶠ s in 𝓝 s₀, s ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhds hs₀1.1 hs₀1.2
  refine exists_close_of_curve (q := q) (x₀ := s₀) (hI.mono fun s hs ↦ hmem hs) ?_ ?_
    (hI.mono fun s hs ↦ (klDiv_mix_le hs.1.le hs.2.le).trans hPQ.le)
    (eventually_klDiv_segment_le (fun _ ↦ rfl) hq1 hs₀1 hε)
  · filter_upwards [hI.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hlt
    rw [hmean hs, ← hs₀u]
    gcongr
    exact hlt
  · filter_upwards [hI.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hlt
    rw [hmean hs, ← hs₀u]
    gcongr
    exact hlt

/-- [INC-P019, Proposition `prop:regular`(ii)] Let `F = {P_θ : θ ∈ Θ}` be a class, for an open
interval `Θ`, such that `θ ↦ m(P_θ)` is continuous and strictly increasing on `Θ`,
`(θ, θ') ↦ KL(P_θ, P_θ')` is finite and continuous on `Θ × Θ`, and non-decreasing in `θ'` on
`{θ' ≥ θ}`. If `u = m(P_ϑ) > m(P_θ)` with `ϑ ∈ Θ`, then `(P_θ, u)` is regular in `F` and
`𝒦(P_θ, u) = KL(P_θ, P_ϑ)`. The proof uses neither the continuity of the mean nor that `Θ` is an
interval: a law of mean larger than `u` is some `P_θ'` with `θ' > ϑ`. -/
theorem regular_family {Θ : Set ℝ} (hΘ : IsOpen Θ)
    (_hΘ' : Θ.OrdConnected) {p : ℝ → Measure ℝ} (hF : IsLawClass (p '' Θ))
    (_hcont : ContinuousOn (fun θ ↦ (p θ)[id]) Θ) (hmono : StrictMonoOn (fun θ ↦ (p θ)[id]) Θ)
    (hfin : ∀ θ ∈ Θ, ∀ θ' ∈ Θ, InformationTheory.klDiv (p θ) (p θ') ≠ ∞)
    (hkl : ContinuousOn (fun q : ℝ × ℝ ↦ InformationTheory.klDiv (p q.1) (p q.2)) (Θ ×ˢ Θ))
    (hkl' : ∀ θ ∈ Θ, MonotoneOn (fun θ' ↦ InformationTheory.klDiv (p θ) (p θ')) (Θ ∩ Set.Ici θ))
    {θ ϑ : ℝ} (hθ : θ ∈ Θ) (hϑ : ϑ ∈ Θ) (hu : (p θ)[id] < (p ϑ)[id]) :
    IsRegularPair (p '' Θ) (p θ) (p ϑ)[id] ∧
      LMLExplore.Bandits.dInf (p '' Θ) (p θ) (p ϑ)[id] =
        InformationTheory.klDiv (p θ) (p ϑ) := by
  have hΘn : Θ ∈ 𝓝 ϑ := hΘ.mem_nhds hϑ
  have hθϑ : θ < ϑ := (hmono.lt_iff_lt hθ hϑ).1 hu
  have hc {η : ℝ} (hη : η ∈ Θ) : ContinuousAt (fun x ↦ klDiv (p η) (p x)) ϑ :=
    (hkl.comp (f := fun x : ℝ ↦ (η, x)) (by fun_prop) fun x hx ↦ ⟨hη, hx⟩).continuousAt hΘn
  have hr : ∀ᶠ x in 𝓝[>] ϑ, x ∈ Θ ∧ (p ϑ)[id] < (p x)[id] := by
    filter_upwards [nhdsWithin_le_nhds hΘn, self_mem_nhdsWithin] with x hx hlt
    exact ⟨hx, hmono hϑ hx hlt⟩
  have hdInf : dInf (p '' Θ) (p θ) (p ϑ)[id] = klDiv (p θ) (p ϑ) := by
    refine le_antisymm (ge_of_tendsto ((hc hθ).tendsto.mono_left nhdsWithin_le_nhds)
      (hr.mono fun x hx ↦ dInf_le (Set.mem_image_of_mem p hx.1) hx.2)) (le_dInf_iff.2 ?_)
    rintro _ ⟨x, hx, rfl⟩ hlt
    have hϑx : ϑ < x := (hmono.lt_iff_lt hϑ hx).1 hlt
    exact hkl' θ hθ ⟨hϑ, hθϑ.le⟩ ⟨hx, (hθϑ.trans hϑx).le⟩ hϑx.le
  refine ⟨⟨Set.mem_image_of_mem p hθ, hu, by rw [hdInf]; exact hfin θ hθ ϑ hϑ, fun ε hε ↦ ?_⟩,
    hdInf⟩
  have hε' : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.2 hε
  have := hF.isProbabilityMeasure _ (Set.mem_image_of_mem p hϑ)
  refine exists_close_of_curve (q := p) (x₀ := ϑ)
    (Filter.mem_of_superset hΘn fun x hx ↦ Set.mem_image_of_mem p hx) ?_
    (hr.mono fun x hx ↦ hx.2) ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds hΘn, self_mem_nhdsWithin] with x hx hlt
    exact hmono hx hϑ hlt
  · rw [hdInf]
    exact ((hc hθ).eventually_lt_const
      (ENNReal.lt_add_right (hfin θ hθ ϑ hϑ) hε'.ne')).mono fun x hx ↦ hx.le
  · exact ((hc hϑ).eventually_lt_const (by simpa only [klDiv_self] using hε')).mono
      fun x hx ↦ hx.le

/-- [INC-P019, Proposition `prop:regular`(iii)] Let `F` be the set of all Gaussian laws of positive
variance, `P ∈ F` with mean `m` and variance `v`, and `u > m`. Then `(P, u)` is regular in `F` and
`𝒦(P, u) = (1/2) log(1 + (u - m)² / v)`. The value is `Incognita.P007.kinf_gaussian`. -/
theorem regular_gaussian {m : ℝ} {v : ℝ≥0} (hv : 0 < v) {u : ℝ}
    (hu : m < u) :
    IsRegularPair gaussianLaws (gaussianReal m v) u ∧
      LMLExplore.Bandits.dInf gaussianLaws (gaussianReal m v) u =
        ENNReal.ofReal (1 / 2 * Real.log (1 + (u - m) ^ 2 / v)) := by
  have hdInf := Incognita.P007.kinf_gaussian hv hu.le
  have hmean (x : ℝ) (w : ℝ≥0) : (gaussianReal x w)[id] = x := integral_id_gaussianReal
  refine ⟨⟨gaussianReal_mem_gaussianLaws m hv, by rwa [hmean], by rw [hdInf]; exact
    ENNReal.ofReal_ne_top, fun ε hε ↦ ?_⟩, hdInf⟩
  have hε' : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.2 hε
  set w : ℝ≥0 := v + ((m - u) ^ 2).toNNReal with hw
  have hw0 : 0 < w := add_pos_of_pos_of_nonneg hv zero_le
  have hc (x : ℝ) {v' : ℝ≥0} (hv' : v' ≠ 0) :
      ContinuousAt (fun y ↦ klDiv (gaussianReal x v') (gaussianReal y w)) u :=
    (LMLExplore.continuousOn_klDiv_gaussianReal.comp_continuous
      (f := fun y : ℝ ↦ ((x, v'), (y, w))) (by fun_prop) fun y ↦ ⟨hv', hw0.ne'⟩).continuousAt
  have hval : klDiv (gaussianReal m v) (gaussianReal u w) = dInf gaussianLaws (gaussianReal m v) u
      := by
    rw [hdInf, LMLExplore.klDiv_gaussianReal_gaussianReal_add_sq hv.ne', ← neg_sub u m, neg_sq,
      one_div_mul_eq_div]
  refine exists_close_of_curve (q := fun x ↦ gaussianReal x w) (x₀ := u)
    (.of_forall fun x ↦ gaussianReal_mem_gaussianLaws x hw0) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rwa [hmean]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rwa [hmean]
  · refine ((hc m hv.ne').eventually_lt_const ?_).mono fun x hx ↦ hx.le
    simp only [hval]
    exact ENNReal.lt_add_right (by rw [hdInf]; exact ENNReal.ofReal_ne_top) hε'.ne'
  · exact ((hc u hw0.ne').eventually_lt_const (by simpa only [klDiv_self] using hε')).mono
      fun x hx ↦ hx.le

end Incognita.P019
