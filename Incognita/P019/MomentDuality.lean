/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.InformationTheory.KullbackLeibler.Basic
public import Incognita.P005.FiniteDuality
public import Incognita.P005.MixtureDualSet
public import Incognita.P019.HeavyTailsEstimator
public import LMLExplore.EValues.TestSupermartingale.IID
public import LMLExplore.Probability.Martingale.ExactVille
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! # P019, `cor:families`(d): empirical duality and upper deviation for heavy tails

The dual upper bound of [AJK21, Lemma 7] for an empirical law on `momentLaws γ D` at a level
`μ < D^{1/(1+γ)}` and the anytime upper deviation [AJK21, Proposition 5].

* `momentDualSet_compact_convex_interior`: `Λ(γ, D, μ)` is compact, convex, contains `0`, and has
  nonempty interior.
* `dInf_momentLaws_mean_lt_le_klDiv`: `𝒦_{F'}(P, μ) ≤ KL(P, Q)` for `Q ∈ momentLaws γ D`,
  `μ ≤ m(Q)`.
* `dInf_momentLaws_empirical_le_dual`: `n 𝒦(P̂_z, μ) ≤ log max_{λ ∈ Λ} ∏ h_λ(z_i)`.
* `momentLaws_upper_deviation`: `ℙ(∃ n ≥ 1, n 𝒦(P̂_n, m(Q)) ≥ x + 1 + 2 log (n + 1)) ≤ e^{-x}`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Finset
  Incognita.StochasticBandits

open scoped ENNReal NNReal

namespace Incognita.P019

private lemma abs_le_one_add_rpow {γ : ℝ} (hγ : 0 < γ) (y : ℝ) : |y| ≤ 1 + |y| ^ (1 + γ) := by
  rcases le_total |y| 1 with h | h
  · linarith [Real.rpow_nonneg (abs_nonneg y) (1 + γ)]
  · calc |y| = |y| ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ |y| ^ (1 + γ) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
      _ ≤ 1 + |y| ^ (1 + γ) := le_add_of_nonneg_left zero_le_one

private lemma integral_momentIntegrand_le_one {γ D μ : ℝ} (hγ : 0 < γ) (hD : 0 < D)
    {Q : Measure ℝ} (hQ : Q ∈ momentLaws γ D) (hQm : μ ≤ Q[id]) {lam : ℝ × ℝ}
    (hl1 : 0 ≤ lam.1) (hl2 : 0 ≤ lam.2) :
    Integrable (fun y ↦ 1 - lam.1 * (y - μ) - lam.2 * (D - |y| ^ (1 + γ))) Q ∧
      ∫ y, (1 - lam.1 * (y - μ) - lam.2 * (D - |y| ^ (1 + γ))) ∂Q ≤ 1 := by
  have := hQ.1
  have hid : Integrable (fun y : ℝ ↦ y) Q := (isLawClass_momentLaws hγ hD).integrable Q hQ
  obtain ⟨hQmom, hQmomle⟩ := integrable_moment hD hQ
  have h1 : Integrable (fun y : ℝ ↦ lam.1 * (y - μ)) Q :=
    (hid.sub (integrable_const μ)).const_mul _
  have h2 : Integrable (fun y : ℝ ↦ lam.2 * (D - |y| ^ (1 + γ))) Q :=
    ((integrable_const D).sub hQmom).const_mul _
  have h1' : Integrable (fun y : ℝ ↦ 1 - lam.1 * (y - μ)) Q := (integrable_const 1).sub h1
  refine ⟨h1'.sub h2, ?_⟩
  rw [integral_sub h1' h2, integral_sub (integrable_const 1) h1, integral_const_mul,
    integral_const_mul, integral_sub hid (integrable_const μ),
    integral_sub (integrable_const D) hQmom]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  change 1 - lam.1 * (Q[id] - μ) - lam.2 * (D - ∫ y, |y| ^ (1 + γ) ∂Q) ≤ 1; nlinarith

section DualSet

variable {γ D μ : ℝ}

/-- The dual set `Λ(γ, D, μ)` is compact, convex, contains `0`, and has nonempty interior. -/
lemma momentDualSet_compact_convex_interior (hγ : 0 < γ) (hD : 0 < D)
    (hμ : μ < D ^ (1 / (1 + γ))) :
    let Λ : Set (ℝ × ℝ) := {lam | 0 ≤ lam.1 ∧ 0 ≤ lam.2 ∧
      ∀ y : ℝ, 0 ≤ 1 - lam.1 * (y - μ) - lam.2 * (D - |y| ^ (1 + γ))}
    IsCompact Λ ∧ Convex ℝ Λ ∧ (0 : ℝ × ℝ) ∈ Λ ∧ (interior Λ).Nonempty := by
  intro Λ
  have hclosed : IsClosed Λ := by
    rw [show Λ = {lam : ℝ × ℝ | 0 ≤ lam.1} ∩ {lam : ℝ × ℝ | 0 ≤ lam.2} ∩
        ⋂ y : ℝ, {lam : ℝ × ℝ | 0 ≤ 1 - lam.1 * (y - μ) - lam.2 * (D - |y| ^ (1 + γ))} by
      ext; simp [Λ, and_assoc]]
    exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)).inter
      (isClosed_iInter fun y ↦ isClosed_le continuous_const (by fun_prop))
  have hconv : Convex ℝ Λ := fun a ha b hb s t hs ht hst ↦
    ⟨by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; nlinarith [ha.1, hb.1],
     by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; nlinarith [ha.2.1, hb.2.1],
     fun y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have h1 := ha.2.2 y; have h2 := hb.2.2 y
      have h3 : 1 - (s * a.1 + t * b.1) * (y - μ) - (s * a.2 + t * b.2) * (D - |y| ^ (1 + γ)) =
          s * (1 - a.1 * (y - μ) - a.2 * (D - |y| ^ (1 + γ))) +
            t * (1 - b.1 * (y - μ) - b.2 * (D - |y| ^ (1 + γ))) := by linear_combination -hst
      rw [h3]; nlinarith⟩
  set M := D ^ (1 / (1 + γ)) with hM
  have hsub : Λ ⊆ Set.Icc 0 (M - μ)⁻¹ ×ˢ Set.Icc 0 ((1 + (M - μ)⁻¹ * |μ|) / D) := fun lam hlam ↦ by
    have hMval : |M| ^ (1 + γ) = D := by
      rw [hM, abs_of_nonneg (by positivity), ← Real.rpow_mul hD.le,
        one_div_mul_cancel (by positivity), Real.rpow_one]
    have h1 := hlam.2.2 M; rw [hMval, sub_self, mul_zero, sub_zero] at h1
    have hl1 : lam.1 ≤ (M - μ)⁻¹ := by rw [← one_div, le_div_iff₀ (sub_pos.2 hμ)]; linarith
    have h2 := hlam.2.2 0
    rw [abs_zero, Real.zero_rpow (by positivity), sub_zero, zero_sub, mul_neg, sub_neg_eq_add] at h2
    refine ⟨⟨hlam.1, hl1⟩, ⟨hlam.2.1, (le_div_iff₀ hD).2 ?_⟩⟩
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self μ) hlam.1,
      mul_le_mul_of_nonneg_right hl1 (abs_nonneg μ)]
  set δ₂ := 1 / (2 * D); set δ₁ := min (δ₂ / 2) (1 / (4 * (1 + |μ|)))
  have hδ₂ : 0 < δ₂ := by positivity
  have hδ₁ : 0 < δ₁ := lt_min (half_pos hδ₂) (by positivity)
  have hδ12 : δ₁ < δ₂ := (min_le_left _ _).trans_lt (half_lt_self hδ₂)
  have hrect : Set.Ioo 0 δ₁ ×ˢ Set.Ioo δ₁ δ₂ ⊆ Λ := by
    rintro ⟨a, b⟩ ⟨⟨ha0, ha1⟩, ⟨hb1, hb2⟩⟩
    refine ⟨ha0.le, (hδ₁.trans hb1).le, fun y ↦ ?_⟩
    have hy := abs_le_one_add_rpow hγ y
    have ha_b : a * (1 + |μ|) ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_right (ha1.le.trans (min_le_right _ _))
        (by positivity : (0 : ℝ) ≤ 1 + |μ|)
      rwa [show 1 / (4 * (1 + |μ|)) * (1 + |μ|) = 1 / 4 by field_simp] at this
    have hbD : b * D ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hb2.le hD.le
      rwa [show δ₂ * D = 1 / 2 by simp only [δ₂]; field_simp] at this
    nlinarith [le_abs_self y, neg_le_abs y, le_abs_self μ, neg_le_abs μ,
      mul_nonneg (show 0 ≤ b - a by linarith) (Real.rpow_nonneg (abs_nonneg y) (1 + γ))]
  exact ⟨(isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub, hconv,
    ⟨le_rfl, le_rfl, fun _ ↦ by simp⟩,
    ⟨(δ₁ / 2, (δ₁ + δ₂) / 2), interior_maximal hrect (isOpen_Ioo.prod isOpen_Ioo)
      ⟨⟨half_pos hδ₁, half_lt_self hδ₁⟩, ⟨by linarith, by linarith⟩⟩⟩⟩

private lemma eq_of_momentIntegrand_eq_zero (hγ : 0 < γ) {lam : ℝ × ℝ} (hl2 : 0 < lam.2)
    (hnn : ∀ y : ℝ, 0 ≤ 1 - lam.1 * (y - μ) - lam.2 * (D - |y| ^ (1 + γ))) {u v : ℝ}
    (hu : 1 - lam.1 * (u - μ) - lam.2 * (D - |u| ^ (1 + γ)) = 0)
    (hv : 1 - lam.1 * (v - μ) - lam.2 * (D - |v| ^ (1 + γ)) = 0) : u = v := by
  by_contra huv
  have hmid : |(u + v) / 2| ^ (1 + γ) < (|u| ^ (1 + γ) + |v| ^ (1 + γ)) / 2 := by
    by_cases habs : |u| = |v|
    · have huv' : u = -v := (abs_eq_abs.1 habs).resolve_left huv
      have hv0 : v ≠ 0 := fun h0 ↦ huv (by simp [huv', h0])
      rw [huv', neg_add_cancel, zero_div, abs_zero, Real.zero_rpow (by positivity), abs_neg]
      linarith [Real.rpow_pos_of_pos (abs_pos.2 hv0) (1 + γ)]
    · have hsc := (strictConvexOn_rpow (by linarith : 1 < 1 + γ)).2 (abs_nonneg u) (abs_nonneg v)
        habs (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hsc
      exact (Real.rpow_le_rpow (abs_nonneg _)
        (by rw [abs_div, abs_two]; linarith [abs_add_le u v]) (by positivity)).trans_lt
        (hsc.trans_eq (by ring))
  have hneg := hnn ((u + v) / 2)
  have heq : 1 - lam.1 * ((u + v) / 2 - μ) - lam.2 * (D - |(u + v) / 2| ^ (1 + γ)) =
      (1 - lam.1 * (u - μ) - lam.2 * (D - |u| ^ (1 + γ)) +
        (1 - lam.1 * (v - μ) - lam.2 * (D - |v| ^ (1 + γ)))) / 2 +
        lam.2 * (|(u + v) / 2| ^ (1 + γ) - (|u| ^ (1 + γ) + |v| ^ (1 + γ)) / 2) := by ring
  rw [heq, hu, hv] at hneg; nlinarith

private lemma exists_add_smul_mem_momentDualSet (hγ : 0 < γ) {lam d : ℝ × ℝ} (hlam1 : 0 ≤ lam.1)
    (hl2 : 0 < lam.2) (hnn : ∀ y : ℝ, 0 ≤ 1 - lam.1 * (y - μ) - lam.2 * (D - |y| ^ (1 + γ)))
    (hd1 : lam.1 = 0 → 0 ≤ d.1)
    (hzero : ∀ u : ℝ, 1 - lam.1 * (u - μ) - lam.2 * (D - |u| ^ (1 + γ)) = 0 →
      0 < -(d.1 * (u - μ)) - d.2 * (D - |u| ^ (1 + γ))) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) t₀,
      0 ≤ lam.1 + t * d.1 ∧ 0 ≤ lam.2 + t * d.2 ∧
      ∀ y : ℝ, 0 ≤ 1 - (lam.1 + t * d.1) * (y - μ) - (lam.2 + t * d.2) * (D - |y| ^ (1 + γ)) := by
  set h : ℝ → ℝ := fun y ↦ 1 - lam.1 * (y - μ) - lam.2 * (D - |y| ^ (1 + γ))
  set w : ℝ → ℝ := fun y ↦ -(d.1 * (y - μ)) - d.2 * (D - |y| ^ (1 + γ))
  set C : ℝ := |d.1| * (1 + |μ|) + |d.2| * (|D| + 1) + 1
  have hw_le (y : ℝ) : |w y| ≤ C * (1 + |y| ^ (1 + γ)) := by
    have hy := abs_le_one_add_rpow hγ y
    have h2 := abs_sub D (|y| ^ (1 + γ))
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)] at h2
    have h1 : |y - μ| ≤ (1 + |μ|) * (1 + |y| ^ (1 + γ)) := by
      nlinarith [abs_sub y μ, abs_nonneg μ, Real.rpow_nonneg (abs_nonneg y) (1 + γ)]
    have h2' : |D - |y| ^ (1 + γ)| ≤ (|D| + 1) * (1 + |y| ^ (1 + γ)) := by
      nlinarith [abs_nonneg D, Real.rpow_nonneg (abs_nonneg y) (1 + γ)]
    calc |w y| ≤ |d.1| * |y - μ| + |d.2| * |D - |y| ^ (1 + γ)| := by
          simpa [w, abs_neg, abs_mul] using abs_sub (-(d.1 * (y - μ))) (d.2 * (D - |y| ^ (1 + γ)))
      _ ≤ |d.1| * ((1 + |μ|) * (1 + |y| ^ (1 + γ))) +
          |d.2| * ((|D| + 1) * (1 + |y| ^ (1 + γ))) := by gcongr
      _ ≤ C * (1 + |y| ^ (1 + γ)) := by nlinarith [Real.rpow_nonneg (abs_nonneg y) (1 + γ)]
  have hlim : Tendsto (fun r : ℝ ↦ (lam.2 / 2) * r ^ (1 + γ) - lam.1 * r) atTop atTop :=
    Filter.Tendsto.congr' (f₁ := fun r : ℝ ↦ (lam.2 / 2 * r ^ γ - lam.1) * r)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
          rw [sub_mul, mul_assoc, ← Real.rpow_add_one hr.ne', add_comm γ 1])
      ((((tendsto_rpow_atTop hγ).const_mul_atTop (half_pos hl2)).atTop_add
        tendsto_const_nhds).atTop_mul_atTop₀ tendsto_id)
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1
    (hlim.eventually_ge_atTop (lam.2 / 2 + |1 + lam.1 * μ - lam.2 * D|))
  set R := max R₀ 1
  set K : Set ℝ := Set.Icc (-R) R ∩ {y | w y ≤ 0}
  obtain ⟨δ, hδ0, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, δ ≤ h y := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨1, one_pos, fun y hy ↦ absurd (hKe ▸ hy) (Set.notMem_empty y)⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_Icc.inter_right
        (isClosed_le (by simp only [w]; fun_prop) continuous_const)).exists_isMinOn hKne
        (show Continuous h by simp only [h]; fun_prop).continuousOn
      exact ⟨h y₀, lt_of_le_of_ne (hnn y₀) fun heq ↦ not_lt.2 hy₀.2 (hzero y₀ heq.symm),
        fun y hy ↦ isMinOn_iff.1 hmin y hy⟩
  set c : ℝ := min (lam.2 / 2) (δ / (1 + R ^ (1 + γ)))
  have hlow (y : ℝ) (hwy : w y ≤ 0) : c * (1 + |y| ^ (1 + γ)) ≤ h y := by
    rcases le_or_gt R |y| with hR | hR
    · have h1 := hR₀ |y| ((le_max_left _ _).trans hR)
      have h2 := mul_le_mul_of_nonneg_left (le_abs_self y) hlam1
      have h4 := mul_le_mul_of_nonneg_right (min_le_left (lam.2 / 2) (δ / (1 + R ^ (1 + γ))))
        (show (0 : ℝ) ≤ 1 + |y| ^ (1 + γ) by positivity)
      simp only [h]; linarith [neg_le_abs (1 + lam.1 * μ - lam.2 * D)]
    · have hR0 : 0 ≤ R := zero_le_one.trans (le_max_right R₀ 1)
      calc c * (1 + |y| ^ (1 + γ)) ≤ δ / (1 + R ^ (1 + γ)) * (1 + R ^ (1 + γ)) :=
            mul_le_mul (min_le_right _ _) (by gcongr) (by positivity) (by positivity)
        _ = δ := div_mul_cancel₀ _ (by positivity)
        _ ≤ h y := hδle y ⟨abs_le.1 hR.le, hwy⟩
  obtain ⟨t₁, ht₁0, ht₁⟩ : ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t ∈ Set.Icc (0 : ℝ) t₁, 0 ≤ lam.1 + t * d.1 := by
    rcases hlam1.eq_or_lt with h0 | hpos
    · exact ⟨1, one_pos, fun t ht ↦ by linarith [mul_nonneg ht.1 (hd1 h0.symm)]⟩
    · exact ⟨lam.1 / (|d.1| + 1), by positivity, fun t ht ↦ by
        nlinarith [(le_div_iff₀ (by positivity)).1 ht.2, neg_le_abs d.1, ht.1]⟩
  refine ⟨min (min t₁ (lam.2 / (|d.2| + 1))) (c / C), by positivity, fun t ht ↦
      ⟨ht₁ t ⟨ht.1, ht.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩, ?_, fun y ↦ ?_⟩⟩
  · have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < |d.2| + 1)).1
      (ht.2.trans ((min_le_left _ _).trans (min_le_right _ _)))
    nlinarith [neg_le_abs d.2, ht.1]
  · rw [show 1 - (lam.1 + t * d.1) * (y - μ) - (lam.2 + t * d.2) * (D - |y| ^ (1 + γ)) =
        h y + t * w y by simp only [h, w]; ring]
    rcases le_or_gt (w y) 0 with hwy | hwy
    · have h1 := (le_div_iff₀ (by positivity : 0 < C)).1 (ht.2.trans (min_le_right _ _))
      nlinarith [mul_le_mul_of_nonneg_left (hw_le y) ht.1,
        mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 + |y| ^ (1 + γ) by positivity),
        neg_le_abs (w y), ht.1, hlow y hwy]
    · linarith [hnn y, mul_nonneg ht.1 hwy.le]

end DualSet

section EmpiricalDuality

variable {γ D μ : ℝ}

/-- Mixing a law `Q ∈ momentLaws γ D` of mean `≥ μ` with `δ_{M'}` (`max μ 0 < M' < D^{1/(1+γ)}`)
shows that `dInf` over `{R ∈ momentLaws γ D | R[id] < D^{1/(1+γ)}}` is at most `KL(P, Q)`. -/
lemma dInf_momentLaws_mean_lt_le_klDiv (hγ : 0 < γ) (hD : 0 < D) (hμ : μ < D ^ (1 / (1 + γ)))
    {P Q : Measure ℝ} [IsProbabilityMeasure P] (hQ : Q ∈ momentLaws γ D) (hQm : μ ≤ Q[id]) :
    LMLExplore.Bandits.dInf {R ∈ momentLaws γ D | R[id] < D ^ (1 / (1 + γ))} P μ ≤ klDiv P Q := by
  have := hQ.1
  set M := D ^ (1 / (1 + γ))
  have hMpos : 0 < M := Real.rpow_pos_of_pos hD _
  set M' := (max μ 0 + M) / 2
  have hM'0 : 0 ≤ M' := by positivity
  have hM'lt : M' < M := by simp only [M']; linarith [max_lt hμ hMpos]
  have hμM' : μ < M' := by simp only [M']; linarith [le_max_left μ 0, max_lt hμ hMpos]
  have hM'mem : Measure.dirac M' ∈ momentLaws γ D := ⟨inferInstance, by
    rw [lintegral_dirac]; refine ENNReal.ofReal_le_ofReal ?_
    calc |M'| ^ (1 + γ) = M' ^ (1 + γ) := by rw [abs_of_nonneg hM'0]
      _ ≤ M ^ (1 + γ) := Real.rpow_le_rpow hM'0 hM'lt.le (by positivity)
      _ = D := by rw [← Real.rpow_mul hD.le, one_div_mul_cancel (by positivity), Real.rpow_one]⟩
  have hQle : Q[id] ≤ M := (integral_mono ((isLawClass_momentLaws hγ hD).integrable Q hQ)
    ((isLawClass_momentLaws hγ hD).integrable Q hQ).abs fun y ↦ le_abs_self y).trans
    ((P007.momentLaws_basic hγ hD).1 Q hQ).2.2
  have hle (u : ℝ≥0) (hu0 : 0 < u) (hu1 : u < 1) :
      LMLExplore.Bandits.dInf {R ∈ momentLaws γ D | R[id] < M} P μ ≤
        klDiv P Q + ENNReal.ofReal (-Real.log ((1 - u : ℝ≥0) : ℝ)) := by
    have hsum : ((1 - u : ℝ≥0) : ℝ≥0∞) + (u : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_add, tsub_add_cancel_of_le hu1.le, ENNReal.coe_one]
    have hmem : (1 - u) • Q + u • Measure.dirac M' ∈ momentLaws γ D := by
      rw [ENNReal.smul_def, ENNReal.smul_def]
      exact convex_momentLaws hQ hM'mem zero_le zero_le hsum
    have hmean : ((1 - u) • Q + u • Measure.dirac M')[id] =
        (1 - (u : ℝ)) * Q[id] + (u : ℝ) * M' := by
      rw [ENNReal.smul_def, ENNReal.smul_def,
        integral_id_smul_add_smul (isLawClass_momentLaws hγ hD) hQ hM'mem hsum,
        ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub hu1.le, NNReal.coe_one,
        integral_dirac, id]
    have : (0 : ℝ) < u := by exact_mod_cast hu0
    have : (u : ℝ) < 1 := by exact_mod_cast hu1
    have hmem' : (1 - u) • Q + u • Measure.dirac M' ∈ {R ∈ momentLaws γ D | R[id] < M} :=
      ⟨hmem, by rw [hmean]; nlinarith⟩
    exact (LMLExplore.Bandits.dInf_le hmem' (by rw [hmean]; nlinarith)).trans
      (klDiv_smul_add_smul_le_add _ hu1)
  have hlim : Tendsto (fun u : ℝ≥0 ↦ klDiv P Q +
      ENNReal.ofReal (-Real.log ((1 - u : ℝ≥0) : ℝ))) (𝓝[>] 0) (𝓝 (klDiv P Q)) := by
    have hc : ContinuousAt (fun u : ℝ≥0 ↦ ENNReal.ofReal (-Real.log ((1 - u : ℝ≥0) : ℝ))) 0 :=
      ENNReal.continuous_ofReal.continuousAt.comp (ContinuousAt.neg (ContinuousAt.log
        (NNReal.continuous_coe.continuousAt.comp (continuous_const.sub continuous_id).continuousAt)
        (by simp)))
    simpa using tendsto_const_nhds.add (hc.tendsto.mono_left nhdsWithin_le_nhds)
  exact ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ≥0) < 1)] with u hu; exact hle u hu.1 hu.2)

/-- **Strong duality upper bound for empirical laws** [AJK21, Lemma 7]: for `γ, D > 0`,
`μ < D^{1/(1+γ)}` and `n ≥ 1` points `z`, a maximiser `λ⋆ ∈ Λ(γ, D, μ)` of `M(λ) = ∏ h_λ(z_i)`
satisfies `n 𝒦(P̂_z, μ) ≤ log M(λ⋆)`. -/
lemma dInf_momentLaws_empirical_le_dual (hγ : 0 < γ) (hD : 0 < D) (hμ : μ < D ^ (1 / (1 + γ)))
    {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℝ) :
    let Λ : Set (ℝ × ℝ) := {lam | 0 ≤ lam.1 ∧ 0 ≤ lam.2 ∧
      ∀ y : ℝ, 0 ≤ 1 - lam.1 * (y - μ) - lam.2 * (D - |y| ^ (1 + γ))}
    ∃ lamStar ∈ Λ,
      IsMaxOn (fun lam ↦ ∏ i, (1 - lam.1 * (z i - μ) - lam.2 * (D - |z i| ^ (1 + γ)))) Λ
        lamStar ∧
      (n : ℝ≥0∞) * LMLExplore.Bandits.dInf (momentLaws γ D)
          ((n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (z i)) μ ≤
        ENNReal.ofReal (Real.log (∏ i,
          (1 - lamStar.1 * (z i - μ) - lamStar.2 * (D - |z i| ^ (1 + γ))))) := by
  intro Λ
  obtain ⟨hcpt, -, h0mem, -⟩ := momentDualSet_compact_convex_interior hγ hD hμ
  set M : ℝ × ℝ → ℝ := fun lam ↦ ∏ i, (1 - lam.1 * (z i - μ) - lam.2 * (D - |z i| ^ (1 + γ)))
  obtain ⟨lamStar, hstar, hmax⟩ :=
    hcpt.exists_isMaxOn ⟨0, h0mem⟩ (show Continuous M by simp only [M]; fun_prop).continuousOn
  refine ⟨lamStar, hstar, hmax, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set Phat : Measure ℝ := (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (z i)
  have : IsProbabilityMeasure Phat := P005.isProbabilityMeasure_empirical hn z
  set h : ℝ → ℝ := fun y ↦ 1 - lamStar.1 * (y - μ) - lamStar.2 * (D - |y| ^ (1 + γ))
  have hM1 : 1 ≤ M lamStar := by
    have := isMaxOn_iff.1 hmax 0 h0mem; have : M 0 = 1 := by simp [M]
    linarith
  have hpos : ∀ i : Fin n, 0 < h (z i) := fun i ↦ lt_of_le_of_ne (hstar.2.2 (z i)) fun h0 ↦ by
    have : M lamStar = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0.symm; linarith
  set v : ℝ → ℝ × ℝ := fun y ↦ (-(y - μ), -(D - |y| ^ (1 + γ)))
  set w : Fin n → ℝ := fun i ↦ (n : ℝ)⁻¹ / h (z i)
  have hw0 : ∀ i, 0 < w i := fun i ↦ div_pos (inv_pos.2 hn0) (hpos i)
  set g : ℝ × ℝ := (∑ i, w i * (v (z i)).1, ∑ i, w i * (v (z i)).2)
  have hfermat : ∀ d : ℝ × ℝ, (∃ t₀ > 0, ∀ t ∈ Set.Icc (0 : ℝ) t₀, lamStar + t • d ∈ Λ) →
      g.1 * d.1 + g.2 * d.2 ≤ 0 := by
    rintro d ⟨t₀, ht₀, hfeas⟩
    set φ : ℝ → ℝ := fun t ↦ ∑ i, Real.log (h (z i) + t * (d.1 * (v (z i)).1 + d.2 * (v (z i)).2))
    have hderiv : HasDerivAt φ (n * (g.1 * d.1 + g.2 * d.2)) 0 := by
      convert HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const
          (d.1 * (v (z i)).1 + d.2 * (v (z i)).2)).const_add (h (z i))).log
            (by simpa using (hpos i).ne') using 1
      simp only [g, w, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hn0.ne', (hpos i).ne']
    have hloc : IsLocalMaxOn φ (Set.Ici 0) 0 := by
      have hpos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i,
          0 < h (z i) + t * (d.1 * (v (z i)).1 + d.2 * (v (z i)).2) :=
        Filter.eventually_all.2 fun i ↦ continuousAt_const.eventually_lt
          (show Continuous fun t : ℝ ↦ h (z i) + t * (d.1 * (v (z i)).1 + d.2 * (v (z i)).2) by
            fun_prop).continuousAt (by simpa using hpos i)
      filter_upwards [nhdsWithin_le_nhds hpos_ev, nhdsWithin_le_nhds (Iio_mem_nhds ht₀),
        self_mem_nhdsWithin] with t htp htlt ht0
      have hMle := isMaxOn_iff.1 hmax (lamStar + t • d) (hfeas t ⟨ht0, htlt.le⟩)
      have heq_i (i : Fin n) : 1 - (lamStar + t • d).1 * (z i - μ) -
          (lamStar + t • d).2 * (D - |z i| ^ (1 + γ)) =
          h (z i) + t * (d.1 * (v (z i)).1 + d.2 * (v (z i)).2) := by simp [h, v]; ring
      change φ t ≤ φ 0; simp only [φ, zero_mul, add_zero]
      rw [← Real.log_prod fun i _ ↦ (htp i).ne', ← Real.log_prod fun i _ ↦ (hpos i).ne']
      exact Real.log_le_log (Finset.prod_pos fun i _ ↦ htp i) (by simpa only [M, heq_i] using hMle)
    have h1 : (1 : ℝ) ∈ posTangentConeAt (Set.Ici (0 : ℝ)) 0 :=
      mem_posTangentConeAt_of_segment_subset
        (by rw [zero_add, segment_eq_Icc zero_le_one]; exact Set.Icc_subset_Ici_self)
    have hdle : n * (g.1 * d.1 + g.2 * d.2) ≤ 0 := by
      simpa using hloc.hasFDerivWithinAt_nonpos hderiv.hasDerivWithinAt.hasFDerivWithinAt h1
    nlinarith
  suffices hQ : ∃ Q : Measure ℝ, Q ∈ momentLaws γ D ∧ μ ≤ Q[id] ∧
      klDiv Phat Q ≤ ENNReal.ofReal ((n : ℝ)⁻¹ * Real.log (M lamStar)) by
    obtain ⟨Q, hQmem, hQm, hkl⟩ := hQ
    have hdle := (LMLExplore.Bandits.dInf_anti (M := {R ∈ momentLaws γ D |
      R[id] < D ^ (1 / (1 + γ))}) (fun _ h ↦ h.1)).trans
      ((dInf_momentLaws_mean_lt_le_klDiv hγ hD hμ hQmem hQm).trans hkl)
    calc (n : ℝ≥0∞) * LMLExplore.Bandits.dInf (momentLaws γ D) Phat μ
        ≤ (n : ℝ≥0∞) * ENNReal.ofReal ((n : ℝ)⁻¹ * Real.log (M lamStar)) := mul_le_mul_right hdle _
      _ = ENNReal.ofReal (Real.log (M lamStar)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc,
            mul_inv_cancel₀ hn0.ne', one_mul]
  -- Case 1: `lamStar.2 = 0` forces `lamStar = 0` and `Phat ∈ momentLaws γ D`, `μ ≤ Phat[id]`
  rcases hstar.2.1.eq_or_lt with hl2 | hl2
  · have hl1 : lamStar.1 = 0 := by
      by_contra h1
      have hl1pos : 0 < lamStar.1 := lt_of_le_of_ne hstar.1 (Ne.symm h1)
      have := hstar.2.2 (μ + 2 / lamStar.1)
      rw [← hl2, zero_mul, sub_zero, add_sub_cancel_left, mul_div_cancel₀ _ hl1pos.ne'] at this
      linarith
    have hlam0 : lamStar = 0 := Prod.ext hl1 hl2.symm
    have hg2 : g.2 ≤ 0 := by
      simpa using hfermat (0, 1) ⟨1 / D, by positivity, fun t ht ↦ by
        rw [hlam0, zero_add]; refine ⟨by simp, by simp [ht.1], fun y ↦ ?_⟩
        have htD := mul_le_mul_of_nonneg_right ht.2 hD.le; rw [one_div_mul_cancel hD.ne'] at htD
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, mul_one, zero_mul, sub_zero]
        nlinarith [Real.rpow_nonneg (abs_nonneg y) (1 + γ), ht.1]⟩
    have hg1 : g.1 ≤ 0 := by
      have hε (ε : ℝ) (hε : 0 < ε) : g.1 + g.2 * ε ≤ 0 := by
        set r := ε ^ (1 / γ); have hr : 0 < r := Real.rpow_pos_of_pos hε _
        set B := |μ| + ε * D + r⁻¹ + 1
        simpa using hfermat (1, ε) ⟨1 / B, by positivity, fun t ht ↦ by
          rw [hlam0, zero_add]
          refine ⟨by simp [ht.1], by simp [mul_nonneg ht.1 hε.le], fun y ↦ ?_⟩
          have hy : -r⁻¹ ≤ ε * |y| ^ (1 + γ) - y := by
            have h1 := abs_le_one_add_rpow hγ (r * y)
            rw [abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg y),
              Real.rpow_add hr, Real.rpow_one, ← Real.rpow_mul hε.le, one_div_mul_cancel hγ.ne',
              Real.rpow_one] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hr.le)
            simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul, mul_one] at h2
            linarith [le_abs_self y]
          have htB := mul_le_mul_of_nonneg_right ht.2 (by positivity : (0 : ℝ) ≤ B)
          rw [one_div_mul_cancel (by positivity)] at htB
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
          nlinarith [neg_le_abs μ, ht.1]⟩
      by_contra! hpos1
      set ε := g.1 / (2 * (|g.2| + 1))
      have h1 := hε ε (by positivity)
      have h2 : ε * (|g.2| + 1) = g.1 / 2 := by simp only [ε]; field_simp
      nlinarith [neg_le_abs g.2, show 0 < ε by positivity]
    have hhi (i : Fin n) : h (z i) = 1 := by simp [h, hlam0]
    refine ⟨Phat, ⟨inferInstance, ?_⟩, ?_, by rw [klDiv_self]; exact zero_le⟩
    · simp only [Phat, lintegral_smul_measure, lintegral_finsetSum_measure, lintegral_dirac,
        smul_eq_mul]
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn0,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hn0.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [g, w, v, hhi, div_one, mul_neg, Finset.sum_neg_distrib, neg_nonpos, mul_sub,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.mul_sum] at hg2 ⊢
      have : (n : ℝ) * ((n : ℝ)⁻¹ * D) = D := by field_simp
      linarith
    · rw [show Phat = (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (z i) from rfl, integral_smul_measure,
        integral_finsetSum_measure fun i _ ↦ integrable_dirac (by simp)]
      simp only [integral_dirac, id, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
        Finset.mul_sum]
      simp only [g, w, v, hhi, div_one, mul_neg, Finset.sum_neg_distrib, neg_nonpos, mul_sub,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hg1
      have : (n : ℝ) * ((n : ℝ)⁻¹ * μ) = μ := by field_simp
      linarith
  -- Case 2: `lamStar.2 > 0`
  have hfermat_ge : ∀ d : ℝ × ℝ, (lamStar.1 = 0 → 0 ≤ d.1) →
      (∀ u, h u = 0 → 0 ≤ d.1 * (v u).1 + d.2 * (v u).2) → g.1 * d.1 + g.2 * d.2 ≤ 0 := by
    intro d hd1 hzero
    have hε (ε : ℝ) (hε : 0 < ε) :
        g.1 * (d.1 - ε * lamStar.1) + g.2 * (d.2 - ε * lamStar.2) ≤ 0 := by
      obtain ⟨t₀, ht₀, ht⟩ := exists_add_smul_mem_momentDualSet hγ hstar.1 hl2 hstar.2.2
        (d := (d.1 - ε * lamStar.1, d.2 - ε * lamStar.2)) (fun h0 ↦ by simp [h0, hd1 h0])
        fun u hu ↦ by have := hzero u hu; simp only [v] at hu this ⊢; nlinarith
      exact hfermat (d.1 - ε * lamStar.1, d.2 - ε * lamStar.2)
        ⟨t₀, ht₀, fun t ht' ↦ by simpa [Λ] using ht t ht'⟩
    by_contra! hpos'
    set A := g.1 * lamStar.1 + g.2 * lamStar.2
    set ε := (g.1 * d.1 + g.2 * d.2) / (2 * (|A| + 1))
    have h1 := hε ε (by positivity)
    have h2 : ε * (|A| + 1) = (g.1 * d.1 + g.2 * d.2) / 2 := by simp only [ε]; field_simp
    have h3 : g.1 * (d.1 - ε * lamStar.1) + g.2 * (d.2 - ε * lamStar.2) =
        g.1 * d.1 + g.2 * d.2 - ε * A := by simp only [A]; ring
    nlinarith [le_abs_self A, show 0 < ε by positivity]
  obtain ⟨u, β, hβ0, hβu, hQ1, hQ2, hQlam⟩ : ∃ u β : ℝ, 0 ≤ β ∧ (β = 0 ∨ h u = 0) ∧
      g.1 + β * (v u).1 ≤ 0 ∧ g.2 + β * (v u).2 = 0 ∧
      lamStar.1 * (g.1 + β * (v u).1) + lamStar.2 * (g.2 + β * (v u).2) = 0 := by
    by_cases hne : ∃ u, h u = 0
    · obtain ⟨u, hu⟩ := hne
      have huniq : ∀ u', h u' = 0 → u' = u := fun u' hu' ↦
        eq_of_momentIntegrand_eq_zero hγ hl2 hstar.2.2 hu' hu
      have hlu : lamStar.1 * (v u).1 + lamStar.2 * (v u).2 = -1 := by
        simp only [h, v] at hu ⊢; linarith
      rcases hstar.1.eq_or_lt with hl1 | hl1
      · have hvu2 : (v u).2 = -lamStar.2⁻¹ := by
          rw [← hl1, zero_mul, zero_add] at hlu; field_simp [hl2.ne']; linarith
        have hg2 : 0 ≤ g.2 := by
          have := hfermat_ge (0, -1) (fun _ ↦ le_rfl) fun u' hu' ↦ by
            rw [huniq u' hu', zero_mul, zero_add, hvu2]; linarith [inv_pos.2 hl2]
          linarith
        refine ⟨u, lamStar.2 * g.2, mul_nonneg hl2.le hg2, Or.inr hu, ?_,
          by rw [hvu2]; field_simp [hl2.ne']; ring,
          by rw [← hl1, zero_mul, zero_add, hvu2]; field_simp [hl2.ne']; ring⟩
        have := hfermat_ge (1, lamStar.2 * (v u).1) (fun _ ↦ zero_le_one) fun u' hu' ↦ by
          rw [huniq u' hu', one_mul, hvu2]; field_simp [hl2.ne']; ring_nf; exact le_rfl
        linarith
      · obtain ⟨β, hβ0, hβeq⟩ := P005.exists_nonneg_sum_eq_neg (s := {()}) (by simp)
          (fun _ ↦ v u) lamStar (fun _ _ ↦ hlu) (fun _ _ _ _ _ ↦ rfl) g fun d hd ↦
            hfermat_ge d (fun h0 ↦ absurd h0 hl1.ne') fun u' hu' ↦ by
              rw [huniq u' hu']; exact hd () (by simp)
        simp only [Finset.sum_singleton, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          Prod.fst_neg, Prod.snd_neg] at hβeq
        refine ⟨u, β (), hβ0 (), Or.inr hu, by linarith [hβeq.1], by linarith [hβeq.2], ?_⟩
        rw [show g.1 + β () * (v u).1 = 0 by linarith [hβeq.1],
          show g.2 + β () * (v u).2 = 0 by linarith [hβeq.2]]; ring
    · push Not at hne
      have hg2 : g.2 = 0 := le_antisymm
        (by simpa using hfermat_ge (0, 1) (fun _ ↦ le_rfl) fun u hu ↦ absurd hu (hne u))
        (by have := hfermat_ge (0, -1) (fun _ ↦ le_rfl) fun u hu ↦ absurd hu (hne u); linarith)
      have hg1 : g.1 ≤ 0 := by
        simpa using hfermat_ge (1, 0) (fun _ ↦ zero_le_one) fun u hu ↦ absurd hu (hne u)
      have hlg1 : lamStar.1 * g.1 = 0 := by
        rcases hstar.1.eq_or_lt with h0 | hpos1
        · simp [← h0]
        · have := hfermat_ge (-1, 0) (fun h0 ↦ absurd h0 hpos1.ne') fun u hu ↦ absurd hu (hne u)
          rw [le_antisymm hg1 (by linarith), mul_zero]
      exact ⟨0, 0, le_rfl, Or.inl rfl, by simpa using hg1, by simpa using hg2, by simp [hg2, hlg1]⟩
  have hmass : ∑ i, w i + β = 1 := by
    have hsum1 : ∑ i, w i + (lamStar.1 * g.1 + lamStar.2 * g.2) = 1 := by
      simp only [g, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hterm (i : Fin n) : w i + (lamStar.1 * (w i * (v (z i)).1) +
          lamStar.2 * (w i * (v (z i)).2)) = (n : ℝ)⁻¹ := by
        have : w i * h (z i) = (n : ℝ)⁻¹ := div_mul_cancel₀ _ (hpos i).ne'
        simp only [h, v] at this ⊢; linarith
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hn0.ne']
    have hβl : β * (lamStar.1 * (v u).1 + lamStar.2 * (v u).2) = -β := by
      rcases hβu with rfl | hu
      · simp
      · have : lamStar.1 * (v u).1 + lamStar.2 * (v u).2 = -1 := by
          simp only [h, v] at hu ⊢; linarith
        rw [this]; ring
    linarith
  set Q : Measure ℝ := (∑ i, ENNReal.ofReal (w i) • Measure.dirac (z i)) +
    ENNReal.ofReal β • Measure.dirac u
  have hQprob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hw0 i).le,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ ↦ (hw0 i).le) hβ0, hmass, ENNReal.ofReal_one]⟩
  have hQmom : Q ∈ momentLaws γ D := by
    refine ⟨hQprob, ?_⟩
    simp only [Q, lintegral_add_measure, lintegral_finsetSum_measure, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul]
    simp_rw [← ENNReal.ofReal_mul (hw0 _).le, ← ENNReal.ofReal_mul hβ0]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hw0 i).le (by positivity),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw0 i).le (by positivity))
        (mul_nonneg hβ0 (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [g, v] at hQ2
    have h1 : ∑ i, w i * -(D - |z i| ^ (1 + γ)) =
        (∑ i, w i * |z i| ^ (1 + γ)) - (∑ i, w i) * D := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    nlinarith
  have hQmean : μ ≤ Q[id] := by
    rw [show Q = _ from rfl, integral_add_measure (integrable_finsetSum_measure.2 fun i _ ↦
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_finsetSum_measure fun i _ ↦ (integrable_dirac (by simp)).smul_measure
        ENNReal.ofReal_ne_top]
    simp only [integral_smul_measure, integral_dirac, id, ENNReal.toReal_ofReal (hw0 _).le,
      ENNReal.toReal_ofReal hβ0, smul_eq_mul]
    simp only [g, v] at hQ1
    have h1 : ∑ i, w i * -(z i - μ) = (∑ i, w i) * μ - ∑ i, w i * z i := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ i, w i) * μ + β * μ = μ := by linear_combination μ * hmass
    linarith
  set f : ℝ → ℝ≥0 := fun y ↦ (h y)⁻¹.toNNReal
  have hf_meas : Measurable f := by simp only [f, h]; fun_prop
  have hf_ae : ∀ᵐ y ∂Phat, f y ≠ 0 := by
    rw [ae_iff]
    have hm : MeasurableSet {y : ℝ | f y = 0} := (measurableSet_singleton 0).preimage hf_meas
    simp only [Phat, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, mul_eq_zero]
    right; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [show {a : ℝ | ¬f a ≠ 0} = {y : ℝ | f y = 0} by ext; simp, Measure.dirac_apply' _ hm]
    have : f (z i) ≠ 0 := by
      simp only [f, ne_eq, Real.toNNReal_eq_zero, not_le]; exact inv_pos.2 (hpos i)
    simp [this]
  have hwd : Phat.withDensity (fun y ↦ (f y : ℝ≥0∞)) ≤ Q := by
    refine le_trans (le_of_eq ?_) (Measure.le_add_right le_rfl)
    refine Measure.ext fun s hs ↦ ?_
    rw [withDensity_apply _ hs, ← lintegral_indicator hs,
      show Phat = (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (z i) from rfl,
      lintegral_smul_measure, lintegral_finsetSum_measure]
    simp only [lintegral_dirac, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.dirac_apply' _ hs]
    by_cases hzi : z i ∈ s
    · rw [Set.indicator_of_mem hzi, Set.indicator_of_mem hzi, Pi.one_apply, mul_one]
      change (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (h (z i))⁻¹ = ENNReal.ofReal ((n : ℝ)⁻¹ / h (z i))
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hn0,
        ← ENNReal.ofReal_mul (inv_nonneg.2 hn0.le), div_eq_mul_inv]
    · simp [Set.indicator_of_notMem hzi]
  have hkl := klDiv_le_ofReal_integral_neg_log_of_withDensity_le hf_meas hf_ae hwd
    ((integrable_finsetSum_measure.2 fun i _ ↦ integrable_dirac (by simp)).smul_measure
      (ENNReal.inv_ne_top.2 (by exact_mod_cast (show n ≠ 0 by omega))))
  have hint_eq : ∫ y, -Real.log (f y : ℝ) ∂Phat = (n : ℝ)⁻¹ * Real.log (M lamStar) := by
    rw [show Phat = (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (z i) from rfl, integral_smul_measure,
      integral_finsetSum_measure fun i _ ↦ integrable_dirac (by simp)]
    simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
    rw [show M lamStar = ∏ i, h (z i) from rfl, Real.log_prod fun i _ ↦ (hpos i).ne']
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
      simp [f, Real.coe_toNNReal _ (inv_nonneg.2 (hpos i).le)])
  exact ⟨Q, hQmom, hQmean, hint_eq ▸ hkl⟩

end EmpiricalDuality

section UpperDeviation

variable {γ D : ℝ}

open scoped Classical in
private lemma ofReal_exp_le_lintegral_momentBet {γ D m : ℝ} (hγ : 0 < γ) (hD : 0 < D)
    (hm : m < D ^ (1 / (1 + γ))) {n : ℕ} (hn : 1 ≤ n) {y : ℕ → ℝ} {x : ℝ}
    (hy : ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1)) ≤
      (n : ℝ≥0∞) * LMLExplore.Bandits.dInf (momentLaws γ D)
        ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (y l)) m)
    {Λ : Set (ℝ × ℝ)} (hΛ : Λ = {lam : ℝ × ℝ | 0 ≤ lam.1 ∧ 0 ≤ lam.2 ∧
      ∀ z : ℝ, 0 ≤ 1 - lam.1 * (z - m) - lam.2 * (D - |z| ^ (1 + γ))}) :
    ENNReal.ofReal (Real.exp x) ≤ ∫⁻ lam, ∏ i : Fin n,
        (if lam ∈ Λ
          then ENNReal.ofReal (1 - lam.1 * (y i - m) - lam.2 * (D - |y i| ^ (1 + γ))) else 1)
      ∂((volume Λ)⁻¹ • volume.restrict Λ) := by
  subst hΛ
  set h : ℝ × ℝ → ℝ → ℝ := fun lam z ↦ 1 - lam.1 * (z - m) - lam.2 * (D - |z| ^ (1 + γ))
  set Λ : Set (ℝ × ℝ) := {lam | 0 ≤ lam.1 ∧ 0 ≤ lam.2 ∧ ∀ z : ℝ, 0 ≤ h lam z}
  set π : Measure (ℝ × ℝ) := (volume Λ)⁻¹ • volume.restrict Λ
  obtain ⟨hcpt, hconv, h0mem, hint⟩ := momentDualSet_compact_convex_interior hγ hD hm
  rw [← Fin.sum_univ_eq_sum_range (fun l ↦ Measure.dirac (y l)) n] at hy
  obtain ⟨lamStar, hstar, hmax, hdual⟩ :=
    dInf_momentLaws_empirical_le_dual hγ hD hm hn fun i : Fin n ↦ y i
  set M : ℝ × ℝ → ℝ := fun lam ↦ ∏ i : Fin n, h lam (y i)
  have hmix : M lamStar / (Real.exp 1 * ((n : ℝ) + 1) ^ 2) ≤ ∫ lam, M lam ∂π := by
    set θ : ℝ := 1 / ((n : ℝ) + 1)
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    set S := AffineMap.homothety lamStar θ '' Λ
    have hSsub : S ⊆ Λ := by
      rintro _ ⟨lam', hlam', rfl⟩
      have : AffineMap.homothety lamStar θ lam' = (1 - θ) • lamStar + θ • lam' := by
        rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]; abel
      exact this ▸ hconv hstar hlam' (by linarith) hθ0 (by ring)
    have hMS : ∀ lam ∈ S, (1 - θ) ^ n * M lamStar ≤ M lam := by
      rintro _ ⟨lam', hlam', rfl⟩
      rw [show M _ = _ from rfl, show M lamStar = _ from rfl, ← Fin.prod_const,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀
        (fun i _ ↦ mul_nonneg (by linarith) (hstar.2.2 (y i))) fun i _ ↦ ?_
      have haff : h (AffineMap.homothety lamStar θ lam') (y i) =
          (1 - θ) * h lamStar (y i) + θ * h lam' (y i) := by
        simp only [h, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, Prod.fst_add,
          Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
      rw [haff]; nlinarith [hlam'.2.2 (y i)]
    have hSc : IsCompact S := hcpt.image (AffineMap.homothety_continuous lamStar θ)
    have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
      Measure.prod.instIsAddHaarMeasure _ _
    have hSvol : volume S = ENNReal.ofReal (θ ^ 2) * volume Λ := by
      rw [Measure.addHaar_image_homothety]; simp [abs_of_nonneg hθ0]
    have hintΛ : IntegrableOn M Λ volume :=
      (show Continuous M by simp only [M, h]; fun_prop).continuousOn.integrableOn_compact hcpt
    have hS_le : (1 - θ) ^ n * M lamStar * volume.real S ≤ ∫ lam in Λ, M lam :=
      (show (1 - θ) ^ n * M lamStar * volume.real S ≤ ∫ lam in S, M lam by
          rw [mul_comm, ← smul_eq_mul]
          exact setIntegral_ge_of_const_le hSc.isClosed.measurableSet hSc.measure_lt_top.ne hMS
            (hintΛ.mono_set hSsub)).trans
        (setIntegral_mono_set hintΛ ((ae_restrict_iff' hcpt.isClosed.measurableSet).2
          (ae_of_all _ fun lam hlam ↦ Finset.prod_nonneg fun i _ ↦ hlam.2.2 (y i)))
          (ae_of_all _ hSsub))
    rw [show π = _ from rfl, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
    have hΛr : 0 < volume.real Λ :=
      ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hint).ne'
        hcpt.measure_lt_top.ne
    have hSr : volume.real S = θ ^ 2 * volume.real Λ := by
      rw [measureReal_def, hSvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl
    rw [hSr] at hS_le
    have hkey : (1 - θ) ^ n * M lamStar * θ ^ 2 ≤ (volume.real Λ)⁻¹ * ∫ lam in Λ, M lam := by
      rw [inv_mul_eq_div, le_div_iff₀ hΛr]; linarith
    refine le_trans ?_ hkey
    have hM0 : 0 ≤ M lamStar := Finset.prod_nonneg fun i _ ↦ hstar.2.2 (y i)
    have he := P005.exp_neg_one_le_pow hn
    have hexp : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have hn1 : θ ^ 2 * ((n : ℝ) + 1) ^ 2 = 1 := by simp only [θ]; field_simp
    rw [div_le_iff₀ (by positivity)]
    calc M lamStar = M lamStar * (Real.exp (-1) * Real.exp 1) * (θ ^ 2 * ((n : ℝ) + 1) ^ 2) := by
          rw [hexp, hn1]; ring
      _ ≤ M lamStar * ((1 - θ) ^ n * Real.exp 1) * (θ ^ 2 * ((n : ℝ) + 1) ^ 2) := by gcongr
      _ = _ := by ring
  have hM1 : 1 ≤ M lamStar := by
    have := isMaxOn_iff.1 hmax 0 h0mem; have : M 0 = 1 := by simp [M, h]
    linarith
  have hlog : x + 1 + 2 * Real.log ((n : ℝ) + 1) ≤ Real.log (M lamStar) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg hM1)).1 (hy.trans hdual)
  have hexp_le : Real.exp x ≤ M lamStar / (Real.exp 1 * ((n : ℝ) + 1) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp x * (Real.exp 1 * ((n : ℝ) + 1) ^ 2)
        = Real.exp (x + 1 + 2 * Real.log ((n : ℝ) + 1)) := by
          rw [Real.exp_add, Real.exp_add, mul_comm 2, Real.exp_mul, Real.exp_log (by positivity)]
          norm_cast; ring
      _ ≤ Real.exp (Real.log (M lamStar)) := Real.exp_le_exp.2 hlog
      _ = M lamStar := Real.exp_log (by linarith)
  calc ENNReal.ofReal (Real.exp x) ≤ ENNReal.ofReal (∫ lam, M lam ∂π) :=
        ENNReal.ofReal_le_ofReal (hexp_le.trans hmix)
    _ ≤ ‖∫ lam, M lam ∂π‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ∫⁻ lam, ‖M lam‖ₑ ∂π := eNorm_integral_le_lintegral_eNorm _
    _ ≤ _ := by
        refine lintegral_mono_ae (Measure.ae_smul_measure (ae_restrict_of_forall_mem
          hcpt.isClosed.measurableSet fun lam hlam ↦ ?_) _)
        simp only [M, h]
        rw [Real.eNorm_eq_ofReal (Finset.prod_nonneg fun (i : Fin n) _ ↦ hlam.2.2 (y i)),
          ENNReal.ofReal_prod_of_nonneg fun (i : Fin n) _ ↦ hlam.2.2 (y i)]
        exact le_of_eq (Finset.prod_congr rfl fun i _ ↦ (ite_eq_left hlam).symm)

private lemma measure_le_ofReal_exp_neg_of_mixture {Ω : Type*} [MeasurableSpace Ω]
    {P0 : Measure Ω} [IsProbabilityMeasure P0] {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, HasLaw (X n) Q P0) (hind : iIndepFun X P0)
    (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] (e : ℝ × ℝ → ℝ → ℝ≥0∞)
    (hem : Measurable (Function.uncurry e)) (heQ : ∀ lam, ∫⁻ y, e lam y ∂Q ≤ 1) {x : ℝ}
    {E : Set Ω} (hE : ∀ ω ∈ E, ∃ n : ℕ, ENNReal.ofReal (Real.exp x) ≤
      ∫⁻ lam, ∏ i : Fin n, e lam (X i ω) ∂π) : P0 E ≤ ENNReal.ofReal (Real.exp (-x)) := by
  have hevar (lam : ℝ × ℝ) : IsEVar (e lam) {Q} :=
    ⟨hem.comp (measurable_const.prodMk measurable_id),
      fun P hP ↦ Set.mem_singleton_iff.1 hP ▸ heQ lam⟩
  set Pinf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Q
  have hY : HasLaw (fun ω i ↦ X i ω) Pinf P0 :=
    hind.hasLaw_infinitePi hX (aemeasurable_pi_iff.2 fun i ↦ (hX i).aemeasurable)
  have hW (lam : ℝ × ℝ) : IsTestSupermartingale (fun n y ↦ ∏ i : Fin n, e lam (y i))
      Filtration.piLT {Pinf} :=
    ((hevar lam).isTestSupermartingale_prod_piLT (fun _ h ↦ h ▸ inferInstance)).anti_set
      (Set.singleton_subset_iff.2 (infinitePi_mem_iidNull rfl))
  have hM : IsTestSupermartingale (fun n y ↦ ∫⁻ lam, ∏ i : Fin n, e lam (y i) ∂π)
      Filtration.piLT {Pinf} :=
    isTestSupermartingale_lintegral (fun _ h ↦ h ▸ inferInstance) (fun n ↦
      Finset.measurable_prod _ fun i _ ↦ hem.comp (measurable_fst.prodMk
        ((Filtration.measurable_piLT_apply i.isLt).comp measurable_snd))) hW
  have hville :=
    hM.measure_exists_inv_le_le (Set.mem_singleton Pinf) (ENNReal.ofReal (Real.exp (-x)))
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg] at hville
  set A : Set (ℕ → ℝ) :=
    {y | ∃ n, ENNReal.ofReal (Real.exp x) ≤ ∫⁻ lam, ∏ i : Fin n, e lam (y i) ∂π}
  have hAm : MeasurableSet A := by
    rw [show A = ⋃ n, {y | ENNReal.ofReal (Real.exp x) ≤
      ∫⁻ lam, ∏ i : Fin n, e lam (y i) ∂π} by ext; simp [A]]
    exact MeasurableSet.iUnion fun n ↦ measurableSet_le measurable_const (hM.measurable n)
  calc P0 E ≤ P0 ((fun ω i ↦ X i ω) ⁻¹' A) := measure_mono hE
    _ = Pinf A := by rw [← hY.map_eq, Measure.map_apply_of_aemeasurable hY.aemeasurable hAm]
    _ ≤ _ := hville

open scoped Classical in
/-- **Anytime upper deviation for heavy tails** [AJK21, Proposition 5]: for
`Q ∈ momentLaws γ D` with `m(Q) < D^{1/(1+γ)}`, an i.i.d. sequence `X` of law `Q` and `x ∈ ℝ`,
`P₀(∃ n ≥ 1, n 𝒦(P̂_n, m(Q)) ≥ x + 1 + 2 log (n + 1)) ≤ e^{-x}`. -/
lemma momentLaws_upper_deviation (hγ : 0 < γ) (hD : 0 < D) {Ω : Type*} [MeasurableSpace Ω]
    {P0 : Measure Ω} [IsProbabilityMeasure P0] {Q : Measure ℝ} (hQ : Q ∈ momentLaws γ D)
    (hQm : Q[id] < D ^ (1 / (1 + γ))) {X : ℕ → Ω → ℝ} (hX : ∀ n, HasLaw (X n) Q P0)
    (hind : iIndepFun X P0) {x : ℝ} :
    P0 {ω | ∃ n : ℕ, 1 ≤ n ∧ ENNReal.ofReal (x + 1 + 2 * Real.log ((n : ℝ) + 1)) ≤
        (n : ℝ≥0∞) * LMLExplore.Bandits.dInf (momentLaws γ D)
          ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ range n, Measure.dirac (X l ω)) Q[id]} ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  have := hQ.1
  set Λ : Set (ℝ × ℝ) := {lam : ℝ × ℝ | 0 ≤ lam.1 ∧ 0 ≤ lam.2 ∧
    ∀ z : ℝ, 0 ≤ 1 - lam.1 * (z - Q[id]) - lam.2 * (D - |z| ^ (1 + γ))}
  obtain ⟨hcpt, -, -, hint⟩ := momentDualSet_compact_convex_interior hγ hD hQm
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hπprob : IsProbabilityMeasure ((volume Λ)⁻¹ • volume.restrict Λ) := ⟨by
    simp only [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Measure.measure_pos_of_nonempty_interior volume hint).ne'
      hcpt.measure_lt_top.ne⟩
  let e : ℝ × ℝ → ℝ → ℝ≥0∞ := fun lam y ↦ if lam ∈ Λ then
    ENNReal.ofReal (1 - lam.1 * (y - Q[id]) - lam.2 * (D - |y| ^ (1 + γ))) else 1
  have hem : Measurable (Function.uncurry e) :=
    Measurable.ite (hcpt.isClosed.measurableSet.preimage measurable_fst)
      (show Continuous fun q : (ℝ × ℝ) × ℝ ↦
        1 - q.1.1 * (q.2 - Q[id]) - q.1.2 * (D - |q.2| ^ (1 + γ)) by
          fun_prop).measurable.ennreal_ofReal measurable_const
  have heQ (lam : ℝ × ℝ) : ∫⁻ y, e lam y ∂Q ≤ 1 := by
    simp only [e]; split_ifs with hlam
    · obtain ⟨hhi, hhle⟩ := integral_momentIntegrand_le_one hγ hD hQ le_rfl hlam.1 hlam.2.1
      rw [← ofReal_integral_eq_lintegral_ofReal hhi (ae_of_all _ fun y ↦ hlam.2.2 y)]
      exact ENNReal.ofReal_le_one.2 hhle
    · simp
  exact measure_le_ofReal_exp_neg_of_mixture hX hind ((volume Λ)⁻¹ • volume.restrict Λ) e hem heQ
    fun ω ⟨n, hn, hxn⟩ ↦ ⟨n, by
      convert ofReal_exp_le_lintegral_momentBet (Λ := Λ) hγ hD hQm hn hxn rfl⟩

end UpperDeviation

end Incognita.P019
