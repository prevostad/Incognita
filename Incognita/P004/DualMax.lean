/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.DualIdentity

/-! # P004, Lemma `lem:optimizer`(a): the dual function attains its maximum `𝒦_inf(P, μ)`

For `P ∈ 𝒮`, `m(P) < μ < 1` and `λ_max = 1/(1 - μ)`, the dual function
`L(λ) = E_P log (1 - λ (X - μ))` (`dualObjective P μ`, in `EReal`, the positive part minus the
negative part of the logarithm) on `[0, λ_max]`:

* `concaveOn_dualObjective`: the two-point concavity inequality, from the supergradient inequality
  `dualObjective_le_tangent` at the convex combination (and directly when it is `λ_max`);
* `continuousWithinAt_dualObjective_of_lt`: continuity at `λ < λ_max`, where `L` is the Bochner
  integral `φ(λ)`, continuous by dominated convergence (`continuousOn_integral_log`);
* `continuousWithinAt_dualObjective_right`: continuity at `λ_max`, where `L(λ_max)` may be `-∞`:
  each part of the logarithm is nondecreasing in `λ` and converges pointwise as `λ ↑ λ_max`, so
  Fatou's lemma with the pointwise upper bound (`tendsto_lintegral_of_le_of_tendsto`) gives the
  convergence of both integrals (Step 2 of the paper's proof uses monotone convergence);
* `Incognita.P004.dual_max` ([INC-P004, Lemma `lem:optimizer`(a)]): with these, `L` attains its
  maximum on the compact `[0, λ_max]`, and at a maximiser the identity of `dual_log_integrable`
  (proved at the maximiser) gives `max L = 𝒦_inf(P, μ)`; it is positive since `L(λ) > 0` for a
  small `λ > 0` (`exists_integral_sub_div_neg`), and finite.
-/

@[expose] public section

open MeasureTheory Filter Topology Set LMLExplore.Bandits

open scoped ENNReal

namespace Incognita.P004

open Incognita.StochasticBandits

variable {P : Measure ℝ} {μ : ℝ}

/-- Fatou's lemma with a pointwise upper bound: if eventually along `l` the functions `f λ` are at
most `F` almost everywhere, and `f λ → F` almost everywhere, then `∫⁻ f λ → ∫⁻ F` (no integrable
bound is needed; the limit may be `∞`). -/
lemma tendsto_lintegral_of_le_of_tendsto {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated]
    {f : ℝ → ℝ → ℝ≥0∞} {F : ℝ → ℝ≥0∞} (hfm : ∀ lam, Measurable (f lam))
    (hle : ∀ᶠ lam in l, ∀ᵐ x ∂P, f lam x ≤ F x)
    (hlim : ∀ᵐ x ∂P, Tendsto (fun lam ↦ f lam x) l (𝓝 (F x))) :
    Tendsto (fun lam ↦ ∫⁻ x, f lam x ∂P) l (𝓝 (∫⁻ x, F x ∂P)) := by
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · calc ∫⁻ x, F x ∂P = ∫⁻ x, liminf (fun lam ↦ f lam x) l ∂P :=
          lintegral_congr_ae (hlim.mono fun x hx ↦ hx.liminf_eq.symm)
      _ ≤ liminf (fun lam ↦ ∫⁻ x, f lam x ∂P) l := lintegral_liminf_le hfm
  · exact limsup_le_of_le (h := hle.mono fun lam h ↦ lintegral_mono_ae h)

/-- The positive part of `log (1 - λ (x - μ))` is nondecreasing in `λ ∈ [0, λ']` for `x ≤ 1` and
`λ' (1 - μ) ≤ 1`: it grows where `x ≤ μ` and vanishes where `x > μ`. -/
lemma ofReal_log_le_of_le {lam lam' x : ℝ} (hl0 : 0 ≤ lam) (hll : lam ≤ lam')
    (hl1 : lam' * (1 - μ) ≤ 1) (hx : x ≤ 1) :
    ENNReal.ofReal (Real.log (1 - lam * (x - μ))) ≤
      ENNReal.ofReal (Real.log (1 - lam' * (x - μ))) := by
  rcases le_or_gt (x - μ) 0 with hz | hz
  · exact ENNReal.ofReal_le_ofReal (Real.log_le_log (by nlinarith) (by nlinarith))
  · have h1 := mul_le_mul_of_nonneg_right hll hz.le
    have h2 := mul_le_mul_of_nonneg_left (show x - μ ≤ 1 - μ by linarith) (hl0.trans hll)
    rw [ENNReal.ofReal_eq_zero.mpr (Real.log_nonpos (by linarith) (by nlinarith))]
    exact zero_le

/-- The negative part of `log (1 - λ (x - μ))` (`∞` where the argument is `≤ 0`) is
nondecreasing in `λ ≥ 0`. -/
lemma negLog_le_of_le {lam lam' x : ℝ} (hl0 : 0 ≤ lam) (hll : lam ≤ lam') :
    (if 1 - lam * (x - μ) ≤ 0 then ∞ else ENNReal.ofReal (-Real.log (1 - lam * (x - μ)))) ≤
      (if 1 - lam' * (x - μ) ≤ 0 then ∞ else
        ENNReal.ofReal (-Real.log (1 - lam' * (x - μ)))) := by
  split_ifs with h h' h'
  · exact le_rfl
  · exfalso
    rcases le_or_gt (x - μ) 0 with hz | hz
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right hll hz.le]
  · exact le_top
  · rcases le_or_gt (x - μ) 0 with hz | hz
    · rw [ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (Real.log_nonneg (by nlinarith)))]
      exact zero_le
    · refine ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log (not_le.mp h') ?_))
      nlinarith [mul_le_mul_of_nonneg_right hll hz.le]

/-- The positive part of the logarithm converges pointwise as `λ ↑ λ_max` (for `x ≤ 1`): by
continuity where `1 - λ_max (x - μ) > 0`, and it is `0` near `λ_max` at `x = 1`. -/
lemma tendsto_ofReal_log_left (hμ : μ < 1) {x : ℝ} (hx : x ≤ 1) :
    Tendsto (fun lam ↦ ENNReal.ofReal (Real.log (1 - lam * (x - μ))))
      (𝓝[Ico 0 (1 / (1 - μ))] (1 / (1 - μ)))
      (𝓝 (ENNReal.ofReal (Real.log (1 - 1 / (1 - μ) * (x - μ))))) := by
  have h1μ : 0 < 1 - μ := by linarith
  have hb1 : 1 / (1 - μ) * (1 - μ) = 1 := one_div_mul_cancel h1μ.ne'
  have hy0 : 0 ≤ 1 - 1 / (1 - μ) * (x - μ) := by
    have := one_sub_mul_le_one_sub_mul_sub (μ := μ) (by positivity : (0 : ℝ) ≤ 1 / (1 - μ)) hx
    linarith
  rcases hy0.lt_or_eq with hy | hy
  · have hc : ContinuousAt (fun lam : ℝ ↦ Real.log (1 - lam * (x - μ))) (1 / (1 - μ)) :=
      (by fun_prop : Continuous fun lam : ℝ ↦ 1 - lam * (x - μ)).continuousAt.log hy.ne'
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hc.tendsto).mono_left nhdsWithin_le_nhds
  · rw [← hy, Real.log_zero, ENNReal.ofReal_zero]
    have hz : 0 < x - μ := by
      by_contra h
      have : 1 / (1 - μ) * (x - μ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
      linarith
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun lam hl ↦ ?_)
    have hpos := BatchedBandits.one_sub_mul_sub_pos hl.1 ((lt_div_iff₀ h1μ).mp hl.2) hx
    have : 0 ≤ lam * (x - μ) := mul_nonneg hl.1 hz.le
    exact (ENNReal.ofReal_eq_zero.mpr (Real.log_nonpos hpos.le (by linarith))).symm

/-- The negative part of the logarithm (`∞` where the argument is `≤ 0`) converges pointwise as
`λ ↑ λ_max` (for `x ≤ 1`): by continuity where `1 - λ_max (x - μ) > 0`, and to `∞` at `x = 1`,
since `log t → -∞` as `t ↓ 0`. -/
lemma tendsto_negLog_left (hμ : μ < 1) {x : ℝ} (hx : x ≤ 1) :
    Tendsto (fun lam ↦ if 1 - lam * (x - μ) ≤ 0 then ∞ else
        ENNReal.ofReal (-Real.log (1 - lam * (x - μ))))
      (𝓝[Ico 0 (1 / (1 - μ))] (1 / (1 - μ)))
      (𝓝 (if 1 - 1 / (1 - μ) * (x - μ) ≤ 0 then ∞ else
        ENNReal.ofReal (-Real.log (1 - 1 / (1 - μ) * (x - μ))))) := by
  have h1μ : 0 < 1 - μ := by linarith
  have hy0 : 0 ≤ 1 - 1 / (1 - μ) * (x - μ) := by
    have := one_sub_mul_le_one_sub_mul_sub (μ := μ) (by positivity : (0 : ℝ) ≤ 1 / (1 - μ)) hx
    have hb1 : 1 / (1 - μ) * (1 - μ) = 1 := one_div_mul_cancel h1μ.ne'
    linarith
  have hev : (fun lam ↦ ENNReal.ofReal (-Real.log (1 - lam * (x - μ)))) =ᶠ[𝓝[Ico 0 (1 / (1 - μ))]
      (1 / (1 - μ))] (fun lam ↦ if 1 - lam * (x - μ) ≤ 0 then ∞ else
        ENNReal.ofReal (-Real.log (1 - lam * (x - μ)))) :=
    eventually_nhdsWithin_of_forall fun lam hl ↦ by
      simp [not_le.mpr
        (BatchedBandits.one_sub_mul_sub_pos hl.1 ((lt_div_iff₀ h1μ).mp hl.2) hx)]
  refine Tendsto.congr' hev ?_
  have hcont : Continuous fun lam : ℝ ↦ 1 - lam * (x - μ) := by fun_prop
  rcases hy0.lt_or_eq with hy | hy
  · simp only [not_le.mpr hy, ↓reduceIte]
    exact ((ENNReal.continuous_ofReal.tendsto _).comp
      (hcont.continuousAt.log hy.ne').neg.tendsto).mono_left nhdsWithin_le_nhds
  · simp only [hy.ge, ↓reduceIte]
    have h0 : Tendsto (fun lam ↦ 1 - lam * (x - μ)) (𝓝[Ico 0 (1 / (1 - μ))] (1 / (1 - μ)))
        (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun lam hl ↦
        BatchedBandits.one_sub_mul_sub_pos hl.1 ((lt_div_iff₀ h1μ).mp hl.2) hx⟩
      have := (hcont.tendsto (1 / (1 - μ))).mono_left
        (nhdsWithin_le_nhds (s := Ico 0 (1 / (1 - μ))))
      rwa [← hy] at this
    exact ENNReal.tendsto_ofReal_atTop.comp
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h0))

/-- `φ(λ) = E_P log (1 - λ (X - μ))` is continuous on `[0, b]` for `P ∈ 𝒮`, `μ < 1` and
`b (1 - μ) < 1`, by dominated convergence (the bound `|log (1 - b (1 - μ))| + b |x - μ|`). -/
lemma continuousOn_integral_log (hP : P ∈ semiBoundedLaws) (hμ : μ < 1) {b : ℝ}
    (hb : b * (1 - μ) < 1) :
    ContinuousOn (fun lam ↦ ∫ x, Real.log (1 - lam * (x - μ)) ∂P) (Icc 0 b) := by
  have := hP.1
  have hc : 0 < 1 - b * (1 - μ) := by linarith
  have hcl : ∀ lam ∈ Icc 0 b, ∀ x, x ≤ 1 → 1 - b * (1 - μ) ≤ 1 - lam * (x - μ) := by
    intro lam hl x hx
    nlinarith [hl.1, hl.2]
  refine continuousOn_of_dominated
    (bound := fun x ↦ |Real.log (1 - b * (1 - μ))| + b * |x - μ|)
    (fun lam _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) (fun lam hl ↦ ?_)
    ((integrable_const _).add ((integrable_abs_sub hP μ).const_mul b)) ?_
  · filter_upwards [hP.2.1] with x hx
    have hy := hcl lam hl x hx
    have hy0 : 0 < 1 - lam * (x - μ) := hc.trans_le hy
    rw [Real.norm_eq_abs, abs_le]
    have h3 : lam * |x - μ| ≤ b * |x - μ| := mul_le_mul_of_nonneg_right hl.2 (abs_nonneg _)
    have h3' : 0 ≤ lam * |x - μ| := mul_nonneg hl.1 (abs_nonneg _)
    constructor
    · have h1 := Real.log_le_log hc hy
      have h2 := neg_abs_le (Real.log (1 - b * (1 - μ)))
      linarith
    · have h1 := Real.log_le_sub_one_of_pos hy0
      have h2 : -(lam * (x - μ)) ≤ lam * |x - μ| := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) hl.1
      have h4 := abs_nonneg (Real.log (1 - b * (1 - μ)))
      linarith
  · filter_upwards [hP.2.1] with x hx
    refine ContinuousOn.log (by fun_prop) fun lam hl ↦ ?_
    exact (hc.trans_le (hcl lam hl x hx)).ne'

/-- Continuity of the dual function at `λ < λ_max`, within `[0, λ_max]`: there `L = φ`, and `φ` is
continuous on `[0, b]` for `b < λ_max` (`continuousOn_integral_log`). -/
lemma continuousWithinAt_dualObjective_of_lt (hP : P ∈ semiBoundedLaws) (hμ : μ < 1) {lam : ℝ}
    (hl0 : 0 ≤ lam) (hlt : lam < 1 / (1 - μ)) :
    ContinuousWithinAt (dualObjective P μ) (Icc 0 (1 / (1 - μ))) lam := by
  have h1μ : 0 < 1 - μ := by linarith
  set b := (lam + 1 / (1 - μ)) / 2 with hb
  have hlb : lam < b := by rw [hb]; linarith
  have hbb : b < 1 / (1 - μ) := by rw [hb]; linarith
  have hb1 : b * (1 - μ) < 1 := (lt_div_iff₀ h1μ).mp hbb
  have hφ : ContinuousWithinAt (fun l ↦ ((∫ x, Real.log (1 - l * (x - μ)) ∂P : ℝ) : EReal))
      (Icc 0 b) lam :=
    continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt
      (continuousOn_integral_log hP hμ hb1 lam ⟨hl0, hlb.le⟩)
  have heq : ∀ l ∈ Icc 0 b, dualObjective P μ l =
      ((∫ x, Real.log (1 - l * (x - μ)) ∂P : ℝ) : EReal) := fun l hl ↦ by
    have hl1 : l * (1 - μ) < 1 := (mul_le_mul_of_nonneg_right hl.2 h1μ.le).trans_lt hb1
    exact dualObjective_eq_integral
      (hP.2.1.mono fun x hx ↦ BatchedBandits.one_sub_mul_sub_pos hl.1 hl1 hx)
      (integrable_log_one_sub_mul hP hl.1 hl1)
  refine (hφ.congr heq (heq lam ⟨hl0, hlb.le⟩)).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hlb, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩

/-- The positive part of the logarithm has a finite integral on `[0, λ_max]`: it is at most
`λ |x - μ|` (`log y ≤ y - 1`, and `log 0 = 0`). -/
lemma lintegral_ofReal_log_lt_top (hP : P ∈ semiBoundedLaws) (hμ : μ < 1) {lam : ℝ}
    (hl : lam ∈ Icc 0 (1 / (1 - μ))) :
    ∫⁻ x, ENNReal.ofReal (Real.log (1 - lam * (x - μ))) ∂P < ⊤ := by
  have h1μ : 0 < 1 - μ := by linarith
  refine (lintegral_mono_ae ?_).trans_lt
    ((integrable_abs_sub hP μ).const_mul lam).lintegral_lt_top
  filter_upwards [hP.2.1] with x hx
  have hm : lam * (1 - μ) ≤ 1 := (le_div_iff₀ h1μ).mp hl.2
  have hy := one_sub_mul_le_one_sub_mul_sub (μ := μ) hl.1 hx
  refine ENNReal.ofReal_le_ofReal ?_
  rcases (show 0 ≤ 1 - lam * (x - μ) by linarith).lt_or_eq with h | h
  · have h1 := Real.log_le_sub_one_of_pos h
    have h2 : -(lam * (x - μ)) ≤ lam * |x - μ| := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) hl.1
    linarith
  · rw [← h, Real.log_zero]
    exact mul_nonneg hl.1 (abs_nonneg _)

/-- Continuity of the dual function at `λ_max = 1/(1 - μ)`, within `[0, λ_max]`, as a map into
`EReal` (its value there may be `-∞`): both parts of the logarithm are nondecreasing in `λ` and
converge pointwise (`tendsto_ofReal_log_left`, `tendsto_negLog_left`), so their integrals converge
(`tendsto_lintegral_of_le_of_tendsto`), and the positive part is finite. -/
lemma continuousWithinAt_dualObjective_right (hP : P ∈ semiBoundedLaws) (hμ : μ < 1) :
    ContinuousWithinAt (dualObjective P μ) (Icc 0 (1 / (1 - μ))) (1 / (1 - μ)) := by
  have h1μ : 0 < 1 - μ := by linarith
  have hb0 : 0 < 1 / (1 - μ) := by positivity
  have hb1 : 1 / (1 - μ) * (1 - μ) ≤ 1 := (one_div_mul_cancel h1μ.ne').le
  have := right_nhdsWithin_Ico_neBot hb0
  rw [← insert_right_Ico hb0.le, continuousWithinAt_insert_self]
  have hA := tendsto_lintegral_of_le_of_tendsto (P := P)
    (l := 𝓝[Ico 0 (1 / (1 - μ))] (1 / (1 - μ)))
    (f := fun lam x ↦ ENNReal.ofReal (Real.log (1 - lam * (x - μ))))
    (fun lam ↦ by fun_prop)
    (eventually_nhdsWithin_of_forall fun lam hl ↦ hP.2.1.mono fun x hx ↦
      ofReal_log_le_of_le hl.1 hl.2.le hb1 hx)
    (hP.2.1.mono fun x hx ↦ tendsto_ofReal_log_left hμ hx)
  have hN := tendsto_lintegral_of_le_of_tendsto (P := P)
    (l := 𝓝[Ico 0 (1 / (1 - μ))] (1 / (1 - μ)))
    (f := fun lam x ↦ if 1 - lam * (x - μ) ≤ 0 then ∞ else
      ENNReal.ofReal (-Real.log (1 - lam * (x - μ))))
    (fun lam ↦ Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      measurable_const (by fun_prop))
    (eventually_nhdsWithin_of_forall fun lam hl ↦ Eventually.of_forall fun x ↦
      negLog_le_of_le hl.1 hl.2.le)
    (hP.2.1.mono fun x hx ↦ tendsto_negLog_left hμ hx)
  -- the positive part at `λ_max` is finite
  have hAfin := (lintegral_ofReal_log_lt_top hP hμ ⟨hb0.le, le_rfl⟩).ne
  have hsub := (EReal.continuousAt_add (p := (((∫⁻ x, ENNReal.ofReal
      (Real.log (1 - 1 / (1 - μ) * (x - μ))) ∂P : ℝ≥0∞) : EReal), -((∫⁻ x,
      (if 1 - 1 / (1 - μ) * (x - μ) ≤ 0 then ∞ else
        ENNReal.ofReal (-Real.log (1 - 1 / (1 - μ) * (x - μ)))) ∂P : ℝ≥0∞) : EReal)))
    (.inl fun h ↦ hAfin (EReal.coe_ennreal_eq_top_iff.mp h))
    (.inl (EReal.coe_ennreal_ne_bot _))).tendsto.comp
    (((continuous_coe_ennreal_ereal.tendsto _).comp hA).prodMk_nhds
      ((continuous_neg.tendsto _).comp ((continuous_coe_ennreal_ereal.tendsto _).comp hN)))
  have hL : dualObjective P μ = fun lam ↦
      ((∫⁻ x, ENNReal.ofReal (Real.log (1 - lam * (x - μ))) ∂P : ℝ≥0∞) : EReal) +
        -((∫⁻ x, (if 1 - lam * (x - μ) ≤ 0 then ∞ else
          ENNReal.ofReal (-Real.log (1 - lam * (x - μ)))) ∂P : ℝ≥0∞) : EReal) := by
    funext lam
    simp only [dualObjective, sub_eq_add_neg]
  rw [ContinuousWithinAt, hL]
  exact hsub

/-- The two-point concavity inequality of the dual function on `[0, λ_max]`, in `EReal`: at a
combination `λ < λ_max`, from the supergradient inequality `dualObjective_le_tangent` at `λ`; at
`λ = λ_max` the two points are `λ_max` (or one weight is `0`). -/
lemma concaveOn_dualObjective (hP : P ∈ semiBoundedLaws) (hμ : μ < 1) {lam₁ lam₂ t : ℝ}
    (h₁ : lam₁ ∈ Icc 0 (1 / (1 - μ))) (h₂ : lam₂ ∈ Icc 0 (1 / (1 - μ))) (ht : t ∈ Icc (0 : ℝ) 1) :
    (t : EReal) * dualObjective P μ lam₁ + ((1 - t : ℝ) : EReal) * dualObjective P μ lam₂ ≤
      dualObjective P μ (t * lam₁ + (1 - t) * lam₂) := by
  have h1μ : 0 < 1 - μ := by linarith
  have hb1 : 1 / (1 - μ) * (1 - μ) = 1 := one_div_mul_cancel h1μ.ne'
  have hm₁ : lam₁ * (1 - μ) ≤ 1 := (le_div_iff₀ h1μ).mp h₁.2
  have hm₂ : lam₂ * (1 - μ) ≤ 1 := (le_div_iff₀ h1μ).mp h₂.2
  set lam := t * lam₁ + (1 - t) * lam₂ with hlam
  have hl0 : 0 ≤ lam := by nlinarith [ht.1, ht.2, h₁.1, h₂.1]
  have hl1 : lam * (1 - μ) ≤ 1 := by nlinarith [ht.1, ht.2]
  rcases hl1.lt_or_eq with hlt | heq
  · have hT₁ := dualObjective_le_tangent hP hl0 hlt h₁.1 hm₁
    have hT₂ := dualObjective_le_tangent hP hl0 hlt h₂.1 hm₂
    rw [dualObjective_eq_integral
      (hP.2.1.mono fun x hx ↦ BatchedBandits.one_sub_mul_sub_pos hl0 hlt hx)
      (integrable_log_one_sub_mul hP hl0 hlt)]
    refine (add_le_add (mul_le_mul_of_nonneg_left hT₁ (EReal.coe_nonneg.mpr ht.1))
      (mul_le_mul_of_nonneg_left hT₂ (EReal.coe_nonneg.mpr (by linarith [ht.2])))).trans_eq ?_
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1
    rw [hlam]
    ring
  · rcases ht.1.lt_or_eq with ht0 | ht0
    · rcases ht.2.lt_or_eq with ht1 | ht1
      · -- both points are `λ_max`
        have he₁ : lam₁ = 1 / (1 - μ) := by
          refine le_antisymm h₁.2 ?_
          rw [div_le_iff₀ h1μ]
          nlinarith [mul_le_mul_of_nonneg_left hm₂ (by linarith : (0 : ℝ) ≤ 1 - t)]
        have he₂ : lam₂ = 1 / (1 - μ) := by
          refine le_antisymm h₂.2 ?_
          rw [div_le_iff₀ h1μ]
          nlinarith [mul_le_mul_of_nonneg_left hm₁ ht.1]
        have hlb : lam = 1 / (1 - μ) := by rw [hlam, he₁, he₂]; ring
        rw [hlb, he₁, he₂]
        -- `t y + (1 - t) y ≤ y` in `EReal`, `y ≠ ⊤`
        have hne : dualObjective P μ (1 / (1 - μ)) ≠ ⊤ := by
          have h0 := dualObjective_le_tangent hP le_rfl (by simp) (by positivity) hb1.le
          exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h0
        induction h : dualObjective P μ (1 / (1 - μ)) using EReal.rec with
        | bot =>
          rw [EReal.coe_mul_bot_of_pos ht0, EReal.coe_mul_bot_of_pos (by linarith)]
          simp
        | coe r =>
          rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
          exact le_of_eq (by congr 1; ring)
        | top => exact absurd h hne
      · subst ht1
        simp only [EReal.coe_one, one_mul, sub_self, EReal.coe_zero, zero_mul, add_zero]
        exact le_of_eq (by congr 1; ring)
    · subst ht0
      simp only [EReal.coe_zero, zero_mul, sub_zero, EReal.coe_one, one_mul, zero_add]
      exact le_of_eq (by congr 1; ring)

/-- [INC-P004, Lemma `lem:optimizer`(a)] Let `P ∈ 𝒮` and `m(P) < μ < 1`; let `λ_max = 1/(1-μ)`
and `L(λ) = E_P log (1 - λ (X - μ))` for `λ ∈ [0, λ_max]`. Then `L` is well defined with values
in `[-∞, ∞)`, finite on `[0, λ_max)`, concave, and continuous on `[0, λ_max]` as a map into
`[-∞, ∞)`; it attains its maximum, and `max L = 𝒦_inf(P, μ) ∈ (0, ∞)`.

`L` is `dualObjective P μ` in `EReal`; "well defined" is the finiteness of the integral of the
positive part. The identity `max L = 𝒦_inf(P, μ)` is proved at a maximiser
(`dual_log_integrable`, with `dInf_le_ofReal_integral_log`) instead of being taken from
[HT15, Theorem 2]. -/
theorem dual_max {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedLaws) {μ : ℝ}
    (hPμ : ∫ x, id x ∂P < μ) (hμ : μ < 1) :
    (∀ lam ∈ Set.Icc 0 (1 / (1 - μ)),
        ∫⁻ x, ENNReal.ofReal (Real.log (1 - lam * (x - μ))) ∂P < ⊤) ∧
      (∀ lam ∈ Set.Ico 0 (1 / (1 - μ)),
        Incognita.StochasticBandits.dualObjective P μ lam ≠ ⊥) ∧
      (∀ lam₁ ∈ Set.Icc 0 (1 / (1 - μ)), ∀ lam₂ ∈ Set.Icc 0 (1 / (1 - μ)),
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          (t : EReal) * Incognita.StochasticBandits.dualObjective P μ lam₁ +
              ((1 - t : ℝ) : EReal) * Incognita.StochasticBandits.dualObjective P μ lam₂ ≤
            Incognita.StochasticBandits.dualObjective P μ (t * lam₁ + (1 - t) * lam₂)) ∧
      ContinuousOn (Incognita.StochasticBandits.dualObjective P μ) (Set.Icc 0 (1 / (1 - μ))) ∧
      IsGreatest (Incognita.StochasticBandits.dualObjective P μ '' Set.Icc 0 (1 / (1 - μ)))
        ((LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ : ENNReal) :
          EReal) ∧
      0 < LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ ∧
      LMLExplore.Bandits.dInf Incognita.StochasticBandits.semiBoundedLaws P μ < ⊤ := by
  have := hP.1
  have h1μ : 0 < 1 - μ := by linarith
  have hb0 : 0 < 1 / (1 - μ) := by positivity
  -- `L = φ` on `[0, λ_max)`
  have hLφ : ∀ lam ∈ Ico 0 (1 / (1 - μ)), dualObjective P μ lam =
      ((∫ x, Real.log (1 - lam * (x - μ)) ∂P : ℝ) : EReal) := fun lam hl ↦
    dualObjective_eq_integral (hP.2.1.mono fun x hx ↦
        BatchedBandits.one_sub_mul_sub_pos hl.1 ((lt_div_iff₀ h1μ).mp hl.2) hx)
      (integrable_log_one_sub_mul hP hl.1 ((lt_div_iff₀ h1μ).mp hl.2))
  -- continuity on `[0, λ_max]`
  have hcont : ContinuousOn (dualObjective P μ) (Icc 0 (1 / (1 - μ))) := by
    intro lam hl
    rcases hl.2.lt_or_eq with hlt | heq
    · exact continuousWithinAt_dualObjective_of_lt hP hμ hl.1 hlt
    · rw [heq]
      exact continuousWithinAt_dualObjective_right hP hμ
  -- a maximiser, and the value `𝒦_inf(P, μ)` there
  obtain ⟨lamStar, hls, hmaxs⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb0.le) hcont
  have hmax' : ∀ lam ∈ Icc 0 (1 / (1 - μ)), dualObjective P μ lam ≤ dualObjective P μ lamStar :=
    fun lam hl ↦ hmaxs hl
  obtain ⟨hpos, hle1, hae, hint⟩ := dual_maximiser hP hPμ hμ hls hmax'
  obtain ⟨-, hV, hEV⟩ := dual_log_integrable hP hPμ hμ hls hmax'
  have hKle := dInf_le_ofReal_integral_log hP hμ hpos ((le_div_iff₀ h1μ).mp hls.2) hae hle1
    (fun h ↦ hint ((lt_div_iff₀ h1μ).mpr h)) hV
  have hKtop : dInf semiBoundedLaws P μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKle
  have hLs : dualObjective P μ lamStar = ((dInf semiBoundedLaws P μ : ℝ≥0∞) : EReal) := by
    rw [dualObjective_eq_integral hae hV, hEV, EReal.coe_ennreal_toReal hKtop]
  -- the maximum is positive: `L(λ) > 0` for a small `λ > 0`
  obtain ⟨l, hl0, hl1, hDl⟩ := exists_integral_sub_div_neg hP hPμ hμ
  have hlmem : l ∈ Ico 0 (1 / (1 - μ)) := ⟨hl0.le, (lt_div_iff₀ h1μ).mpr hl1⟩
  have hφl : 0 < ∫ x, Real.log (1 - l * (x - μ)) ∂P := by
    have h := dualObjective_le_tangent hP hl0.le hl1 le_rfl (by simp)
    rw [dualObjective_zero] at h
    have h' := EReal.coe_le_coe_iff.mp (h.trans_eq' EReal.coe_zero.symm)
    nlinarith [mul_neg_of_pos_of_neg hl0 hDl]
  have hLpos : (0 : EReal) < ((dInf semiBoundedLaws P μ : ℝ≥0∞) : EReal) := by
    rw [← hLs]
    exact (EReal.coe_lt_coe_iff.mpr hφl).trans_le
      ((hLφ l hlmem).symm.trans_le (hmax' l ⟨hlmem.1, hlmem.2.le⟩))
  refine ⟨fun lam hl ↦ lintegral_ofReal_log_lt_top hP hμ hl,
    fun lam hl ↦ (hLφ lam hl).symm ▸ EReal.coe_ne_bot _,
    fun lam₁ h₁ lam₂ h₂ t ht ↦ concaveOn_dualObjective hP hμ h₁ h₂ ht, hcont,
    ⟨⟨lamStar, hls, hLs⟩, ?_⟩, EReal.coe_ennreal_pos.mp hLpos, hKtop.lt_top⟩
  rintro y ⟨lam, hl, rfl⟩
  exact hLs ▸ hmax' lam hl

end Incognita.P004
