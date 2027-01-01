/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.Blowup
public import Mathlib.MeasureTheory.Covering.DensityTheorem

/-! # Ties with a positive duration

Tools for [INC-P017, Lemma `lem:oneleader`].

* `ae_tendsto_volume_windowTime`: Lebesgue's density theorem for the short windows after a time.
* `measurableSet_leaders_eq`: the states with given leaders form a measurable set.
* `mem_span_of_inner_sub_eq_zero`: the means of all the arms of the local game are equal only when
  the rewards are in `ℝ w`.
* `ae_inner_eq_zero_of_tendsto_volume`: if the leaders are `J` at most times of the windows, the
  limit of the windows stays at a tie.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval InnerProductSpace

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Density

/-- **Lebesgue's density theorem on the windows**: for almost every `u` in a measurable set `T` of
times, the proportion of the times of the window `[u, u + ζ]` that are not in `T` tends to `0` with
`ζ`. -/
lemma ae_tendsto_volume_windowTime {T : Set I} (hT : MeasurableSet T) :
    ∀ᵐ u : I, u ∈ T → ∀ ζ : ℕ → ℝ, (∀ n, 0 < ζ n) → (∀ n, (u : ℝ) + ζ n ≤ 1) →
      Tendsto ζ atTop (𝓝 0) →
        Tendsto (fun n ↦ volume {r : I | windowTime u (ζ n) r ∉ T}) atTop (𝓝 0) := by
  have hI : MeasurableEmbedding (Subtype.val : I → ℝ) := .subtypeVal measurableSet_Icc
  set T' : Set ℝ := Subtype.val '' T
  have hT' : MeasurableSet T' := hI.measurableSet_image.2 hT
  have h := (ae_restrict_iff' hT').1
    (IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure ℝ) T' 1)
  have h' := unitInterval.measurePreserving_subtypeVal.quasiMeasurePreserving.ae
    (ae_restrict_of_ae h)
  filter_upwards [h'] with u hu huT ζ hζ huζ hζ0
  have h1 := hu ⟨u, huT, rfl⟩ (fun n ↦ (u : ℝ) + ζ n / 2) (fun n ↦ ζ n / 2) (l := atTop)
    (tendsto_nhdsWithin_iff.2 ⟨by simpa using hζ0.div_const 2,
      Eventually.of_forall fun n ↦ half_pos (hζ n)⟩)
    (Eventually.of_forall fun n ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, one_mul, sub_add_cancel_left, abs_neg,
        abs_of_pos (half_pos (hζ n))])
  have h2 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h1 (.inl (by simp))
  rw [tsub_self] at h2
  refine h2.congr fun n ↦ ?_
  have hz := hζ n
  have hball : Metric.closedBall ((u : ℝ) + ζ n / 2) (ζ n / 2) = Set.Icc (u : ℝ) (u + ζ n) := by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> ring
  have himg : (Subtype.val '' {r : I | windowTime u (ζ n) r ∉ T} : Set ℝ) =
      (fun x ↦ ζ n * x) ⁻¹' ((fun x ↦ (u : ℝ) + x) ⁻¹' (Set.Icc (u : ℝ) (u + ζ n) \ T')) := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      have h3 := coe_windowTime hz.le (huζ n) r
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have := mul_nonneg hz.le r.property.1
        linarith
      · have := mul_le_of_le_one_right hz.le r.property.2
        linarith
      · rintro ⟨v, hv, hv'⟩
        exact hr ((Subtype.ext (h3.trans hv'.symm) : windowTime u (ζ n) r = v) ▸ hv)
    · rintro ⟨⟨h3, h4⟩, h5⟩
      have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by
        by_contra! h; nlinarith, by by_contra! h; nlinarith⟩
      exact ⟨⟨x, hx⟩, fun h ↦ h5 ⟨_, h, coe_windowTime hz.le (huζ n) ⟨x, hx⟩⟩, rfl⟩
  rw [unitInterval.volume_apply, himg, Real.volume_preimage_mul_left hz.ne',
    measure_preimage_add, hball, ← Set.sdiff_inter_self_eq_sdiff,
    measure_sdiff Set.inter_subset_right
      (hT'.inter measurableSet_Icc).nullMeasurableSet (measure_ne_top_of_subset
        Set.inter_subset_right (by simp)), Real.volume_Icc,
    add_sub_cancel_left, abs_of_pos (inv_pos.2 hz), ENNReal.mul_sub (by finiteness),
    ← ENNReal.ofReal_mul (inv_pos.2 hz).le, inv_mul_cancel₀ hz.ne', ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos hz, ENNReal.div_eq_inv_mul]

/-- The Lebesgue measure of `[0, 1]` is positive on the nonempty open sets. -/
lemma isOpenPosMeasure_volume_unitInterval : (volume : Measure I).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  have h1 : (x : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact x.property
  have h2 := (hV.inter isOpen_Ioo).measure_pos volume (mem_closure_iff.1 h1 V hV hx)
  rw [unitInterval.volume_apply]
  refine (h2.trans_le (measure_mono ?_)).ne'
  exact fun y hy ↦ ⟨⟨y, hy.2.1.le, hy.2.2.le⟩, hy.1, rfl⟩

end Density

section States

variable {α : Type*} [Fintype α]

/-- The posterior means `m_k(|a|, s)` are measurable in the state `s = (y, a)`. -/
lemma measurable_postMean_sum {ρ : Measure (α → ℝ)} [IsFiniteMeasure ρ] (k : α) :
    Measurable fun s : (α → ℝ) × (α → ℝ) ↦ postMean ρ (∑ i, s.2 i) s k := by
  have h1 : ∀ s : (α → ℝ) × (α → ℝ), postMean ρ (∑ i, s.2 i) s k =
      ∫ g, ((√(∑ i, s.2 i))⁻¹ • g) k * stateLikelihood ((√(∑ i, s.2 i))⁻¹ • g) s ∂ρ := fun s ↦ by
    have hm : Measurable fun g : α → ℝ ↦ g k * stateLikelihood g s := by
      unfold stateLikelihood clockMean
      fun_prop
    rw [postMean, scaledPrior, integral_map (by fun_prop) hm.aestronglyMeasurable]
  have h : Measurable fun p : ((α → ℝ) × (α → ℝ)) × (α → ℝ) ↦
      ((√(∑ i, p.1.2 i))⁻¹ • p.2) k * stateLikelihood ((√(∑ i, p.1.2 i))⁻¹ • p.2) p.1 := by
    unfold stateLikelihood clockMean
    simp only [Pi.smul_apply, smul_eq_mul]
    fun_prop
  simp only [h1]
  exact (h.stronglyMeasurable.integral_prod_right (ν := ρ)).measurable

variable (α) in
/-- The states form a measurable set. -/
lemma measurableSet_stateSpace : MeasurableSet (stateSpace α) := by
  simp only [stateSpace, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter
    ((MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const (by fun_prop)).inter
      (measurableSet_le (by fun_prop) measurable_const))

/-- The states with a given set of leaders form a measurable set. -/
lemma measurableSet_leaders_eq {ρ : Measure (α → ℝ)} [IsFiniteMeasure ρ] (A : Set α) :
    MeasurableSet {s : (α → ℝ) × (α → ℝ) | leaders ρ s = A} := by
  have h : ∀ k, MeasurableSet {s : (α → ℝ) × (α → ℝ) | k ∈ leaders ρ s} := fun k ↦ by
    have h1 : {s : (α → ℝ) × (α → ℝ) | k ∈ leaders ρ s} =
        ⋂ j, {s | postMean ρ (∑ i, s.2 i) s j ≤ postMean ρ (∑ i, s.2 i) s k} := by
      ext s; simp [leaders]
    rw [h1]
    exact .iInter fun j ↦ measurableSet_le (measurable_postMean_sum (ρ := ρ) j)
      (measurable_postMean_sum (ρ := ρ) k)
  simp only [Set.ext_iff, Set.ofPred_forall]
  refine .iInter fun k ↦ ?_
  by_cases hk : k ∈ A
  · simpa [hk] using h k
  · simp only [hk, iff_false]
    exact (h k).compl

end States

section Local

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ι → E}
  {w : ι → ℝ}

/-- **The ties of the local game** [INC-P017, after Definition `def:local`]: if `∑_l x_l v_l` has
the same scalar product with all the vectors, then `x ∈ ℝ w`. -/
lemma mem_span_of_inner_sub_eq_zero (hv : AffineIndependent ℝ v) (hw : IsLocalWeights v w)
    {x : ι → ℝ} (h : ∀ j k, ⟪v j - v k, ∑ l, x l • v l⟫_ℝ = 0) :
    x ∈ Submodule.span ℝ {w} := by
  set c := ∑ l, x l
  have hc : ∑ l, (x l - c * w l) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw.sum_eq_one, mul_one, sub_self]
  set D := ∑ l, (x l - c * w l) • v l with hD
  have hD' : D = ∑ l, x l • v l - c • ∑ l, w l • v l := by
    simp only [hD, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, mul_smul]
  have h1 : ∀ j k, ⟪v j, D⟫_ℝ = ⟪v k, D⟫_ℝ := fun j k ↦ by
    have h2 := h j k
    rw [inner_sub_left, sub_eq_zero] at h2
    have h3 : ∀ l, ⟪v l, ∑ l, w l • v l⟫_ℝ = ‖∑ l, w l • v l‖ ^ 2 := fun l ↦
      (real_inner_comm _ _).trans (hw.inner_eq l)
    rw [hD', inner_sub_right, inner_sub_right, h2, inner_smul_right, inner_smul_right, h3, h3]
  have h0 : D = 0 := by
    refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
    have h2 : ⟪D, D⟫_ℝ = ∑ l, (x l - c * w l) * ⟪v l, D⟫_ℝ := by
      conv_lhs => rw [hD, sum_inner]
      simp only [real_inner_smul_left, hD]
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨j⟩⟩
    · rw [h2, Finset.univ_eq_empty, Finset.sum_empty]
    · rw [h2, Finset.sum_congr rfl fun l _ ↦ by rw [h1 l j], ← Finset.sum_mul, hc, zero_mul]
  refine Submodule.mem_span_singleton.2 ⟨c, funext fun l ↦ ?_⟩
  simpa [sub_eq_zero, eq_comm] using
    affineIndependent_iff.1 hv Finset.univ _ hc h0 l (Finset.mem_univ l)

end Local

section Limit

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {Q : Measure (Omega α)}
  {ρ : Measure (α → ℝ)} {s₀ : (α → ℝ) × (α → ℝ)} {J : Finset α} {ζ : ℕ → ℝ} {u : ℕ → I}
  {F : ℕ → Set (Omega α)}

/-- **The limit stays at a tie**: if the proportion of the times of the windows at which the leaders
are not `J` tends to `0` in probability, then, under every limit point `R`, the arms of `J` have the
same posterior mean in the local game at every time. -/
lemma ae_inner_eq_zero_of_tendsto_volume [IsFiniteMeasure ρ] (hQ : IsInvariantPolicy α Q)
    (hρ : IsExchangeablePrior ρ) (hs₀ : s₀ ∈ stateSpace α) (hwin : IsTieWindows Q ρ s₀ J ζ u F)
    (hJ : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ ProbabilityTheory.cond Q (F i) {ω | ε ≤
      volume.real {r : I | leaders ρ (pathState (windowTime (u i) (ζ i) r) ω) ≠ J}}) atTop (𝓝 0))
    {R : Measure (Omega α)} (hR : IsWindowLimit Q ζ u F R) {j k : α} (hj : j ∈ J) (hk : k ∈ J) :
    ∀ᵐ p ∂R, ∀ r : I,
      ⟪stateVector ρ s₀ j - stateVector ρ s₀ k, ∑ l, p.1 r l • stateVector ρ s₀ l⟫_ℝ = 0 := by
  have := hQ.isLimitPolicy.isProbabilityMeasure
  obtain ⟨hRp, φ, hφ, hlim⟩ := hR
  set L : Omega α → I → ℝ := fun p r ↦
    ⟪stateVector ρ s₀ j - stateVector ρ s₀ k, ∑ l, p.1 r l • stateVector ρ s₀ l⟫_ℝ with hL
  have hLr : ∀ p, Continuous (L p) := fun p ↦ by fun_prop
  have hLp : ∀ r, Continuous fun p ↦ L p r := fun r ↦ by fun_prop
  have hb : ∀ p r, ‖min |L p r| 1‖ ≤ 1 := fun p r ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]
    exact min_le_right _ _
  have hi : ∀ p, Integrable (fun r ↦ min |L p r| 1) := fun p ↦
    Integrable.of_bound (((hLr p).abs.min continuous_const).aestronglyMeasurable) 1
      (ae_of_all _ (hb p))
  have hGc : Continuous fun p ↦ ∫ r, min |L p r| 1 :=
    continuous_of_dominated (fun p ↦ ((hLr p).abs.min continuous_const).aestronglyMeasurable)
      (fun p ↦ ae_of_all _ (hb p)) (integrable_const 1)
      (ae_of_all _ fun r ↦ (hLp r).abs.min continuous_const)
  have hG0 : ∀ p, 0 ≤ ∫ r, min |L p r| 1 := fun p ↦
    integral_nonneg fun r ↦ le_min (abs_nonneg _) zero_le_one
  have hG1 : ∀ p, ∫ r, min |L p r| 1 ≤ 1 := fun p ↦ by
    simpa using integral_mono (hi p) (integrable_const 1) fun r ↦ min_le_right _ _
  have hGn : ∀ p, ‖∫ r, min |L p r| 1‖ ≤ 1 := fun p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 p)]; exact hG1 p
  let G : BoundedContinuousFunction (Omega α) ℝ := .ofNormedAddCommGroup _ hGc 1 hGn
  -- the mean of `G` on the windows
  have hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∫ p, G p ∂windowLaw Q (u i) (ζ i) (F i) ≤ 4 * ε := by
    intro ε hε
    have hε' : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
    filter_upwards [(hJ ε hε).eventually_lt_const hε',
      (tendsto_postMean_sub hQ hρ hs₀ hwin hj hk hε).eventually_lt_const hε'] with i h1 h2
    have hζ := hwin.length_pos i
    have huζ : (u i : ℝ) + ζ i ≤ 1 := by linarith [hwin.end_lt_one i]
    have := ProbabilityTheory.cond_isProbabilityMeasure (hwin.measure_pos i).ne'
    set P := ProbabilityTheory.cond Q (F i)
    have h3 := (measure_union_le _ _).trans_lt (ENNReal.add_lt_add h1 h2)
    rw [← ENNReal.ofReal_add hε.le hε.le, ← two_mul] at h3
    rw [← measure_toMeasurable] at h3
    set S := {ω | ε ≤ volume.real {r : I |
      leaders ρ (pathState (windowTime (u i) (ζ i) r) ω) ≠ J}} ∪ {ω | ∃ r : I, _}
    set B := toMeasurable P S
    rw [windowLaw, integral_map (measurable_windowMap _ _).aemeasurable
      G.continuous.aestronglyMeasurable]
    have hm : MeasurableSet B := measurableSet_toMeasurable P S
    have hBi : Integrable (B.indicator 1 : Omega α → ℝ) P :=
      (integrable_const (1 : ℝ)).indicator hm
    have hle : ∀ᵐ ω ∂P, G (windowMap (u i) (ζ i) ω) ≤ 2 * ε + B.indicator 1 ω := by
      filter_upwards [(ProbabilityTheory.cond_absolutelyContinuous (μ := Q) (s := F i)).ae_le
        hQ.isLimitPolicy.ae_mem] with ω hω
      by_cases hωB : ω ∈ B
      · rw [Set.indicator_of_mem hωB, Pi.one_apply]
        exact (hG1 (windowMap (u i) (ζ i) ω)).trans (by linarith)
      rw [Set.indicator_of_notMem hωB, add_zero]
      have h3 : volume.real _ < ε := not_le.1 fun h ↦ hωB (subset_toMeasurable _ _ (.inl h))
      have h4 : ∀ r : I, _ < ε := fun r ↦
        not_le.1 fun h ↦ hωB (subset_toMeasurable _ _ (.inr ⟨r, h⟩))
      set D : Set I := {r : I | leaders ρ (pathState (windowTime (u i) (ζ i) r) ω) ≠ J}
      have hD : MeasurableSet D := by
        have h5 : Measurable fun r : I ↦ pathState (windowTime (u i) (ζ i) r) ω :=
          measurable_pathState_joint.comp (measurable_const.prodMk
            (windowTime (u i) (ζ i)).continuous.measurable)
        exact (h5 (measurableSet_leaders_eq (ρ := ρ) (J : Set α))).compl
      have hDi : Integrable (D.indicator 1 : I → ℝ) := (integrable_const (1 : ℝ)).indicator hD
      have h6 : ∀ r, min |L (windowMap (u i) (ζ i) ω) r| 1 ≤ ε + D.indicator 1 r := fun r ↦ by
        by_cases hr : r ∈ D
        · rw [Set.indicator_of_mem hr, Pi.one_apply]
          linarith [min_le_right |L (windowMap (u i) (ζ i) ω) r| 1]
        · rw [Set.indicator_of_notMem hr, add_zero]
          refine (min_le_left _ _).trans ?_
          have h7 : leaders ρ (pathState (windowTime (u i) (ζ i) r) ω) = J := not_not.1 hr
          have h8 : ∑ l, (pathState (windowTime (u i) (ζ i) r) ω).2 l = windowTime (u i) (ζ i) r :=
            hω.2.2.2 _
          have h9 := (h7 ▸ Finset.mem_coe.2 hj : j ∈ leaders ρ _) k
          have h10 := (h7 ▸ Finset.mem_coe.2 hk : k ∈ leaders ρ _) j
          rw [h8] at h9 h10
          have h11 := h4 r
          rw [le_antisymm h10 h9, sub_self, mul_zero, zero_sub, abs_neg] at h11
          exact h11.le
      calc G (windowMap (u i) (ζ i) ω) ≤ ∫ r, (ε + D.indicator 1 r) :=
            integral_mono (hi _) ((integrable_const ε).add hDi) h6
        _ = ε + volume.real D := by
            rw [integral_add (integrable_const ε) hDi, integral_indicator_one hD]
            simp
        _ ≤ _ := by linarith
    refine (integral_mono_ae (Integrable.of_bound (G.continuous.measurable.comp
      (measurable_windowMap _ _)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ hGn _))
      ((integrable_const _).add hBi) hle).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hBi, integral_indicator_one hm]
    have h4 : P.real B ≤ 2 * ε := ENNReal.toReal_le_of_le_ofReal (by positivity) h3.le
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  have hGR : ∫ p, G p ∂R = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (integral_nonneg hG0)
    have h1 := le_of_tendsto (hlim G) (hφ.tendsto_atTop.eventually (hsmall (ε / 4) (by positivity)))
    linarith
  have h1 := (integral_eq_zero_iff_of_nonneg hG0 (G.integrable R)).1 hGR
  filter_upwards [h1] with p hp r
  have h2 := (integral_eq_zero_iff_of_nonneg
    (fun r ↦ le_min (abs_nonneg (L p r)) zero_le_one) (hi p)).1 hp
  have := isOpenPosMeasure_volume_unitInterval
  have h3 := congrFun ((((hLr p).abs.min continuous_const).ae_eq_iff_eq volume
    continuous_const).1 h2) r
  have h4 : min |L p r| 1 = 0 := h3
  rcases min_choice |L p r| 1 with h5 | h5
  · exact abs_eq_zero.1 (h5.symm.trans h4)
  · exact absurd (h5.symm.trans h4) one_ne_zero

end Limit

end Incognita.P017
