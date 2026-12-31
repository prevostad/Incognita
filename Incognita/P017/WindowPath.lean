/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Martingale.Basic
public import Incognita.P001.LimitPoliciesCompact
public import Incognita.P001.VarianceEstimate
public import Incognita.P017.Flat
public import Incognita.P017.Informative
public import Incognita.P017.LikelihoodClock
public import Incognita.StochasticBandits.TieWindowsChecks
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Martingale.MaximalInequality.Lp
public import TauCeti.Probability.Martingale.RightContinuousFiltration

/-! # The paths of an invariant policy on a short window

Let `R ∈ 𝒲^inv`, `F ∈ 𝒥_u`, and let `κ ∈ [u, t]` be a random time with `{κ < v} ∈ 𝒥_v` for `v ≤ t`,
such as the exit time of a closed set of states [INC-P017, Lemma `lem:window`].

* `exists_window_measure`: the measure `ν = 1_F 1{u < v ≤ κ} dτ_k(v) dR` on the pairs of a path and
  a time; `∫ Λ_g dν = E_R[1_F Λ_g(t) (τ_k(κ) - τ_k(u))]`, by Fubini's theorem for a density of the
  clock adapted to `𝒥` (`exists_clock_density`) and the martingale property at the fixed times;
* `setLIntegral_invariantLikelihood_lt_le`: `E_R[1_F 1{κ < t} Λ_g(t)] ≤ M R(F ∩ {κ < t})` when
  `Λ_g(κ) ≤ M`, by optional stopping for the right-continuous version of `𝒥`;
* `isClosed_closeStates`, `exists_forall_mul_stateLikelihood_le`: the states close to a compact set
  form a closed set, on which `(1 + |g|²)² Λ_g` is bounded;
* `exists_exit_and_move`: `(eq:exit)` and `(eq:move)`, from Doob's `L⁴` inequality for the rewards.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α]

section Hitting

variable {u t : I} {G : Set ((α → ℝ) × (α → ℝ))}

/-- The state is continuous in time on `(0, 1]`. -/
lemma continuousAt_pathState (ω : Omega α) {v : I} (hv : 0 < v) :
    ContinuousAt (fun v ↦ pathState v ω) v := by
  have hv' : (v : ℝ) ≠ 0 := (unitInterval.coe_pos.2 hv).ne'
  unfold pathState empiricalMean
  fun_prop (disch := exact hv')

/-- The exit time `κ` of a closed set of states satisfies `{κ < v} ∈ 𝒥_v` for `v ≤ t`. -/
lemma measurableSet_hittingBtwn_lt (hG : IsClosed G) (hu : 0 < u) {v : I} (hv : v ≤ t) :
    MeasurableSet[invariantFiltration α v] {ω | hittingBtwn pathState Gᶜ u t ω < v} := by
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense I
  have h : {ω : Omega α | hittingBtwn pathState Gᶜ u t ω < v} =
      ⋃ j ∈ D ∩ Set.Ico u v, pathState j ⁻¹' Gᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, hittingBtwn_lt_iff v hv, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨j, hj, hjG⟩ ↦ ?_, fun ⟨j, hj, hjG⟩ ↦ ⟨j, hj.2, hjG⟩⟩
    have h1 : ∀ᶠ x in 𝓝[>] j, pathState x ω ∈ Gᶜ :=
      ((continuousAt_pathState ω (hu.trans_le hj.1)).eventually
        (hG.isOpen_compl.mem_nhds hjG)).filter_mono nhdsWithin_le_nhds
    obtain ⟨b, hb, hbG⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hj.2).1 h1
    obtain ⟨x, hxD, hx⟩ := hDd.exists_mem_open (isOpen_Ioo (a := j) (b := min b v))
      (Set.nonempty_Ioo.2 (lt_min hb hj.2))
    exact ⟨x, ⟨hxD, hj.1.trans hx.1.le, hx.2.trans_le (min_le_right _ _)⟩,
      hbG ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩⟩
  rw [h]
  exact @MeasurableSet.biUnion _ _ (invariantFiltration α v) _ _ (hD.mono Set.inter_subset_left)
    fun j hj ↦ (invariantFiltration α).mono hj.2.2.le _
      (measurable_pathState_invariantFiltration j hG.isOpen_compl.measurableSet)

/-- The state is in the closed set `G` on `(u, κ]`. -/
lemma pathState_mem_of_le_hittingBtwn (hG : IsClosed G) {ω : Omega α} {v : I}
    (hv : v ∈ Set.Ioc u (hittingBtwn pathState Gᶜ u t ω)) : pathState v ω ∈ G := by
  have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨u, hv.1⟩
  refine hG.mem_of_tendsto (b := 𝓝[<] v) ((continuousAt_pathState ω
    (unitInterval.nonneg'.trans_lt hv.1)).tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT hv.1] with x hx
  exact not_not.1 (notMem_of_lt_hittingBtwn (hx.2.trans_le hv.2) hx.1.le)

end Hitting

/-- The measure of a clock is at most the length. -/
lemma clockMeasure_le_volume {τ : C(I, α → ℝ)} (hτ : τ ∈ allocations α) (k : α) :
    clockMeasure τ k ≤ volume := by
  rw [← sum_clockMeasure hτ, ← Measure.sum_fintype]
  exact Measure.le_sum _ k

/-- **The density of a clock**: `dτ_k = d_k(v) dv` on the clocks, for a jointly measurable density
`d_k ≤ 1` adapted to `𝒥`, the limit of the difference quotients of `τ_k` on the left of `v`. -/
lemma exists_clock_density (k : α) : ∃ d : Omega α × I → ℝ≥0∞, Measurable d ∧ (∀ p, d p ≤ 1) ∧
    (∀ v, Measurable[invariantFiltration α v] fun ω ↦ d (ω, v)) ∧
    ∀ ω : Omega α, ω.2 ∈ allocations α →
      clockMeasure ω.2 k = volume.withDensity fun v ↦ d (ω, v) := by
  let w : ℕ → I → I := fun n v ↦ Set.projIcc 0 1 zero_le_one ((v : ℝ) - ((n : ℝ) + 1)⁻¹)
  have hw : ∀ n v, w n v ≤ v := fun n v ↦ by
    conv_rhs => rw [← Set.projIcc_val zero_le_one v]
    exact Set.monotone_projIcc _ (sub_le_self _ (by positivity))
  let q : ℕ → Omega α × I → ℝ≥0∞ := fun n p ↦
    ENNReal.ofReal (((n : ℝ) + 1) * (p.1.2 p.2 k - p.1.2 (w n p.2) k))
  refine ⟨fun p ↦ min 1 (limsup (fun n ↦ q n p) atTop), measurable_const.min
    (Measurable.limsup fun n ↦ (Continuous.measurable (by fun_prop)).ennreal_ofReal),
    fun p ↦ min_le_left _ _, fun v ↦ measurable_const.min (Measurable.limsup fun n ↦
      (((measurable_clock_invariantFiltration v k).sub ((measurable_clock_invariantFiltration
        (w n v) k).mono ((invariantFiltration α).mono (hw n v)) le_rfl)).const_mul
          _).ennreal_ofReal), fun ω hω ↦ ?_⟩
  -- the clock as a Lipschitz function on `ℝ`
  let f : ℝ → ℝ := fun x ↦ ω.2 (Set.projIcc 0 1 zero_le_one x) k
  have hf : Monotone f := fun x y h ↦ hω.1 k (Set.monotone_projIcc _ h)
  have hfI : ∀ v : I, f v = ω.2 v k := fun v ↦ by simp only [f, Set.projIcc_val]
  have hfL : LipschitzWith 1 f := by
    refine LipschitzWith.of_le_add_mul 1 fun x y ↦ ?_
    rcases le_total x y with h | h
    · linarith [hf h, mul_nonneg (NNReal.coe_nonneg 1) (dist_nonneg (x := x) (y := y))]
    · have h1 := (Incognita.P001.sub_mem_Icc_of_mem_allocations hω
        (Set.monotone_projIcc zero_le_one h) k).2
      have h2 := (LipschitzWith.projIcc (zero_le_one (α := ℝ))).dist_le_mul x y
      rw [Subtype.dist_eq, Real.dist_eq] at h2
      linarith [le_abs_self ((Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) - Set.projIcc 0 1
        zero_le_one y)]
  have hI : MeasurableEmbedding (Subtype.val : I → ℝ) := .subtypeVal measurableSet_Icc
  have hmap : (volume : Measure I).map Subtype.val = (volume : Measure ℝ).restrict (Set.range _) :=
    hI.map_comap _
  have hd : ∀ᵐ v : I, min 1 (limsup (fun n ↦ q n (ω, v)) atTop) =
      ENNReal.ofReal (deriv f v) := by
    have h1 : ∀ᵐ v : I, DifferentiableAt ℝ f v := ae_of_ae_map hI.measurable.aemeasurable (by
      rw [hmap]; exact ae_restrict_of_ae hf.ae_differentiableAt)
    filter_upwards [h1] with v hv
    have h2 : Tendsto (fun n : ℕ ↦ (v : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (v : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · simpa [one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (v : ℝ)
      · exact (sub_lt_self _ (by positivity)).ne
    have h3 := (hasDerivAt_iff_tendsto_slope.1 hv.hasDerivAt).comp h2
    have h4 : Tendsto (fun n ↦ q n (ω, v)) atTop (𝓝 (ENNReal.ofReal (deriv f v))) := by
      refine (ENNReal.tendsto_ofReal h3).congr fun n ↦ congrArg ENNReal.ofReal ?_
      simp only [Function.comp_apply, slope_def_field, hfI, sub_sub_cancel_left]
      change (ω.2 (w n v) k - ω.2 v k) / _ = _
      rw [div_neg, div_inv_eq_mul]
      ring
    rw [h4.limsup_eq, min_eq_right (ENNReal.ofReal_le_one.2 ((le_abs_self _).trans
      (by simpa using norm_deriv_le_of_lipschitz hfL)))]
  rw [withDensity_congr_ae hd]
  have : IsFiniteMeasure (clockMeasure ω.2 k) :=
    isFiniteMeasure_of_le _ (clockMeasure_le_volume hω k)
  refine Measure.ext_of_Icc _ _ fun a b hab ↦ ?_
  have hab' : (a : ℝ) ≤ b := hab
  have hac := (hfL.lipschitzOnWith (s := Set.uIcc (a : ℝ) b)).absolutelyContinuousOnInterval
  have h1 := hac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab', hfI, hfI] at h1
  rw [clockMeasure_Icc (hω.1 k), withDensity_apply _ measurableSet_Icc, ← h1,
    ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab').1
      hac.intervalIntegrable_deriv) (ae_of_all _ fun x ↦ hf.deriv_nonneg),
    setLIntegral_congr Ioc_ae_eq_Icc]
  have h2 : (Subtype.val : I → ℝ) '' Set.Icc a b = Set.Icc (a : ℝ) b := by
    ext x
    exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ hv, fun hx ↦
      ⟨⟨x, a.property.1.trans hx.1, hx.2.trans b.property.2⟩, hx, rfl⟩⟩
  rw [← Measure.restrict_restrict_of_subset (h2 ▸ Set.image_subset_range _ _), ← hmap,
    ← h2, hI.restrict_map, hI.lintegral_map, Set.preimage_image_eq _ Subtype.val_injective]

section Likelihood

/-- The likelihood `Λ_g(v)` is jointly measurable in `g`, in the path and in the time `v`. -/
lemma measurable_invariantLikelihood_joint :
    Measurable fun q : (α → ℝ) × (Omega α × I) ↦ invariantLikelihood q.1 q.2.2 q.2.1 := by
  have h1 : ∀ k, Measurable fun q : (α → ℝ) × (Omega α × I) ↦ q.2.1.1 q.2.2 k := fun k ↦
    Continuous.measurable (by fun_prop)
  have h2 : ∀ k, Measurable fun q : (α → ℝ) × (Omega α × I) ↦ q.2.1.2 q.2.2 k := fun k ↦
    Continuous.measurable (by fun_prop)
  unfold invariantLikelihood empiricalMean
  fun_prop

variable {u t : I} {F : Set (Omega α)} {κ : Omega α → I}

/-- A random time `κ ≤ t` with `{κ < v} ∈ 𝒥_v` for `v ≤ t` is measurable. -/
lemma measurable_of_forall_lt (hκ : ∀ ω, κ ω ∈ Set.Icc u t)
    (hκm : ∀ v ≤ t, MeasurableSet[invariantFiltration α v] {ω | κ ω < v}) : Measurable κ := by
  refine measurable_of_Iio fun v ↦ ?_
  rcases le_or_gt v t with hv | hv
  · exact (invariantFiltration α).le v _ (hκm v hv)
  · rw [show κ ⁻¹' Set.Iio v = Set.univ from
      Set.eq_univ_of_forall fun ω ↦ (hκ ω).2.trans_lt hv]
    exact MeasurableSet.univ

variable [Nontrivial α] [DecidableEq α] {R : Measure (Omega α)}

/-- `E_R[Λ_g(t) φ] = E_R[Λ_g(v) φ]` for `v ≤ t` and a `𝒥_v`-measurable `φ ≥ 0`. -/
lemma lintegral_invariantLikelihood_mul (hR : IsInvariantPolicy α R) (g : α → ℝ) {v t : I}
    (hv : 0 < v) (hvt : v ≤ t) {φ : Omega α → ℝ≥0∞} (hφ : Measurable[invariantFiltration α v] φ) :
    ∫⁻ ω, ENNReal.ofReal (invariantLikelihood g t ω) * φ ω ∂R =
      ∫⁻ ω, ENNReal.ofReal (invariantLikelihood g v ω) * φ ω ∂R := by
  have h1 : Measurable[invariantFiltration α t] φ :=
    hφ.mono ((invariantFiltration α).mono hvt) le_rfl
  have hle : ∀ s : I, invariantFiltration α s ≤ filtration α s := fun s _ h ↦ h.1
  rw [← flat_likelihood hR (hv.trans_le hvt) g h1, ← flat_likelihood hR hv g hφ,
    ← lintegral_likelihood_mul hR.isLimitPolicy g t (h1.mono (hle t) le_rfl),
    ← lintegral_likelihood_mul hR.isLimitPolicy g v (hφ.mono (hle v) le_rfl)]

/-- **The clock of an arm up to a random time**: for `F ∈ 𝒥_u` and a random time `κ ∈ [u, t]`, the
measure `ν = 1_F 1{u < v ≤ κ} dτ_k(v) dR` on the pairs `(ω, v)`, with the likelihood against it. -/
lemma exists_window_measure (hR : IsInvariantPolicy α R)
    (hF : MeasurableSet[invariantFiltration α u] F) (hκ : ∀ ω, κ ω ∈ Set.Icc u t)
    (hκm : ∀ v ≤ t, MeasurableSet[invariantFiltration α v] {ω | κ ω < v}) (k : α) :
    ∃ ν : Measure (Omega α × I), IsFiniteMeasure ν ∧
      (∀ᵐ p ∂ν, p.1 ∈ F ∧ p.1.2 ∈ allocations α ∧ p.2 ∈ Set.Ioc u (κ p.1)) ∧
      (∀ g, ∫⁻ p, ENNReal.ofReal (invariantLikelihood g p.2 p.1) ∂ν =
        ∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g t ω) *
          clockMeasure ω.2 k (Set.Ioc u (κ ω)) ∂R) ∧
      ∀ f : Omega α × I → ℝ, Integrable f ν →
        Integrable (fun ω ↦ ∫ v in Set.Ioc u (κ ω), f (ω, v) ∂clockMeasure ω.2 k) (R.restrict F) ∧
        ∫ p, f p ∂ν = ∫ ω in F, ∫ v in Set.Ioc u (κ ω), f (ω, v) ∂clockMeasure ω.2 k ∂R := by
  have := hR.isLimitPolicy.isProbabilityMeasure
  have hFm := (invariantFiltration α).le u _ hF
  have hκM := measurable_of_forall_lt hκ hκm
  obtain ⟨d, hdm, hd1, hda, hd⟩ := exists_clock_density (α := α) k
  have hS : MeasurableSet {p : Omega α × I | p.2 ∈ Set.Ioc u (κ p.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hκM.comp measurable_fst))
  let D : Omega α × I → ℝ≥0∞ := {p | p.2 ∈ Set.Ioc u (κ p.1)}.indicator d
  have hDm : Measurable D := hdm.indicator hS
  have hDω : ∀ ω, Measurable fun v ↦ D (ω, v) := fun ω ↦ hDm.comp measurable_prodMk_left
  have hD1 : ∀ p, D p ≤ 1 := fun p ↦ (Set.indicator_le_self' (fun _ _ ↦ zero_le) p).trans (hd1 p)
  let N : Kernel (Omega α) I := (Kernel.const _ volume).withDensity fun ω v ↦ D (ω, v)
  have hNa : ∀ ω, N ω = volume.withDensity fun v ↦ D (ω, v) := fun ω ↦ by
    rw [Kernel.withDensity_apply _ (by exact hDm), Kernel.const_apply]
  have hN : ∀ ω : Omega α, ω.2 ∈ allocations α →
      N ω = (clockMeasure ω.2 k).restrict (Set.Ioc u (κ ω)) := fun ω hω ↦ by
    rw [hNa, hd ω hω, restrict_withDensity measurableSet_Ioc,
      ← withDensity_indicator measurableSet_Ioc]
    rfl
  have : IsFiniteKernel N := Kernel.isFiniteKernel_withDensity_of_bounded _ ENNReal.one_ne_top
    fun ω v ↦ hD1 (ω, v)
  have hae : ∀ᵐ ω ∂R.restrict F, ω.2 ∈ allocations α :=
    ae_restrict_of_ae (hR.isLimitPolicy.ae_mem.mono fun ω h ↦ h.2)
  refine ⟨(R.restrict F) ⊗ₘ N, inferInstance, ?_, fun g ↦ ?_, fun f hf ↦ ?_⟩
  · have hA : MeasurableSet {ω : Omega α | ω.1 0 = 0 ∧ ω.2 ∈ allocations α} :=
      measurableSet_setOf_mem_allocations α
    have h1 : ∀ᵐ p ∂((R.restrict F) ⊗ₘ N),
        p.1 ∈ F ∩ {ω | ω.1 0 = 0 ∧ ω.2 ∈ allocations α} ∧ p.2 ∈ Set.Ioc u (κ p.1) := by
      refine (Measure.ae_compProd_iff ((measurable_fst (hFm.inter hA)).inter hS)).2 ?_
      filter_upwards [ae_restrict_of_ae hR.isLimitPolicy.ae_mem, ae_restrict_mem hFm] with ω h1 h2
      rw [hN ω h1.2]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact ⟨⟨h2, h1⟩, hv⟩
    exact h1.mono fun p hp ↦ ⟨hp.1.1, hp.1.2.2, hp.2⟩
  · have hΛ : Measurable fun p : Omega α × I ↦ ENNReal.ofReal (invariantLikelihood g p.2 p.1) :=
      (measurable_invariantLikelihood_joint.comp measurable_prodMk_left).ennreal_ofReal
    -- for a fixed time `v`, `Λ_g(v)` may be replaced by `Λ_g(t)`
    have h1 : ∀ v, ∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g v ω) * D (ω, v) ∂R =
        ∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g t ω) * D (ω, v) ∂R := fun v ↦ by
      by_cases hv : v ∈ Set.Ioc u t
      · have h2 : MeasurableSet[invariantFiltration α v] {ω | v ≤ κ ω} := by
          rw [show {ω | v ≤ κ ω} = {ω | κ ω < v}ᶜ by ext; simp]
          exact @MeasurableSet.compl _ _ (invariantFiltration α v) (hκm v hv.2)
        have h3 := lintegral_invariantLikelihood_mul hR g (unitInterval.nonneg'.trans_lt hv.1) hv.2
          (((hda v).indicator h2).indicator ((invariantFiltration α).mono hv.1.le _ hF))
        rw [← lintegral_indicator hFm, ← lintegral_indicator hFm]
        refine Eq.trans (lintegral_congr fun ω ↦ ?_)
          (h3.symm.trans (lintegral_congr fun ω ↦ ?_)) <;>
        · by_cases h4 : ω ∈ F <;> by_cases h5 : v ≤ κ ω <;> simp [D, h4, h5, hv.1]
      · have h2 : ∀ ω, D (ω, v) = 0 := fun ω ↦
          Set.indicator_of_notMem (s := {p : Omega α × I | p.2 ∈ Set.Ioc u (κ p.1)})
            (fun h : v ∈ Set.Ioc u (κ ω) ↦ hv ⟨h.1, h.2.trans (hκ ω).2⟩) _
        simp [h2]
    have h2 := lintegral_lintegral_swap (μ := R.restrict F) (ν := (volume : Measure I))
      (f := fun ω v ↦ ENNReal.ofReal (invariantLikelihood g v ω) * D (ω, v))
      (hΛ.mul hDm).aemeasurable
    have h3 := lintegral_lintegral_swap (μ := R.restrict F) (ν := (volume : Measure I))
      (f := fun ω v ↦ ENNReal.ofReal (invariantLikelihood g t ω) * D (ω, v))
      ((hΛ.comp (measurable_fst.prodMk measurable_const)).mul hDm).aemeasurable
    rw [lintegral_congr h1, ← h3] at h2
    rw [Measure.lintegral_compProd hΛ]
    refine Eq.trans (lintegral_congr fun ω ↦ ?_) (h2.trans (lintegral_congr_ae ?_))
    · rw [hNa]
      exact (lintegral_withDensity_eq_lintegral_mul _ (hDω ω)
        (hΛ.comp measurable_prodMk_left)).trans (lintegral_congr fun v ↦ mul_comm _ _)
    · filter_upwards [hae] with ω hω
      rw [lintegral_const_mul _ (hDω ω), ← setLIntegral_univ,
        ← withDensity_apply _ MeasurableSet.univ, ← hNa, hN ω hω, Measure.restrict_apply_univ]
  · have h1 : ∀ᵐ ω ∂R.restrict F, ∫ v, f (ω, v) ∂N ω =
        ∫ v in Set.Ioc u (κ ω), f (ω, v) ∂clockMeasure ω.2 k := hae.mono fun ω hω ↦ by rw [hN ω hω]
    exact ⟨hf.integral_compProd'.congr h1, (Measure.integral_compProd hf).trans
      (integral_congr_ae h1)⟩

/-- **The likelihood after `κ`** (Step 3 of the proof of [INC-P017, Lemma `lem:window`]): if
`Λ_g(κ) ≤ M` on `F ∩ {κ < t}`, then `E_R[1_F 1{κ < t} Λ_g(t)] ≤ M R(F ∩ {κ < t})`. The time `κ` is a
stopping time of the right-continuous version of `𝒥`, for which `Λ_g` is still a martingale. -/
lemma setLIntegral_invariantLikelihood_lt_le (hR : IsInvariantPolicy α R) (g : α → ℝ)
    (hu : 0 < u) (hF : MeasurableSet[invariantFiltration α u] F) (hκ : ∀ ω, κ ω ∈ Set.Icc u t)
    (hκm : ∀ v ≤ t, MeasurableSet[invariantFiltration α v] {ω | κ ω < v}) {M : ℝ}
    (hM : ∀ᵐ ω ∂R, ω ∈ F → κ ω < t → invariantLikelihood g (κ ω) ω ≤ M) :
    ∫⁻ ω in F ∩ {ω | κ ω < t}, ENNReal.ofReal (invariantLikelihood g t ω) ∂R ≤
      ENNReal.ofReal M * R (F ∩ {ω | κ ω < t}) := by
  have := hR.isLimitPolicy.isProbabilityMeasure
  have hut : u ≤ t := (hκ (0, 0)).1.trans (hκ (0, 0)).2
  obtain ⟨h1, h2, -, -⟩ := flat_martingale hR g
  -- the martingale from the time `u` to the time `t`
  let c : I → I := fun v ↦ max u (min v t)
  have hc : Monotone c := fun v v' h ↦ max_le_max le_rfl (min_le_min h le_rfl)
  have hc0 : ∀ v, 0 < c v := fun v ↦ hu.trans_le (le_max_left _ _)
  let ℱ : Filtration I (inferInstance : MeasurableSpace (Omega α)) :=
    ⟨fun v ↦ invariantFiltration α (c v), fun v v' h ↦ (invariantFiltration α).mono (hc h),
      fun v ↦ (invariantFiltration α).le _⟩
  have hN : Martingale (fun v ω ↦ invariantLikelihood g (c v) ω) ℱ R :=
    ⟨fun v ↦ (h1 _ (hc0 v)).1, fun v v' h ↦ (h1 _ (hc0 v)).2.2.2 _ (hc h)⟩
  have hNc : ∀ ω : Omega α, Continuous fun v ↦ invariantLikelihood g (c v) ω := fun ω ↦
    (h2 ω).comp_continuous (by fun_prop) hc0
  have hN' := hN.rightCont fun s ↦ ae_of_all _ fun ω ↦ (hNc ω).continuousWithinAt
  have hlt : ∀ v, MeasurableSet[ℱ v] {ω | κ ω < v} := fun v ↦ by
    rcases le_or_gt v t with hv | hv
    · exact (invariantFiltration α).mono (by simp [c, hv]) _ (hκm v hv)
    · rw [Set.eq_univ_of_forall (s := {ω | κ ω < v}) fun ω ↦ (hκ ω).2.trans_lt hv]
      exact @MeasurableSet.univ _ (ℱ v)
  have hstop : IsStoppingTime ℱ.rightCont fun ω ↦ (κ ω : WithTop I) := by
    refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous' (fun v ↦ ?_) fun v hv ↦ ?_
    · simpa only [WithTop.coe_lt_coe] using ℱ.le_rightCont v _ (hlt v)
    · have h : v = 1 := by
        by_contra hne
        exact (nhdsGT_neBot_of_exists_gt ⟨1, unitInterval.lt_one_iff_ne_one.2 hne⟩).ne hv
      rw [show {ω | (κ ω : WithTop I) = v} = {ω | κ ω < v}ᶜ by
        ext ω; simp [h, unitInterval.le_one', le_antisymm_iff]]
      exact (ℱ.le_rightCont v _ (hlt v)).compl
  have hA : MeasurableSet[hstop.measurableSpace] (F ∩ {ω | κ ω < t}) := by
    have h3 : ∀ i, MeasurableSet[ℱ.rightCont i] F := fun i ↦
      ℱ.le_rightCont i _ ((invariantFiltration α).mono (le_max_left _ _) _ hF)
    refine @MeasurableSet.inter _ hstop.measurableSpace _ _ ((hstop.measurableSet F).2
      ⟨le_iSup (fun i ↦ ℱ.rightCont i) u _ (h3 u), fun i ↦ (h3 i).inter (hstop i)⟩) ?_
    simpa only [WithTop.coe_lt_coe] using hstop.measurableSet_lt' t
  have hAm := hstop.measurableSpace_le _ hA
  obtain ⟨h3, h4⟩ := Incognita.P001.integrable_and_setIntegral_stoppedValue_eq hN' hNc hstop
  have hct : c 1 = t := by
    change max u (min 1 t) = t
    rw [min_eq_right unitInterval.le_one', max_eq_right hut]
  have hcκ : ∀ ω, c (κ ω) = κ ω := fun ω ↦ by
    change max u (min (κ ω) t) = κ ω
    rw [min_eq_left (hκ ω).2, max_eq_right (hκ ω).1]
  have h5 := h4 _ hA
  simp only [hct, hcκ] at h3 h5
  rw [← ofReal_integral_eq_lintegral_ofReal (h1 t (hu.trans_le hut)).2.1.integrableOn
    (ae_of_all _ fun ω ↦ (Real.exp_pos _).le), ← h5, ofReal_integral_eq_lintegral_ofReal
    h3.integrableOn (ae_of_all _ fun ω ↦ (Real.exp_pos _).le), ← setLIntegral_const]
  exact setLIntegral_mono_ae' hAm (hM.mono fun ω h hω ↦ ENNReal.ofReal_le_ofReal (h hω.1 hω.2))

end Likelihood

section States

variable {𝒦 : Set ((α → ℝ) × (α → ℝ))} {η m : ℝ}

lemma abs_sub_le_stateDist (s s' : (α → ℝ) × (α → ℝ)) (k : α) :
    |s.1 k - s'.1 k| ≤ stateDist s s' ∧ |s.2 k - s'.2 k| ≤ stateDist s s' := by
  have h : ∀ x : α → ℝ, x k ^ 2 ≤ ∑ k, x k ^ 2 := fun x ↦
    Finset.single_le_sum (f := fun k ↦ x k ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  exact ⟨Real.abs_le_sqrt ((h fun k ↦ s.1 k - s'.1 k).trans (le_add_of_nonneg_right
      (by positivity))), Real.abs_le_sqrt ((h fun k ↦ s.2 k - s'.2 k).trans
        (le_add_of_nonneg_left (by positivity)))⟩

/-- The clocks of the states close to `𝒦` are bounded below. -/
lemma le_clock_of_mem_closeStates (hm : ∀ s ∈ 𝒦, ∀ k, m + η ≤ s.2 k) {s : (α → ℝ) × (α → ℝ)}
    (hs : s ∈ closeStates 𝒦 η) (k : α) : m ≤ s.2 k := by
  obtain ⟨-, s', hs', hd⟩ := hs
  linarith [hm s' hs' k, (abs_le.1 ((abs_sub_le_stateDist s s' k).2.trans hd)).1]

/-- The set `𝒦'` of the states close to a compact set `𝒦` is closed, when the clocks of `𝒦` are
large enough. -/
lemma isClosed_closeStates (h𝒦 : IsCompact 𝒦) (hη : 0 ≤ η) (hm0 : 0 < m)
    (hm : ∀ s ∈ 𝒦, ∀ k, m + η ≤ s.2 k) : IsClosed (closeStates 𝒦 η) := by
  have h1 := closeStates_eq_cthickening h𝒦 hη
  let D : Set ((α → ℝ) × (α → ℝ)) :=
    {s | ∑ k, s.1 k = 0} ∩ (⋂ k, {s | m ≤ s.2 k}) ∩ {s | ∑ k, s.2 k ≤ 1}
  have h2 : closeStates 𝒦 η ⊆ D := fun s h ↦
    ⟨⟨h.1.1, Set.mem_iInter.2 (le_clock_of_mem_closeStates hm h)⟩, h.1.2.2⟩
  have h3 : D ⊆ stateSpace α := fun s h ↦
    ⟨h.1.1, fun k ↦ hm0.trans_le (Set.mem_iInter.1 h.1.2 k), h.2⟩
  rw [← Set.inter_eq_right.2 h2, h1, ← Set.inter_assoc, Set.inter_eq_left.2 h3]
  exact (((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun k ↦
    isClosed_le (by fun_prop) (by fun_prop))).inter (isClosed_le (by fun_prop) (by fun_prop))).inter
      (Metric.isClosed_cthickening.preimage (by fun_prop))

/-- By `(eq:gauss)`, `(1 + |g|²)² Λ_g(s)` is bounded on the states `s` close to `𝒦` and on
`g ∈ S`. -/
lemma exists_forall_mul_stateLikelihood_le [Nonempty α] (h𝒦 : IsCompact 𝒦) (hm0 : 0 < m)
    (hm : ∀ s ∈ 𝒦, ∀ k, m + η ≤ s.2 k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ closeStates 𝒦 η, ∀ g : α → ℝ,
      ∑ k, g k = 0 → (1 + ∑ k, g k ^ 2) ^ 2 * stateLikelihood g s ≤ C := by
  obtain ⟨B, hB⟩ := h𝒦.isBounded.exists_norm_le
  set Y : ℝ := √(∑ _k : α, (B + η) ^ 2)
  refine ⟨(2).factorial * (4 / m) ^ 2 * Real.exp (Y ^ 2 / m + m / 4), by positivity,
    fun s hs g hg ↦ ?_⟩
  have hc := le_clock_of_mem_closeStates hm hs
  have hy : √(∑ k, s.1 k ^ 2) ≤ Y := by
    obtain ⟨-, s', hs', hd⟩ := hs
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ sq_le_sq' ?_ ?_) <;>
    · have h1 := abs_le.1 ((abs_sub_le_stateDist s s' k).1.trans hd)
      have h2 := abs_le.1 ((norm_le_pi_norm s'.1 k).trans ((norm_fst_le s').trans (hB s' hs')))
      linarith [h1.1, h1.2, h2.1, h2.2]
  have h := one_add_sq_pow_mul_exp_le 2 Y hm0 √(∑ k, g k ^ 2)
  rw [Real.sq_sqrt (by positivity)] at h
  refine le_trans ?_ h
  gcongr
  refine (stateLikelihood_le (fun k ↦ hm0.trans_le (hc k)) hg).trans ?_
  gcongr
  exact le_ciInf hc

end States

section Moves

/-- **The moves of the state on a window**: for `v ∈ [u, t]`, `|st(v) - st(u)|` is at most
`K (2 ∑_k |X_k(v) - X_k(u)| + (t - u) (2 |X̄(u)| + 1))`. -/
lemma stateDist_pathState_le [Nonempty α] {u t v : I} (hu : 0 < u) (hv : v ∈ Set.Icc u t)
    {ω : Omega α} (hω : ω.2 ∈ allocations α) :
    stateDist (pathState v ω) (pathState u ω) ≤ Fintype.card α *
      (2 * ∑ k, |ω.1 v k - ω.1 u k| + ((t : ℝ) - u) * (2 * |empiricalMean u ω| + 1)) := by
  set A := empiricalMean u ω
  set S := ∑ k, |ω.1 v k - ω.1 u k|
  have huv : (u : ℝ) ≤ v := hv.1
  have hvt : (v : ℝ) ≤ t := hv.2
  have hu0 : (0 : ℝ) < u := unitInterval.coe_pos.2 hu
  have hv0 : (0 : ℝ) < v := hu0.trans_le huv
  have hτ := fun k ↦ Incognita.P001.sub_mem_Icc_of_mem_allocations hω hv.1 k
  have hB : (v : ℝ) * (empiricalMean v ω - A) =
      ∑ k, (ω.1 v k - ω.1 u k) - ((v : ℝ) - u) * A := by
    simp only [A, empiricalMean, Finset.sum_sub_distrib]
    field_simp
    ring
  have hA : ∀ x : ℝ, 0 ≤ x → x ≤ v - u → |x * A| ≤ ((t : ℝ) - u) * |A| := fun x h0 h1 ↦ by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hB' : |(v : ℝ) * (empiricalMean v ω - A)| ≤ S + ((t : ℝ) - u) * |A| := by
    rw [hB]
    exact (abs_sub _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
      (hA _ (by linarith) le_rfl))
  have hx : ∀ k, |(pathState v ω).1 k - (pathState u ω).1 k| ≤
      2 * S + 2 * (((t : ℝ) - u) * |A|) := fun k ↦ by
    have h0 := Incognita.P001.sub_mem_Icc_of_mem_allocations hω (unitInterval.nonneg' (t := v)) k
    simp only [hω.2.1, Pi.zero_apply, sub_zero, Set.Icc.coe_zero] at h0
    have h1 : |ω.2 v k * (empiricalMean v ω - A)| ≤ |(v : ℝ) * (empiricalMean v ω - A)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg h0.1]
      exact mul_le_mul_of_nonneg_right (h0.2.trans (le_abs_self _)) (abs_nonneg _)
    rw [show (pathState v ω).1 k - (pathState u ω).1 k = ω.1 v k - ω.1 u k -
      (ω.2 v k - ω.2 u k) * A - ω.2 v k * (empiricalMean v ω - A) by simp only [pathState, A]; ring]
    linarith [abs_sub (ω.1 v k - ω.1 u k - (ω.2 v k - ω.2 u k) * A)
      (ω.2 v k * (empiricalMean v ω - A)), abs_sub (ω.1 v k - ω.1 u k) ((ω.2 v k - ω.2 u k) * A),
      hA _ (hτ k).1 (hτ k).2, Finset.single_le_sum (f := fun k ↦ |ω.1 v k - ω.1 u k|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)]
  have hζ : 0 ≤ (t : ℝ) - u := by linarith
  have ha : 0 ≤ 2 * S + 2 * (((t : ℝ) - u) * |A|) := by positivity
  have hK : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  refine Real.sqrt_le_iff.2 ⟨by positivity, (add_le_add (Finset.sum_le_sum fun k _ ↦
    (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hx k) 2)) (Finset.sum_le_sum
      fun k _ ↦ pow_le_pow_left₀ (hτ k).1 ((hτ k).2.trans (sub_le_sub_right hvt _)) 2)).trans ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hK0 : (0 : ℝ) ≤ Fintype.card α := by positivity
  linarith [mul_nonneg (mul_nonneg hK0 (sub_nonneg.2 hK)) (sq_nonneg
    (2 * S + 2 * (((t : ℝ) - u) * |A|) + ((t : ℝ) - u))), mul_nonneg hK0 (mul_nonneg ha hζ)]

variable [DecidableEq α]

/-- **Doob's `L⁴` inequality for the rewards on a window**, on an event `F ∈ 𝓕_u`. -/
lemma lintegral_iSup_increment_le {R : Measure (Omega α)} (hR : IsLimitPolicy α R) (k : α) {u t : I}
    (hut : u < t) {F : Set (Omega α)} (hF : MeasurableSet[filtration α u] F) :
    AEMeasurable (fun ω : Omega α ↦ ⨆ v ∈ Set.Icc u t, ‖ω.1 v k - ω.1 u k‖ₑ) (R.restrict F) ∧
    ∫⁻ ω in F, (⨆ v ∈ Set.Icc u t, ‖ω.1 v k - ω.1 u k‖ₑ) ^ 4 ∂R ≤ ENNReal.ofReal (4 / 3) ^ 4 *
      (ENNReal.ofReal (24 * Real.exp (1 / 2) * ((t : ℝ) - u) ^ 2) * (R F + R F)) := by
  have := hR.isProbabilityMeasure
  have hFm := (filtration α).le u _ hF
  have hmax : Monotone fun v : I ↦ max u v := fun v v' h ↦ max_le_max le_rfl h
  let 𝒢 : Filtration I (inferInstance : MeasurableSpace (Omega α)) :=
    ⟨fun v ↦ filtration α (max u v), fun v v' h ↦ (filtration α).mono (hmax h),
      fun v ↦ (filtration α).le _⟩
  let N : I → Omega α → ℝ := fun v ω ↦ ω.1 (max u v) k - ω.1 u k
  have hN : Martingale N 𝒢 R :=
    (Incognita.Martingale.comp_monotone (hR.martingale k) hmax 𝒢 fun _ ↦ rfl).sub
      (martingale_const_fun 𝒢 R (((hR.martingale k).stronglyMeasurable u).mono
        ((filtration α).mono (le_max_left _ _))) ((hR.martingale k).integrable u))
  have hNF : Martingale N 𝒢 (R.restrict F) := ⟨hN.1, fun i j h ↦
    (condExp_restrict_ae_eq_restrict (𝒢.le i) ((filtration α).mono (le_max_left _ _) _ hF)
      (hN.integrable j)).trans (ae_restrict_of_ae (hN.2 i j h))⟩
  have hc : ∀ᵐ ω ∂R.restrict F, ∀ s < t, ContinuousWithinAt (fun v ↦ N v ω) (Set.Ioi s) s :=
    ae_of_all _ fun ω s _ ↦ Continuous.continuousWithinAt (by fun_prop)
  have hsup : ∀ ω : Omega α, ⨆ v ∈ Set.Icc u t, ‖ω.1 v k - ω.1 u k‖ₑ = ⨆ v ≤ t, ‖N v ω‖ₑ :=
    fun ω ↦ le_antisymm
      (iSup₂_le fun v hv ↦ le_iSup₂_of_le v hv.2 (by simp only [N, max_eq_right hv.1, le_refl]))
      (iSup₂_le fun v hv ↦ le_iSup₂_of_le (max u v) ⟨le_max_left _ _, max_le hut.le hv⟩ le_rfl)
  simp only [hsup]
  refine ⟨hNF.aemeasurable_iSup_eNorm hc, ?_⟩
  have hD := hNF.lintegral_iSup_eNorm_rpow_le hc (p := 4) (by norm_num)
  norm_num only [ENNReal.rpow_ofNat] at hD
  refine hD.trans (mul_le_mul_right ?_ _)
  -- the fourth moment at the time `t`
  set ζ : ℝ := (t : ℝ) - u
  have hζ : 0 < ζ := sub_pos.2 hut
  set θ : ℝ := (√ζ)⁻¹
  have hθ : θ ^ 2 * ζ = 1 := by rw [inv_pow, Real.sq_sqrt hζ.le, inv_mul_cancel₀ hζ.ne']
  have h1 := Incognita.P001.lintegral_exp_coord_increment hR k θ hut.le hF
  have h2 := Incognita.P001.lintegral_exp_coord_increment hR k (-θ) hut.le hF
  refine le_trans ?_ (mul_le_mul_right (add_le_add h1.le h2.le) _)
  rw [← lintegral_add_left (Continuous.measurable (by fun_prop)).ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (ae_restrict_of_ae (hR.ae_mem.mono fun ω hω ↦ ?_))
  simp only [N, max_eq_right hut.le]
  set x := ω.1 t k - ω.1 u k
  have h5 : θ ^ 2 * (ω.2 t k - ω.2 u k) / 2 ≤ 1 / 2 := by
    rw [← hθ]
    gcongr
    exact (Incognita.P001.sub_mem_Icc_of_mem_allocations hω.2 hut.le k).2
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), Even.pow_abs (by decide),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc x ^ 4 = ζ ^ 2 * (θ * x) ^ 4 := by linear_combination (-x ^ 4 * (θ ^ 2 * ζ + 1)) * hθ
    _ ≤ ζ ^ 2 * (24 * (Real.exp (θ * x) + Real.exp (-(θ * x)))) := by
      have h := Incognita.P001.pow_four_div_le_cosh_sub_one (θ * x)
      rw [Real.cosh_eq] at h
      gcongr
      linarith [Real.exp_pos (θ * x), Real.exp_pos (-(θ * x))]
    _ ≤ ζ ^ 2 * (24 * (Real.exp (1 / 2 + (θ * x - θ ^ 2 * (ω.2 t k - ω.2 u k) / 2)) +
        Real.exp (1 / 2 + (-θ * x - (-θ) ^ 2 * (ω.2 t k - ω.2 u k) / 2)))) := by
      rw [neg_sq]
      gcongr <;> linarith
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

variable [Nontrivial α]

/-- **Exits and moves** (Step 1 of the proof of [INC-P017, Lemma `lem:window`]): `(eq:exit)` and
`(eq:move)`, for every invariant policy. -/
lemma exists_exit_and_move {𝒦 : Set ((α → ℝ) × (α → ℝ))} {η : ℝ} (hη : 0 < η)
    (hη' : ∀ s ∈ 𝒦, ∀ k, 3 * η + η ≤ s.2 k) (hG : IsClosed (closeStates 𝒦 η)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u t : I, 0 < u → u < t → ∀ F,
      MeasurableSet[invariantFiltration α u] F → (∀ ω ∈ F, pathState u ω ∈ 𝒦) → ∀ R,
      IsInvariantPolicy α R →
      R.real (F ∩ {ω | hittingBtwn pathState (closeStates 𝒦 η)ᶜ u t ω < t}) ≤
        C * ((t : ℝ) - u) ^ 2 * R.real F ∧
      ∫⁻ ω in F, ⨆ v ∈ Set.Icc u (hittingBtwn pathState (closeStates 𝒦 η)ᶜ u t ω),
          ENNReal.ofReal (stateDist (pathState v ω) (pathState u ω)) ∂R ≤
        ENNReal.ofReal (C * √((t : ℝ) - u) * R.real F) := by
  set K : ℝ := (Fintype.card α : ℝ)
  set a : ℝ≥0∞ := ENNReal.ofReal (8 * (2 * K) ^ 4 * K ^ 3)
  set a' : ℝ≥0∞ := ENNReal.ofReal (1600 * K ^ 4)
  set b : ℝ≥0∞ := ENNReal.ofReal (4 / 3) ^ 4 * ENNReal.ofReal (24 * Real.exp (1 / 2))
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((3 * η + η)⁻¹ * 2 ^ 2 / 2))
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ≥0, C₀ = a * (Fintype.card α * (b * 2)) + a' * (c + c) :=
    ⟨_, ENNReal.coe_toNNReal (by finiteness)⟩
  refine ⟨C₀ / η ^ 4 + (1 + C₀), by positivity, fun u t hu hut F hF hFK R hR ↦ ?_⟩
  have := hR.isLimitPolicy.isProbabilityMeasure
  have hFm := (invariantFiltration α).le u _ hF
  rcases eq_or_ne (R F) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.2 h0, measureReal_def, measure_mono_null Set.inter_subset_left h0]
    simp [measureReal_def, h0]
  have hmu : 3 * η + η ≤ u := by
    obtain ⟨ω, hωF, hω⟩ := ((frequently_ae_mem_iff.2 h0).and_eventually
      hR.isLimitPolicy.ae_mem).exists
    have h : ∀ k, 3 * η + η ≤ ω.2 u k := hη' _ (hFK ω hωF)
    obtain ⟨k⟩ : Nonempty α := inferInstance
    rw [← hω.2.2.2 u]
    exact (h k).trans (Finset.single_le_sum (f := fun k ↦ ω.2 u k)
      (fun k _ ↦ (by positivity : 0 ≤ 3 * η + η).trans (h k)) (Finset.mem_univ k))
  set ζ : ℝ := (t : ℝ) - u
  have hζ : 0 < ζ := sub_pos.2 hut
  have hζ1 : ζ ≤ 1 := by linarith [t.property.2, u.property.1]
  set r : ℝ := R.real F
  have hr : 0 ≤ r := measureReal_nonneg
  have hRF : R F = ENNReal.ofReal r := (ofReal_measureReal (measure_ne_top R F)).symm
  have hinc := fun k ↦ lintegral_iSup_increment_le hR.isLimitPolicy k hut hF.1
  let E : ℝ → Omega α → ℝ≥0∞ := fun s ω ↦ ENNReal.ofReal (Real.exp (s * empiricalMean u ω))
  have hEm : ∀ s, Measurable (E s) := fun s ↦ by
    unfold E empiricalMean
    exact (Continuous.measurable (by fun_prop)).ennreal_ofReal
  have hE : ∀ s, s ^ 2 = 2 ^ 2 → ∫⁻ ω in F, E s ω ∂R ≤ c * R F := fun s hs ↦ by
    rw [setLIntegral_exp_empiricalMean hR hu hF, mul_comm, hs]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by gcongr))) _
  have hEE : Measurable fun ω ↦ E 2 ω + E (-2) ω := (hEm _).add (hEm _)
  -- the bound for a path
  have hpt : ∀ ω : Omega α, ω.2 ∈ allocations α → ⨆ v ∈ Set.Icc u t,
      ENNReal.ofReal (stateDist (pathState v ω) (pathState u ω) ^ 4) ≤
        a * ∑ k, (⨆ v ∈ Set.Icc u t, ‖ω.1 v k - ω.1 u k‖ₑ) ^ 4 +
          a' * ENNReal.ofReal (ζ ^ 2) * (E 2 ω + E (-2) ω) := fun ω hω ↦ iSup₂_le fun v hv ↦ by
    set A := empiricalMean u ω
    set S := ∑ k, |ω.1 v k - ω.1 u k|
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (stateDist_pathState_le hu hv hω) 4
    have h2 := add_pow_le (a := 2 * S) (b := ζ * (2 * |A| + 1)) (by positivity) (by positivity) 4
    have h3 : S ^ 4 ≤ K ^ 3 * ∑ k, |ω.1 v k - ω.1 u k| ^ 4 := by
      have h := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := fun k ↦ |ω.1 v k - ω.1 u k|)
        (fun _ _ ↦ abs_nonneg _) 3
      rwa [div_le_iff₀' (by simp [Fintype.card_pos]), Finset.card_univ] at h
    have h4 : (2 * |A| + 1) ^ 4 ≤ 200 * (Real.exp (2 * A) + Real.exp (-2 * A)) := by
      have h5 := add_pow_le (a := 2 * |A|) (b := 1) (by positivity) zero_le_one 4
      rw [mul_pow _ |A|, Even.pow_abs (by decide), ← mul_pow] at h5
      rw [neg_mul]
      norm_num at h5
      have h6 := Incognita.P001.pow_four_div_le_cosh_sub_one (2 * A)
      rw [Real.cosh_eq] at h6
      linarith [Real.add_one_le_exp (2 * A),
        Real.add_one_le_exp (-(2 * A))]
    have h5 : ζ ^ 4 ≤ ζ ^ 2 := pow_le_pow_of_le_one hζ.le hζ1 (by norm_num)
    have h6 : stateDist (pathState v ω) (pathState u ω) ^ 4 ≤
        8 * (2 * K) ^ 4 * K ^ 3 * ∑ k, |ω.1 v k - ω.1 u k| ^ 4 +
          1600 * K ^ 4 * ζ ^ 2 * (Real.exp (2 * A) + Real.exp (-2 * A)) := by
      calc _ ≤ K ^ 4 * (2 ^ (4 - 1) * (2 ^ 4 * S ^ 4 + ζ ^ 4 * (2 * |A| + 1) ^ 4)) := by
            rw [← mul_pow, ← mul_pow]
            exact (h1.trans_eq (mul_pow _ _ _)).trans (by gcongr)
        _ ≤ K ^ 4 * (2 ^ (4 - 1) * (2 ^ 4 * (K ^ 3 * ∑ k, |ω.1 v k - ω.1 u k| ^ 4) +
            ζ ^ 2 * (200 * (Real.exp (2 * A) + Real.exp (-2 * A))))) := by gcongr
        _ = _ := by ring
    refine (ENNReal.ofReal_le_ofReal h6).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (p := 1600 * K ^ 4 * ζ ^ 2) (by positivity), ENNReal.ofReal_mul
      (p := 1600 * K ^ 4) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    gcongr with k
    rw [ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
    gcongr
    exact le_iSup₂_of_le v hv le_rfl
  have hmom : ∫⁻ ω in F, ⨆ v ∈ Set.Icc u t, ENNReal.ofReal (stateDist (pathState v ω)
      (pathState u ω) ^ 4) ∂R ≤ ENNReal.ofReal (C₀ * ζ ^ 2 * r) := by
    refine (lintegral_mono_ae (ae_restrict_of_ae (hR.isLimitPolicy.ae_mem.mono fun ω h ↦
      hpt ω h.2))).trans ?_
    rw [lintegral_add_right _ (hEE.const_mul _), lintegral_const_mul'' _
      (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hinc k).1.pow_const 4), lintegral_finsetSum' _
        fun k _ ↦ (hinc k).1.pow_const 4, lintegral_const_mul _ hEE, lintegral_add_left (hEm _)]
    refine (add_le_add (mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ (hinc k).2) _)
      (mul_le_mul_right (add_le_add (hE _ rfl) (hE _ (neg_sq _))) _)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hRF, ENNReal.ofReal_mul
      (p := 24 * Real.exp (1 / 2)) (by positivity), ENNReal.ofReal_mul (p := C₀ * ζ ^ 2)
      (by positivity), ENNReal.ofReal_mul (p := C₀) (by positivity), ENNReal.ofReal_coe_nnreal, hC₀]
    ring
  constructor
  · set A := F ∩ {ω | hittingBtwn pathState (closeStates 𝒦 η)ᶜ u t ω < t}
    have hAm : MeasurableSet A := hFm.inter
      ((invariantFiltration α).le t _ (measurableSet_hittingBtwn_lt hG hu le_rfl))
    have h1 : ENNReal.ofReal (η ^ 4) * R A ≤ ENNReal.ofReal (C₀ * ζ ^ 2 * r) := by
      rw [← setLIntegral_const]
      refine (setLIntegral_mono_ae' hAm (hR.isLimitPolicy.ae_mem.mono fun ω hω hωA ↦ ?_)).trans
        ((lintegral_mono_set Set.inter_subset_left).trans hmom)
      obtain ⟨v, hv, hvG⟩ := (hittingBtwn_lt_iff t le_rfl).1 hωA.2
      have h2 : pathState v ω ∈ stateSpace α := pathState_mem_stateSpace (hu.trans_le hv.1) hω.2
        fun k ↦ by
          have h3 : 3 * η + η ≤ ω.2 u k := hη' _ (hFK ω hωA.1) k
          linarith [hω.2.1 k hv.1]
      refine le_iSup₂_of_le v ⟨hv.1, hv.2.le⟩ (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ hη.le (not_lt.1 fun h ↦ hvG ⟨h2, _, hFK ω hωA.1, h.le⟩) 4))
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal
      (by positivity), ← measureReal_def, ← le_div_iff₀' (by positivity)] at h2
    refine h2.trans ?_
    rw [mul_div_right_comm, mul_div_right_comm]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have hs : 0 < √ζ := Real.sqrt_pos.2 hζ
    calc _ ≤ ∫⁻ ω in F, (ENNReal.ofReal √ζ + ENNReal.ofReal (√ζ / ζ ^ 2) * ⨆ v ∈ Set.Icc u t,
          ENNReal.ofReal (stateDist (pathState v ω) (pathState u ω) ^ 4)) ∂R := by
          refine lintegral_mono fun ω ↦ iSup₂_le fun v hv ↦ ?_
          set x := stateDist (pathState v ω) (pathState u ω)
          have h1 : x ≤ √ζ + √ζ / ζ ^ 2 * x ^ 4 := by
            have h2 : x = √ζ * (x / √ζ) := by field_simp
            have h3 : √ζ / ζ ^ 2 * x ^ 4 = √ζ * (x / √ζ) ^ 4 := by
              rw [div_pow, show √ζ ^ 4 = (√ζ ^ 2) ^ 2 by ring, Real.sq_sqrt hζ.le]
              ring
            rw [h3]
            nlinarith [mul_nonneg hs.le (sq_nonneg (x / √ζ - 1)),
              mul_nonneg hs.le (sq_nonneg ((x / √ζ) ^ 2 - 1))]
          refine (ENNReal.ofReal_le_ofReal h1).trans ?_
          rw [ENNReal.ofReal_add hs.le (by positivity), ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact le_iSup₂_of_le v ⟨hv.1, hv.2.trans (hittingBtwn_le ω)⟩ le_rfl
      _ ≤ ENNReal.ofReal √ζ * ENNReal.ofReal r +
          ENNReal.ofReal (√ζ / ζ ^ 2) * ENNReal.ofReal (C₀ * ζ ^ 2 * r) := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_const, hRF]
          gcongr
      _ = ENNReal.ofReal ((1 + C₀) * √ζ * r) := by
          rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (by positivity)) hs.le) hr)

end Moves

end Incognita.P017
