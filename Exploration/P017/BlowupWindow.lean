/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.Follow
public import Incognita.P017.InvariantSwitch
public import Incognita.P017.LocalPayoff
public import Incognita.P017.ScalingExtend
public import Incognita.P017.ScalingTranslate
public import Incognita.P017.TieLinear

/-! # The payoff of a short window near a tie

Tools for the proof of [INC-P017, Lemma `lem:blowup`].

* `exists_competitor`: Step 2, the competitor, and its law in the units of the window.
* `exists_compact_tie`, `exists_moment_le`, `exists_eventually_postMean_window`: the setting along
  the windows: a compact set of states close to the tie, the second moments, and `(eq:taylor)`.
* `window_payoff_le`: on a path, `ζ^{-3/2}` times the payoff of a window is that of the local game,
  up to an error; `window_average_le` is its mean, for every invariant policy.
* `eventually_gap_le`: the arms outside `J` are behind the leaders by much more than `√ζ_i`.

Draft without `sorry` (not reviewed, namespace `Incognita.Exploration.P017`), used by
`Exploration.P017.Blowup`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval InnerProductSpace

namespace Incognita.Exploration.P017

open Incognita.P017 Incognita.StochasticBandits.LimitGame

section Competitor

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {Q R : Measure (Omega α)}
  {u : I} {ζ : ℝ} {F : Set (Omega α)}

/-- **The competitor** of the proof of [INC-P017, Lemma `lem:blowup`], Step 2: a policy
`Q' ∈ 𝒲^inv` with the law `Q` on `𝓕_u` and outside `F`, that applies `R`, rescaled to the length
`ζ`, to the rewards minus `X̄(u)`. In the units of the window, its law given the past is
`𝒯_b R`, `b = √ζ X̄(u)`. -/
lemma exists_competitor (hQ : IsInvariantPolicy α Q) (hR : IsLimitPolicy α R) (hu : 0 < u)
    (hζ : 0 < ζ) (huζ : (u : ℝ) + ζ ≤ 1) (hF : MeasurableSet[invariantFiltration α u] F) :
    ∃ (N : Kernel (Omega α) (Omega α)) (Q' : Measure (Omega α)), IsMarkovKernel N ∧
      (∀ ω, N ω = translate α (√ζ * empiricalMean u ω) R) ∧ IsInvariantPolicy α Q' ∧
      Q'.trim ((filtration α).le u) = Q.trim ((filtration α).le u) ∧
      Q'.restrict Fᶜ = Q.restrict Fᶜ ∧ Q' F = Q F ∧
      windowLaw Q' u ζ F = N ∘ₘ (ProbabilityTheory.cond Q F) := by
  have := hQ.isLimitPolicy.isProbabilityMeasure
  obtain ⟨S, hS, hSR⟩ := scaling_extend R hR (L := ⟨ζ, hζ.le⟩) hζ
  have hR₁ := isLimitPolicy_rescaleHalfLine hS (t := 1) one_pos
  let z : I := ⟨ζ, hζ.le, by linarith [u.property.1]⟩
  have hz : (0 : I) < z := hζ
  have hzR : rescaleUnit α z (rescaleHalfLine α 1 S) = R := by
    simp only [← hSR, rescaleUnit, rescaleHalfLine]
    rw [Measure.map_map (measurable_rescaleMap _ _) (measurable_rescaleMap _ _)]
    have hcl : ∀ s, unitToHalfLine 1 (unitDilation z s) = unitToHalfLine ⟨ζ, hζ.le⟩ s := fun s ↦
      NNReal.eq (by change (1 : ℝ) * (ζ * s) = ζ * s; ring)
    congr 1
    funext p
    refine Prod.ext (ContinuousMap.ext fun s ↦ ?_) (ContinuousMap.ext fun s ↦ ?_) <;>
      (simp only [rescaleMap, Function.comp_apply, ContinuousMap.smul_apply, NNReal.coe_one,
        ContinuousMap.comp_apply, Real.sqrt_one, inv_one, one_smul, hcl]; rfl)
  let a : C(I, I) := ⟨fun s ↦ min s u, by fun_prop⟩
  let b : C(I, I) := ⟨fun s ↦ ⟨max ((s : ℝ) - u) 0, le_max_right _ _,
    max_le (by linarith [s.property.2, u.property.1]) zero_le_one⟩, by fun_prop⟩
  obtain ⟨N, Q', hN, hNa, hQ', h1, h2, h3⟩ := exists_invariant_switch hQ hR₁ hu hF (a := a)
    (b := b) (fun _ ↦ rfl) fun _ ↦ rfl
  have hg : Measurable (rescaleMap (α := α) ζ (unitDilation z)) := measurable_rescaleMap _ _
  have hQF : Q' F = Q F := by
    rw [← trim_measurableSet_eq ((filtration α).le u) hF.1, h1,
      trim_measurableSet_eq ((filtration α).le u) hF.1]
  refine ⟨N.map (rescaleMap ζ (unitDilation z)), Q', Kernel.IsMarkovKernel.map _ hg, fun ω ↦ ?_,
    hQ', h1, h2, hQF, ?_⟩
  · rw [Kernel.map_apply _ hg, hNa]
    have h := ((scaling_translate hz).2 _ (empiricalMean u ω) hR₁).1
    rw [hzR, mul_comm] at h
    exact h
  have hΨ : Measurable fun p : Omega α × Omega α ↦
      ((p.1.1.comp a + p.2.1.comp b, p.1.2.comp a + p.2.2.comp b) : Omega α) :=
    Continuous.measurable (by fun_prop)
  rw [windowLaw, ProbabilityTheory.cond, ProbabilityTheory.cond, hQF, h3,
    Measure.map_smul _ (measurable_windowMap u ζ).aemeasurable,
    Measure.map_map (measurable_windowMap u ζ) hΨ, Measure.comp_smul,
    ← Measure.map_comp _ _ hg, ← Measure.snd_compProd, Measure.snd,
    Measure.map_map hg measurable_snd]
  congr 1
  refine Measure.map_congr (Measure.ae_compProd_of_ae_ae
    (measurableSet_eq_fun ((measurable_windowMap u ζ).comp hΨ) (hg.comp measurable_snd))
      (ae_of_all _ fun ω ↦ ?_))
  have hT := Incognita.P001.isLimitPolicy_translate hR₁ (empiricalMean u ω)
  rw [hNa]
  filter_upwards [hT.ae_mem] with p hp
  have hbs : ∀ s, b (windowTime u ζ s) = unitDilation z s := fun s ↦ Subtype.ext (by
    change max ((windowTime u ζ s : ℝ) - u) 0 = ζ * s
    rw [coe_windowTime hζ.le huζ, add_sub_cancel_left,
      max_eq_left (mul_nonneg hζ.le s.property.1)])
  have hbu : b u = 0 := Subtype.ext (by simp [b])
  have has : ∀ s, a (windowTime u ζ s) = u := fun s ↦ min_eq_right (le_windowTime hζ.le huζ s)
  have hau : a u = u := min_self u
  refine Prod.ext (ContinuousMap.ext fun s ↦ ?_) (ContinuousMap.ext fun s ↦ ?_)
  · simp [windowMap, rescaleMap, hbs, hbu, has, hau, hp.1]
  · simp [windowMap, rescaleMap, hbs, hbu, has, hau, hp.2.2.1]

end Competitor

section Setting

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {Q : Measure (Omega α)}
  {ρ : Measure (α → ℝ)} {s₀ : (α → ℝ) × (α → ℝ)} {J : Finset α} {ζ : ℕ → ℝ} {u : ℕ → I}
  {F : ℕ → Set (Omega α)}

omit [Nontrivial α] [DecidableEq α] in
/-- The states at the start of the windows are close to `s₀`. -/
lemma eventually_stateDist_le (hwin : IsTieWindows Q ρ s₀ J ζ u F) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ ω ∈ F i, stateDist (pathState (u i) ω) s₀ ≤ δ :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ).mono fun i hi ω hω ↦
    (hwin.stateDist_le i ω hω).trans hi.le

omit [Nontrivial α] in
/-- A compact set of states close to the tie `s₀`, that contains the states at the start of the
windows, up to an event of probability `0`. -/
lemma exists_compact_tie (hQ : IsLimitPolicy α Q) (hs₀ : s₀ ∈ stateSpace α)
    (hwin : IsTieWindows Q ρ s₀ J ζ u F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (𝒦 : Set ((α → ℝ) × (α → ℝ))) (η : ℝ), 𝒦 ⊆ stateSpace α ∧ IsCompact 𝒦 ∧ 0 < η ∧
      (∀ s ∈ 𝒦, ∀ k, η ≤ s.2 k / 4) ∧ (∀ s ∈ closeStates 𝒦 η, stateDist s s₀ ≤ δ) ∧
      ∀ᶠ i in atTop, ∃ G ⊆ F i, MeasurableSet[invariantFiltration α (u i)] G ∧
        (∀ ω ∈ G, pathState (u i) ω ∈ 𝒦) ∧ Q G ≠ 0 ∧
        ProbabilityTheory.cond Q G = ProbabilityTheory.cond Q (F i) := by
  obtain ⟨𝒦, h𝒦, hcov⟩ := exists_compact_states α
  obtain ⟨n, hn⟩ := hcov s₀ hs₀
  obtain ⟨h1, h2, η, hη, h3⟩ := h𝒦 n
  obtain ⟨δ', hδ', h4⟩ := Metric.mem_nhdsWithin_iff.1 hn
  have hcont : Continuous fun s : (α → ℝ) × (α → ℝ) ↦ stateDist s s₀ := by
    unfold stateDist; fun_prop
  have hK : IsCompact (𝒦 n ∩ {s | stateDist s s₀ ≤ δ / 2}) :=
    h2.inter_right (isClosed_le hcont continuous_const)
  refine ⟨_, min η (δ / 2), Set.inter_subset_left.trans h1, hK, lt_min hη (half_pos hδ),
    fun s hs k ↦ (min_le_left _ _).trans (h3 s hs.1 k), ?_, ?_⟩
  · rintro s ⟨-, s', hs', hd⟩
    have h5 : stateDist s s₀ ≤ stateDist s s' + stateDist s' s₀ := by
      simp only [stateDist_eq_dist]; exact dist_triangle _ _ _
    linarith [hd.trans (min_le_right _ _), hs'.2.out]
  have hpos : ∀ᶠ i : ℕ in atTop, ∀ k, 1 / ((i : ℝ) + 1) < s₀.2 k := eventually_all.2 fun k ↦
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (hs₀.2.1 k)
  filter_upwards [eventually_stateDist_le hwin (half_pos hδ),
    eventually_stateDist_le hwin (half_pos hδ'), hpos] with i h5 h6 h7
  have hG : (F i ∩ pathState (u i) ⁻¹' (𝒦 n ∩ {s | stateDist s s₀ ≤ δ / 2}) : Set (Omega α))
      =ᵐ[Q] F i := by
    filter_upwards [hQ.ae_mem] with ω hω
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, h4 ⟨?_, ?_⟩, h5 ω h⟩⟩
    · exact ((dist_eq_norm _ _).trans_le (norm_sub_le_stateDist _ s₀)).trans_lt
        ((h6 ω h).trans_lt (half_lt_self hδ'))
    · refine pathState_mem_stateSpace (hwin.start_pos i) hω.2 fun k ↦ ?_
      have h8 := (abs_le.1 ((abs_sub_le_stateDist (pathState (u i) ω) s₀ k).2.trans
        (hwin.stateDist_le i ω h))).1
      change -_ ≤ ω.2 (u i) k - s₀.2 k at h8
      linarith [h7 k]
  refine ⟨_, Set.inter_subset_left, (hwin.measurableSet i).inter
    (measurable_pathState_invariantFiltration (u i) hK.isClosed.measurableSet), fun ω hω ↦ hω.2,
    (measure_congr hG).trans_ne (hwin.measure_pos i).ne', ?_⟩
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hG,
    Measure.restrict_congr_set hG]

/-- The second moments on the windows are bounded, for all the invariant policies. -/
lemma exists_moment_le (hs₀ : s₀ ∈ stateSpace α) (hwin : IsTieWindows Q ρ s₀ J ζ u F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ G ⊆ F i, MeasurableSet[invariantFiltration α (u i)] G →
      ∀ R, IsInvariantPolicy α R → R G ≠ 0 →
        Integrable (fun ω : Omega α ↦
            1 + ‖(windowMap (u i) (ζ i) ω).1‖ ^ 2 + empiricalMean (u i) ω ^ 2)
          (ProbabilityTheory.cond R G) ∧
        ∫ ω, (1 + ‖(windowMap (u i) (ζ i) ω).1‖ ^ 2 + empiricalMean (u i) ω ^ 2)
          ∂ProbabilityTheory.cond R G ≤ C := by
  obtain ⟨C, hC⟩ := exists_setLIntegral_window_le α
  set t₀ := ∑ k, s₀.2 k
  have ht₀ : 0 < t₀ := Finset.sum_pos (fun k _ ↦ hs₀.2.1 k) Finset.univ_nonempty
  have hK : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨1 + C + 2 / t₀, by positivity, ?_⟩
  filter_upwards [eventually_stateDist_le hwin (δ := t₀ / 2 / Fintype.card α) (by positivity)]
    with i hi G hGF hG R hR hG0
  have := hR.isLimitPolicy.isProbabilityMeasure
  have hGm := (invariantFiltration α).le _ _ hG
  have hu : t₀ / 2 ≤ u i := by
    obtain ⟨ω, hωG, -, hω⟩ := ((frequently_ae_mem_iff.2 hG0).and_eventually
      hR.isLimitPolicy.ae_mem).exists
    have h1 := (abs_sub_sum_clock_le hω (u i) s₀).trans
      (mul_le_mul_of_nonneg_left (hi ω (hGF hωG)) hK.le)
    rw [mul_div_cancel₀ _ hK.ne'] at h1
    linarith [(abs_le.1 h1).1]
  have hcond := ProbabilityTheory.cond_isProbabilityMeasure hG0
  -- from the lower integrals on `G` to the means given `G`
  have key : ∀ (f : Omega α → ℝ) (D : ℝ), Measurable f → (∀ ω, 0 ≤ f ω) → 0 ≤ D →
      ∫⁻ ω in G, ENNReal.ofReal (f ω) ∂R ≤ ENNReal.ofReal D * R G →
      Integrable f (ProbabilityTheory.cond R G) ∧ ∫ ω, f ω ∂ProbabilityTheory.cond R G ≤ D :=
    fun f D hf hf0 hD h ↦ by
      have h2 : ∫⁻ ω, ENNReal.ofReal (f ω) ∂ProbabilityTheory.cond R G ≤ ENNReal.ofReal D := by
        rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul,
          ENNReal.inv_mul_le_iff hG0 (measure_ne_top R G), mul_comm]
        exact h
      have h3 : Integrable f (ProbabilityTheory.cond R G) := ⟨hf.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).2 (h2.trans_lt ENNReal.ofReal_lt_top)⟩
      refine ⟨h3, (ENNReal.ofReal_le_ofReal_iff hD).1 ?_⟩
      rwa [ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ hf0)]
  have hw := hC R hR (u i) (ζ i) (hwin.start_pos i) (hwin.length_pos i)
    (by linarith [hwin.end_lt_one i]) G hG
  obtain ⟨h1, h2⟩ := key (fun ω : Omega α ↦ ‖(windowMap (u i) (ζ i) ω).1‖ ^ 2) C
    ((measurable_windowMap (α := α) (u i) (ζ i)).fst.norm.pow_const 2)
    (fun _ ↦ sq_nonneg _) C.coe_nonneg (by simpa using hw.1)
  obtain ⟨h3, h4⟩ := key _ (2 / t₀) ((measurable_empiricalMean (u i)).pow_const 2)
    (fun _ ↦ sq_nonneg _) (by positivity) (hw.2.trans_le (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (by rw [div_le_div_iff₀ (by linarith) ht₀]; linarith)) le_rfl))
  refine ⟨((integrable_const _).add h1).add h3, ?_⟩
  refine (integral_add ((integrable_const _).add h1) h3).trans_le (add_le_add
    ((integral_add (integrable_const _) h1).trans_le (add_le_add ?_ h2)) h4)
  simp

omit [DecidableEq α] in
/-- **The posterior means along the windows**, `(eq:taylor)`: when the state at the time
`u_i + ζ_i s` is close to `s₀`, the error is small with respect to `1 + |χ|² + X̄(u_i)²`. -/
lemma exists_eventually_postMean_window [IsFiniteMeasure ρ] (hρ : IsExchangeablePrior ρ)
    (hs₀ : s₀ ∈ stateSpace α) (hwin : IsTieWindows Q ρ s₀ J ζ u F) :
    ∃ c : α → ℝ, ∀ θ > 0, ∃ δ > 0, ∀ᶠ i in atTop, ∀ ω ∈ F i, ω.2 ∈ allocations α → ∀ r s : I,
      stateDist (pathState (windowTime (u i) (ζ i) s) ω) s₀ ≤ δ → ∀ k,
      |(√(ζ i))⁻¹ * (postMean ρ (windowTime (u i) (ζ i) r)
          (pathState (windowTime (u i) (ζ i) s) ω) k - postMean ρ (u i) (pathState (u i) ω) k) -
        ∑ l, (⟪stateVector ρ s₀ k, stateVector ρ s₀ l⟫_ℝ + c l) *
          (windowMap (u i) (ζ i) ω).1 s l| ≤
        θ * (1 + ‖(windowMap (u i) (ζ i) ω).1‖ ^ 2 + empiricalMean (u i) ω ^ 2) := by
  obtain ⟨c, hc⟩ := exists_abs_postMean_window_sub_le hρ hs₀
  refine ⟨c, fun θ hθ ↦ ?_⟩
  obtain ⟨δ, hδ, C, hC, h⟩ := hc (θ / 2) (half_pos hθ)
  have hsq : Tendsto (fun i ↦ C * √(ζ i)) atTop (𝓝 0) := by
    have h1 : Continuous fun x : ℝ ↦ C * √x := by fun_prop
    simpa [Function.comp_def] using (h1.tendsto 0).comp hwin.tendsto_length
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_stateDist_le hwin hδ, hwin.tendsto_length.eventually_lt_const hδ,
    hsq.eventually_lt_const (show 0 < θ / 4 by positivity)] with i h1 h2 h3 ω hω hω' r s hs k
  have huζ : (u i : ℝ) + ζ i ≤ 1 := by linarith [hwin.end_lt_one i]
  have hζ := hwin.length_pos i
  refine (h ω hω' (u i) (windowTime (u i) (ζ i) r) s (ζ i) (hwin.start_pos i) hζ h2.le huζ
    (le_windowTime hζ.le huζ r) (by
      rw [coe_windowTime hζ.le huζ]; nlinarith [r.property.2]) (h1 ω hω) hs k).trans ?_
  set N := ‖(windowMap (u i) (ζ i) ω).1‖
  set A := |empiricalMean (u i) ω| with hA
  rw [← sq_abs (empiricalMean (u i) ω), ← hA, ← mul_assoc]
  have h4 : C * √(ζ i) * (1 + A) ≤ θ / 4 * (2 * (1 + A ^ 2)) := by
    gcongr
    nlinarith [sq_nonneg (A - 1)]
  nlinarith [sq_nonneg (N - 1), sq_nonneg N, sq_nonneg A]

end Setting

section Payoff

variable {α : Type*} [Fintype α] {u : I} {ζ : ℝ} {ω : Omega α}

/-- The integral against a clock on a window, in the units of the window, when the integrand is
approximately linear in the rewards. -/
lemma abs_setIntegral_window_sub_le (hζ : 0 < ζ) (huζ : (u : ℝ) + ζ ≤ 1)
    (hω : ω.2 ∈ allocations α) (hω' : (windowMap u ζ ω).2 ∈ allocations α) (k : α) (r : I)
    {f : I → ℝ} (hf : Continuous f) {c g e : ℝ} (he : 0 ≤ e) {B : α → ℝ}
    (h : ∀ s ∈ Set.Ioc 0 r, |(√ζ)⁻¹ * (f (windowTime u ζ s) - c) - g -
      ∑ l, B l * (windowMap u ζ ω).1 s l| ≤ e) :
    |(ζ * √ζ)⁻¹ * ∫ v in Set.Ioc u (windowTime u ζ r), (f v - c) ∂clockMeasure ω.2 k -
      g * (windowMap u ζ ω).2 r k - ∑ l, B l * ∫ s in Set.Ioc 0 r, (windowMap u ζ ω).1 s l
        ∂clockMeasure (windowMap u ζ ω).2 k| ≤ e := by
  set W := windowMap u ζ ω
  have hfin : IsFiniteMeasure (clockMeasure W.2 k) :=
    isFiniteMeasure_of_le _ (clockMeasure_le_volume hω' k)
  have hi : ∀ {φ : I → ℝ}, Continuous φ → IntegrableOn φ (Set.Ioc 0 r) (clockMeasure W.2 k) :=
    fun {φ} hφ ↦ (hφ.integrableOn_Icc (a := 0) (b := r)).mono_set Set.Ioc_subset_Icc_self
  have hf' : Continuous fun s ↦ (√ζ)⁻¹ * (f (windowTime u ζ s) - c) := by fun_prop
  have hg : g * W.2 r k = ∫ _ in Set.Ioc 0 r, g ∂clockMeasure W.2 k := by
    rw [setIntegral_const, measureReal_def, clockMeasure_Ioc (hω'.1 k), hω'.2.1, Pi.zero_apply,
      sub_zero, ENNReal.toReal_ofReal (by
        simpa [hω'.2.1] using hω'.1 k (unitInterval.nonneg' (t := r))), smul_eq_mul,
      mul_comm]
  rw [setIntegral_clockMeasure_windowMap hζ huζ hω hω' k r (f := fun v ↦ f v - c)
    (hf.sub continuous_const), hg]
  have hs : ∀ x : ℝ, (ζ * √ζ)⁻¹ * (ζ * x) = (√ζ)⁻¹ * x := fun x ↦ by field_simp
  simp only [← integral_const_mul, hs]
  rw [← integral_finsetSum _ fun l _ ↦ hi (by fun_prop),
    ← integral_sub (hi hf') (hi continuous_const),
    ← integral_sub (hi (by fun_prop)) (hi (by fun_prop))]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun s hs ↦
    (Real.norm_eq_abs _).trans_le (h s hs)).trans
    (mul_le_of_le_one_right he ?_)
  exact (measureReal_mono (Set.subset_univ _)).trans ((ENNReal.toReal_mono (by simp)
    (clockMeasure_le_volume hω' k _)).trans (by simp))

/-- **The payoff of a window**: `ζ^{-3/2} ∑_k ∫ (m_k - c) dτ_k`, up to the exit time `κ`, is the
payoff of the local game, minus `A` times the time spent outside `J`, up to an error; the arms
outside `J` can only decrease it. -/
lemma window_payoff_le [Nonempty α] [DecidableEq α] (hζ : 0 < ζ) (huζ : (u : ℝ) + ζ ≤ 1)
    (hω : ω.2 ∈ allocations α)
    (hω' : (windowMap u ζ ω).2 ∈ allocations α) (r : I) {f : α → I → ℝ} (hf : ∀ k, Continuous (f k))
    {J : Finset α} {κ : I} (hκ : κ ∈ Set.Icc u (windowTime u ζ r)) {c θ A C₁ C₂ N : ℝ} {g : α → ℝ}
    {B : α → α → ℝ} (hθ : 0 < θ) (hN : 1 + ‖(windowMap u ζ ω).1‖ ^ 2 ≤ N) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂)
    (h : κ = windowTime u ζ r → ∀ s ∈ Set.Ioc 0 r, ∀ k, |(√ζ)⁻¹ * (f k (windowTime u ζ s) - c) -
      g k - ∑ l, B k l * (windowMap u ζ ω).1 s l| ≤ θ * N)
    (hgJ : ∀ k ∈ J, |g k| ≤ θ) (hgJ' : ∀ k ∉ J, g k ≤ -A)
    (hb : ∀ k, ∀ v ∈ Set.Ioc u κ, |f k v - c| ≤ C₁) (hζθ : 1 + θ⁻¹ ≤ (√ζ)⁻¹)
    {H : Omega α → ℝ} (hH : H = fun p ↦ ∑ k, ∑ l, B k l * ∫ s in Set.Ioc 0 r, p.1 s l
      ∂clockMeasure p.2 k - A * ∑ k ∈ Jᶜ, p.2 r k)
    (hHb : |H (windowMap u ζ ω)| ≤ C₂ * (1 + ‖(windowMap u ζ ω).1‖)) :
    let P := (ζ * √ζ)⁻¹ * ∑ k, ∫ v in Set.Ioc u κ, (f k v - c) ∂clockMeasure ω.2 k
    let E := (Fintype.card α + 1 + C₂) * (θ * N) +
      (C₁ + C₂) * (if κ < windowTime u ζ r then (√ζ)⁻¹ else 0)
    P ≤ H (windowMap u ζ ω) + E ∧
      ((∀ k ∉ J, (windowMap u ζ ω).2 r k = 0) → H (windowMap u ζ ω) - E ≤ P) := by
  intro P E
  set W := windowMap u ζ ω
  have hN1 : 1 ≤ N := (le_add_of_nonneg_right (sq_nonneg _)).trans hN
  have hsζ : 0 < √ζ := Real.sqrt_pos.2 hζ
  have hW0 : ∀ k, 0 ≤ W.2 r k := fun k ↦ by
    simpa [hω'.2.1] using hω'.1 k (unitInterval.nonneg' (t := r))
  rcases hκ.2.lt_or_eq with hlt | heq
  · -- after an exit, the payoffs are bounded
    have hE : E = (Fintype.card α + 1 + C₂) * (θ * N) + (C₁ + C₂) * (√ζ)⁻¹ := by
      simp only [E, hlt, ite_true]
    have hP : |P| ≤ C₁ * (√ζ)⁻¹ := by
      have h1 : |∑ k, ∫ v in Set.Ioc u κ, (f k v - c) ∂clockMeasure ω.2 k| ≤ C₁ * ζ := by
        calc _ ≤ ∑ k, C₁ * (ω.2 κ k - ω.2 u k) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
              have : IsFiniteMeasure (clockMeasure ω.2 k) :=
                isFiniteMeasure_of_le _ (clockMeasure_le_volume hω k)
              refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun v hv ↦
                (Real.norm_eq_abs _).trans_le (hb k v hv)).trans_eq ?_
              rw [measureReal_def, clockMeasure_Ioc (hω.1 k), ENNReal.toReal_ofReal
                (sub_nonneg.2 (hω.1 k hκ.1))]
          _ = C₁ * ((κ : ℝ) - u) := by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib, hω.2.2, hω.2.2]
          _ ≤ _ := by
              have h2 : (κ : ℝ) ≤ windowTime u ζ r := hκ.2
              rw [coe_windowTime hζ.le huζ] at h2
              gcongr
              nlinarith [r.property.2]
      rw [abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ (ζ * √ζ)⁻¹ * (C₁ * ζ) := by gcongr
        _ = _ := by field_simp
    have hH' : |H W| ≤ C₂ * (θ * N) + C₂ * (√ζ)⁻¹ := by
      refine hHb.trans ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hC₂
      have h1 : ‖W.1‖ ≤ θ * ‖W.1‖ ^ 2 + θ⁻¹ := by
        have : 0 ≤ (θ * ‖W.1‖ - 1) ^ 2 * θ⁻¹ := by positivity
        have h2 : (θ * ‖W.1‖ - 1) ^ 2 * θ⁻¹ = θ * ‖W.1‖ ^ 2 - 2 * ‖W.1‖ + θ⁻¹ := by
          field_simp; ring
        linarith [norm_nonneg W.1]
      linarith [mul_le_mul_of_nonneg_left hN hθ.le]
    have h3 : 0 ≤ (Fintype.card α + 1 : ℝ) * (θ * N) := by positivity
    have h4 := abs_le.1 hP
    have h5 := abs_le.1 hH'
    rw [hE]
    exact ⟨by linarith, fun _ ↦ by linarith⟩
  · have hE : E = (Fintype.card α + 1 + C₂) * (θ * N) := by simp [E, heq]
    have h1 : |P - ∑ k, g k * W.2 r k - ∑ k, ∑ l, B k l * ∫ s in Set.Ioc 0 r, W.1 s l
        ∂clockMeasure W.2 k| ≤ Fintype.card α * (θ * N) := by
      simp only [P, heq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦
        abs_setIntegral_window_sub_le hζ huζ hω hω' k r (hf k) (by positivity)
          fun s hs ↦ h heq s hs k).trans_eq (by simp))
    have h2 : ∑ k ∈ J, W.2 r k ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg hW0).trans ((hω'.2.2 r).trans_le r.property.2)
    have h3 : |∑ k ∈ J, g k * W.2 r k| ≤ θ * N := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk ↦
        (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hgJ k hk) (abs_nonneg _))).trans ?_)
      simp only [abs_of_nonneg (hW0 _), ← Finset.mul_sum]
      gcongr
      exact h2.trans hN1
    have h4 := Finset.sum_add_sum_compl J fun k ↦ g k * W.2 r k
    have h5 : 0 ≤ C₂ * (θ * N) := by positivity
    have h6 := abs_le.1 h1
    have h7 := abs_le.1 h3
    have h8 : H W = ∑ k, ∑ l, B k l * ∫ s in Set.Ioc 0 r, W.1 s l ∂clockMeasure W.2 k -
        A * ∑ k ∈ Jᶜ, W.2 r k := by rw [hH]
    rw [hE, h8]
    refine ⟨?_, fun h0 ↦ ?_⟩
    · have h9 : ∑ k ∈ Jᶜ, g k * W.2 r k ≤ -(A * ∑ k ∈ Jᶜ, W.2 r k) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun k hk ↦ (mul_le_mul_of_nonneg_right
          (hgJ' k (Finset.mem_compl.1 hk)) (hW0 k)).trans_eq (neg_mul _ _)
      linarith
    · have h9 : ∑ k ∈ Jᶜ, g k * W.2 r k = 0 := Finset.sum_eq_zero fun k hk ↦ by
        rw [h0 k (Finset.mem_compl.1 hk), mul_zero]
      have h10 : ∑ k ∈ Jᶜ, W.2 r k = 0 := Finset.sum_eq_zero fun k hk ↦
        h0 k (Finset.mem_compl.1 hk)
      rw [h10]
      linarith

end Payoff

section Average

variable {α : Type*} [Fintype α] [Nontrivial α] {ρ : Measure (α → ℝ)} [IsFiniteMeasure ρ]
  {s₀ : (α → ℝ) × (α → ℝ)}

/-- The posterior means are continuous along a path, after a time `u` at which all the clocks are
positive. -/
lemma continuous_postMean_pathState (hρ : IsExchangeablePrior ρ) {u : I} (hu : 0 < u) {ω : Omega α}
    (hω : ω.2 ∈ allocations α) (hst : pathState u ω ∈ stateSpace α) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (k : α) :
    Continuous fun v ↦ postMean ρ t (pathState (max u v) ω) k := by
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  have hv : 0 < max u v := hu.trans_le (le_max_left _ _)
  have h1 : ContinuousAt (fun v ↦ (t, pathState (max u v) ω)) v :=
    continuousAt_const.prodMk (ContinuousAt.comp (g := fun v ↦ pathState v ω)
      (f := fun v ↦ max u v) (continuousAt_pathState ω hv) (by fun_prop))
  exact ContinuousAt.comp (g := fun x : ℝ × (α → ℝ) × (α → ℝ) ↦ postMean ρ x.1 x.2 k)
    (f := fun v ↦ (t, pathState (max u v) ω)) (gauss_smooth hρ ht (pathState_mem_stateSpace hv hω
      fun k ↦ (hst.2.1 k).trans_le (hω.1 k (le_max_left _ _))) k).1.1.continuousAt h1

/-- The arms that are not leaders at `s₀` are behind the leaders at the start of the windows, by
much more than `√ζ_i`. -/
lemma eventually_gap_le (hρ : IsExchangeablePrior ρ) (hs₀ : s₀ ∈ stateSpace α)
    {Q : Measure (Omega α)} {J : Finset α} {ζ : ℕ → ℝ} {u : ℕ → I} {F : ℕ → Set (Omega α)}
    (hwin : IsTieWindows Q ρ s₀ J ζ u F) {j k : α} (hj : j ∈ leaders ρ s₀)
    (hk : k ∉ leaders ρ s₀) (A : ℝ) :
    ∀ᶠ i in atTop, ∀ ω ∈ F i, ω.2 ∈ allocations α →
      (√(ζ i))⁻¹ * (postMean ρ (u i) (pathState (u i) ω) k -
        postMean ρ (u i) (pathState (u i) ω) j) ≤ -A := by
  set t₀ := ∑ l, s₀.2 l
  have ht₀ : t₀ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨Finset.sum_pos (fun k _ ↦ hs₀.2.1 k) Finset.univ_nonempty, hs₀.2.2⟩
  obtain ⟨j', hj'⟩ := not_forall.1 hk
  have hgap : postMean ρ t₀ s₀ k - postMean ρ t₀ s₀ j < 0 :=
    sub_neg.2 ((not_le.1 hj').trans_le (hj j'))
  obtain ⟨d, hd, hd'⟩ := exists_between hgap
  have hcont : ContinuousAt (fun x : ℝ × (α → ℝ) × (α → ℝ) ↦
      postMean ρ x.1 x.2 k - postMean ρ x.1 x.2 j) (t₀, s₀) :=
    (gauss_smooth hρ ht₀ hs₀ k).1.1.continuousAt.sub (gauss_smooth hρ ht₀ hs₀ j).1.1.continuousAt
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_lt_const hd)
  have hK : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  have hsq : Tendsto (fun i ↦ A * √(ζ i)) atTop (𝓝 0) := by
    have h1 : Continuous fun x : ℝ ↦ A * √x := by fun_prop
    simpa [Function.comp_def] using (h1.tendsto 0).comp hwin.tendsto_length
  filter_upwards [eventually_stateDist_le hwin (δ := δ / 2 / Fintype.card α) (by positivity),
    hsq.eventually_lt_const (neg_pos.2 hd')] with i h1 h2 ω hω hω'
  have hsζ : 0 < √(ζ i) := Real.sqrt_pos.2 (hwin.length_pos i)
  have h3 : stateDist (pathState (u i) ω) s₀ < δ := (h1 ω hω).trans_lt
    ((div_le_self (by positivity) hK).trans_lt (half_lt_self hδ))
  have h4 : |(u i : ℝ) - t₀| < δ := ((abs_sub_sum_clock_le hω' (u i) s₀).trans
    (mul_le_mul_of_nonneg_left (h1 ω hω) (by positivity))).trans_lt (by
      rw [mul_div_cancel₀ _ (by positivity)]; exact half_lt_self hδ)
  have h5 := hδ' (y := ((u i : ℝ), pathState (u i) ω)) (max_lt h4
    (((dist_eq_norm _ _).trans_le (norm_sub_le_stateDist _ s₀)).trans_lt h3))
  rw [inv_mul_le_iff₀ hsζ]
  linarith

variable [DecidableEq α] {R : Measure (Omega α)} {𝒦 : Set ((α → ℝ) × (α → ℝ))} {η m : ℝ} {u : I}
  {ζ : ℝ} {G : Set (Omega α)} {J : Finset α} {j₀ : α} {C₁ C₂ C₃ θ A x : ℝ} {B : α → α → ℝ}

/-- **The mean of the payoff of a window**, for an invariant policy `R` given an event `G` at the
time `u`: `ζ^{-3/2}` times the payoff of the window is that of the local game. -/
lemma window_average_le (hρ : IsExchangeablePrior ρ) (hR : IsInvariantPolicy α R)
    (h𝒦 : 𝒦 ⊆ stateSpace α) (hKG : IsClosed (closeStates 𝒦 η)) (h𝒦c : IsClosed 𝒦) (hη : 0 ≤ η)
    (hu : 0 < u) (hζ : 0 < ζ) (huζ : (u : ℝ) + ζ ≤ 1) {r : I}
    (hG : MeasurableSet[invariantFiltration α u] G) (hGK : ∀ ω ∈ G, pathState u ω ∈ 𝒦)
    (hG0 : R G ≠ 0) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hθ : 0 < θ)
    (hb : ∀ s ∈ closeStates 𝒦 η, ∀ (t : ℝ) (k : α), |postMean ρ t s k| ≤ C₁)
    (hlin : ∀ ω ∈ G, ω.2 ∈ allocations α → ∀ s,
      pathState (windowTime u ζ s) ω ∈ closeStates 𝒦 η → ∀ k,
      |(√ζ)⁻¹ * (postMean ρ (windowTime u ζ r) (pathState (windowTime u ζ s) ω) k -
        postMean ρ u (pathState u ω) k) - ∑ l, B k l * (windowMap u ζ ω).1 s l| ≤
          θ * (1 + ‖(windowMap u ζ ω).1‖ ^ 2 + empiricalMean u ω ^ 2))
    (hgJ : ∀ ω ∈ G, ω.2 ∈ allocations α → ∀ k ∈ J,
      |(√ζ)⁻¹ * (postMean ρ u (pathState u ω) k - postMean ρ u (pathState u ω) j₀)| ≤ θ)
    (hgJ' : ∀ ω ∈ G, ω.2 ∈ allocations α → ∀ k ∉ J,
      (√ζ)⁻¹ * (postMean ρ u (pathState u ω) k - postMean ρ u (pathState u ω) j₀) ≤ -A)
    (hζθ : 1 + θ⁻¹ ≤ (√ζ)⁻¹) {H : Omega α → ℝ}
    (hH : H = fun p ↦ ∑ k, ∑ l, B k l * ∫ s in Set.Ioc 0 r, p.1 s l
      ∂clockMeasure p.2 k - A * ∑ k ∈ Jᶜ, p.2 r k)
    (hHb : ∀ p : Omega α, p.2 ∈ allocations α → |H p| ≤ C₂ * (1 + ‖p.1‖))
    (hHi : ∀ R, IsLimitPolicy α R → Integrable H R)
    (hN : Integrable (fun ω : Omega α ↦ 1 + ‖(windowMap u ζ ω).1‖ ^ 2 + empiricalMean u ω ^ 2)
      (ProbabilityTheory.cond R G))
    (hN' : ∫ ω, (1 + ‖(windowMap u ζ ω).1‖ ^ 2 + empiricalMean u ω ^ 2)
      ∂ProbabilityTheory.cond R G ≤ C₃)
    (hx : R.real (G ∩ {ω | hittingBtwn pathState (closeStates 𝒦 η)ᶜ u (windowTime u ζ r) ω <
      windowTime u ζ r}) ≤ x * R.real G) :
    let P := fun ω : Omega α ↦ ∑ k, ∫ v in Set.Ioc u
      (hittingBtwn pathState (closeStates 𝒦 η)ᶜ u (windowTime u ζ r) ω),
        (postMean ρ (windowTime u ζ r) (pathState v ω) k -
          𝒦.indicator (fun s ↦ postMean ρ u s j₀) (pathState u ω)) ∂clockMeasure ω.2 k
    let E := (Fintype.card α + 1 + C₂) * (θ * C₃) + (2 * C₁ + C₂) * ((√ζ)⁻¹ * x)
    (ζ * √ζ)⁻¹ * ∫ ω, P ω ∂ProbabilityTheory.cond R G ≤ ∫ p, H p ∂windowLaw R u ζ G + E ∧
      ((∀ᵐ p ∂windowLaw R u ζ G, ∀ k ∉ J, p.2 r k = 0) →
        ∫ p, H p ∂windowLaw R u ζ G - E ≤
          (ζ * √ζ)⁻¹ * ∫ ω, P ω ∂ProbabilityTheory.cond R G) := by
  intro P E
  have := hR.isLimitPolicy.isProbabilityMeasure
  have := ProbabilityTheory.cond_isProbabilityMeasure hG0
  have hGm := (invariantFiltration α).le _ _ hG
  set T := windowTime u ζ r
  set κ : Omega α → I := hittingBtwn pathState (closeStates 𝒦 η)ᶜ u T
  set c : (α → ℝ) × (α → ℝ) → ℝ := 𝒦.indicator fun s ↦ postMean ρ u s j₀
  set W : Omega α → Omega α := windowMap u ζ
  set N : Omega α → ℝ := fun ω ↦ 1 + ‖(W ω).1‖ ^ 2 + empiricalMean u ω ^ 2
  have huT : u ≤ T := le_windowTime hζ.le huζ r
  have hT : (T : ℝ) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨(unitInterval.coe_pos.2 hu).trans_le huT, T.property.2⟩
  have hκ : ∀ ω, κ ω ∈ Set.Icc u T := hittingBtwn_mem_Icc huT
  have hκm : ∀ v ≤ T, MeasurableSet[invariantFiltration α v] {ω | κ ω < v} := fun v hv ↦
    measurableSet_hittingBtwn_lt hKG hu hv
  have hcG : ∀ ω ∈ G, c (pathState u ω) = postMean ρ u (pathState u ω) j₀ := fun ω hω ↦
    Set.indicator_of_mem (hGK ω hω) _
  have hsub := subset_closeStates h𝒦 hη
  have hcb : ∀ s, |c s| ≤ C₁ := fun s ↦ by
    by_cases hs : s ∈ 𝒦
    · simpa [c, hs] using hb s (hsub hs) u j₀
    · simpa [c, hs] using hC₁
  have hGv : ∀ ω ∈ G, ∀ v ∈ Set.Ioc u (κ ω), pathState v ω ∈ closeStates 𝒦 η := fun ω _ v hv ↦
    pathState_mem_of_le_hittingBtwn hKG hv
  have hlaw := isLimitPolicy_windowLaw hR.isLimitPolicy hζ huζ hG.1 hG0
  have hWm : Measurable W := measurable_windowMap u ζ
  have hae : ∀ᵐ ω ∂ProbabilityTheory.cond R G, ω ∈ G ∧ ω.2 ∈ allocations α ∧
      (W ω).2 ∈ allocations α := by
    filter_upwards [ProbabilityTheory.ae_cond_mem hGm,
      (ProbabilityTheory.cond_absolutelyContinuous (μ := R) (s := G)).ae_le hR.isLimitPolicy.ae_mem,
      ae_of_ae_map hWm.aemeasurable hlaw.ae_mem] with ω h1 h2 h3
    exact ⟨h1, h2.2, h3.2⟩
  have hPi : Integrable P (ProbabilityTheory.cond R G) := by
    refine Integrable.smul_measure (integrable_finsetSum _ fun k _ ↦ ?_)
      (ENNReal.inv_ne_top.2 hG0)
    obtain ⟨ν, hν, hνa, -, hνi⟩ := exists_window_measure hR hG hκ hκm k
    refine (hνi (fun p ↦ postMean ρ T (pathState p.2 p.1) k - c (pathState u p.1)) (.of_bound
      (((measurable_postMean _ k).comp measurable_pathState_joint).sub
        (((measurable_postMean _ j₀).indicator h𝒦c.measurableSet).comp
          (measurable_pathState_joint.comp (measurable_fst.prodMk
            measurable_const)))).aestronglyMeasurable (C₁ + C₁) (hνa.mono fun p hp ↦ ?_))).1
    exact (norm_sub_le _ _).trans (add_le_add (hb _ (hGv _ hp.1 _ hp.2.2) _ _) (hcb _))
  have hHW : Integrable (fun ω ↦ H (W ω)) (ProbabilityTheory.cond R G) :=
    (hHi _ hlaw).comp_measurable hWm
  have hHint : ∫ p, H p ∂windowLaw R u ζ G = ∫ ω, H (W ω) ∂ProbabilityTheory.cond R G :=
    integral_map hWm.aemeasurable (hHi _ hlaw).1
  -- the mean of the error
  set e : Omega α → ℝ := fun ω ↦ (Fintype.card α + 1 + C₂) * (θ * N ω) +
    (2 * C₁ + C₂) * (if κ ω < T then (√ζ)⁻¹ else 0)
  have hS : MeasurableSet {ω | κ ω < T} := (invariantFiltration α).le T _ (hκm T le_rfl)
  have hif : (fun ω ↦ if κ ω < T then (√ζ)⁻¹ else 0) =
      Set.indicator {ω | κ ω < T} fun _ ↦ (√ζ)⁻¹ := rfl
  have hi1 : Integrable (fun ω ↦ if κ ω < T then (√ζ)⁻¹ else 0) (ProbabilityTheory.cond R G) := by
    rw [hif]; exact (integrable_const _).indicator hS
  have hei : Integrable e (ProbabilityTheory.cond R G) :=
    ((hN.const_mul θ).const_mul _).add (hi1.const_mul _)
  have he : ∫ ω, e ω ∂ProbabilityTheory.cond R G ≤ E := by
    rw [integral_add ((hN.const_mul θ).const_mul _) (hi1.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul]
    refine add_le_add (by gcongr) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hif, integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [measureReal_def, ProbabilityTheory.cond_apply hGm, ENNReal.toReal_mul, ENNReal.toReal_inv,
      inv_mul_le_iff₀ (ENNReal.toReal_pos hG0 (measure_ne_top _ _)), mul_comm]
    exact hx
  have hpt : ∀ᵐ ω ∂ProbabilityTheory.cond R G, (ζ * √ζ)⁻¹ * P ω ≤ H (W ω) + e ω ∧
      ((∀ k ∉ J, (W ω).2 r k = 0) → H (W ω) - e ω ≤ (ζ * √ζ)⁻¹ * P ω) := by
    filter_upwards [hae] with ω ⟨h1, h2, h3⟩
    have hP : P ω = ∑ k, ∫ v in Set.Ioc u (κ ω), (postMean ρ T (pathState (max u v) ω) k -
        postMean ρ u (pathState u ω) j₀) ∂clockMeasure ω.2 k :=
      Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
        simp only [max_eq_right hv.1.le, ← hcG ω h1]; rfl
    rw [hP]
    refine window_payoff_le hζ huζ h2 h3 r
      (fun k ↦ continuous_postMean_pathState hρ hu h2 (h𝒦 (hGK ω h1)) hT k) (hκ ω)
      (g := fun k ↦ (√ζ)⁻¹ * (postMean ρ u (pathState u ω) k - postMean ρ u (pathState u ω) j₀))
      hθ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity) hC₂ (fun h4 s hs k ↦ ?_)
      (hgJ ω h1 h2) (hgJ' ω h1 h2) (fun k v hv ↦ ?_) hζθ hH (hHb _ h3)
    · have h5 : windowTime u ζ s ∈ Set.Ioc u (κ ω) := by
        refine ⟨?_, h4 ▸ monotone_windowTime hζ.le huζ hs.2⟩
        rw [← Subtype.coe_lt_coe, coe_windowTime hζ.le huζ]
        exact lt_add_of_pos_right _ (mul_pos hζ (unitInterval.coe_pos.2 hs.1))
      refine le_of_eq_of_le ?_ (hlin ω h1 h2 s (hGv ω h1 _ h5) k)
      rw [max_eq_right h5.1.le]
      congr 2
      ring
    · rw [max_eq_right hv.1.le, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hb _ (hGv ω h1 v hv) _ _)
        (hb _ (hsub (hGK ω h1)) _ _))
  rw [hHint, ← integral_const_mul]
  constructor
  · refine (integral_mono_ae (hPi.const_mul _) (hHW.add hei) (hpt.mono fun ω h ↦ h.1)).trans ?_
    exact (integral_add hHW hei).trans_le (by gcongr)
  · intro h0
    refine (sub_le_sub_left he _).trans ((integral_sub hHW hei).symm.trans_le
      (integral_mono_ae (hHW.sub hei) (hPi.const_mul _) ?_))
    filter_upwards [hpt, ae_of_ae_map hWm.aemeasurable h0] with ω h1 h2 using h1.2 h2

end Average

end Incognita.Exploration.P017
