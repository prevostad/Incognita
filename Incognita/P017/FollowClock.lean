/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.ValuesAttained
public import Incognita.P017.FollowWindow
public import Incognita.P017.InvariantSwitch
public import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-! # An arm behind the leader is not pulled much on a short window

The comparison of [INC-P017, Lemma `lem:follow`]. On the event `F` that the state at the time `u`
is in a compact set `𝒦`, that the arm `l` has the largest posterior mean `m_l(t, st(u))`, and that
the arm `k` is behind it by `δ` at least, `E_Q[1_F (τ_k(t) - τ_k(u))] ≤ C (t - u)^{3/2}`
(`exists_setLIntegral_clock_le`). The competitor pulls only `l` after `u` on `F`
(`exists_invariant_switch_singleArm`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {Q : Measure (Omega α)} {u t : I}

/-- **The competitor that pulls one arm only** [INC-P017, proof of Lemma `lem:follow`]: for
`Q ∈ 𝒲^inv` and `F ∈ 𝒥_u`, there is `Q' ∈ 𝒲^inv` with the law `Q` on `𝓕_u` and outside `F`, that
pulls on `F` only the arm `l` after the time `u`. -/
lemma exists_invariant_switch_singleArm (hQ : IsInvariantPolicy α Q) (hu : 0 < u)
    {F : Set (Omega α)} (hF : MeasurableSet[invariantFiltration α u] F) (l : α) :
    ∃ Q' : Measure (Omega α), IsInvariantPolicy α Q' ∧
      Q'.trim ((filtration α).le u) = Q.trim ((filtration α).le u) ∧
      Q'.restrict Fᶜ = Q.restrict Fᶜ ∧
      ∀ᵐ ω ∂Q'.restrict F, ∀ s, u ≤ s → ∀ i, i ≠ l → ω.2 s i = ω.2 u i := by
  obtain ⟨R, hR, hRl⟩ := Incognita.P001.exists_isLimitPolicy_singleArm l
  let a : C(I, I) := ⟨fun s ↦ min s u, by fun_prop⟩
  let b : C(I, I) := ⟨fun s ↦ ⟨max ((s : ℝ) - u) 0, le_max_right _ _,
    max_le (by linarith [s.property.2, u.property.1]) zero_le_one⟩, by fun_prop⟩
  obtain ⟨N, Q', hN, hNa, hQ', h1, h2, h3⟩ := exists_invariant_switch hQ hR hu hF (a := a) (b := b)
    (fun _ ↦ rfl) fun _ ↦ rfl
  refine ⟨Q', hQ', h1, h2, ?_⟩
  have hS : MeasurableSet {ω : Omega α | ∀ s, u ≤ s → ∀ i, i ≠ l → ω.2 s i = ω.2 u i} := by
    simp only [Set.ofPred_forall]
    exact (isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun i ↦
      isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have hΨ : Measurable fun p : Omega α × Omega α ↦
      ((p.1.1.comp a + p.2.1.comp b, p.1.2.comp a + p.2.2.comp b) : Omega α) :=
    Continuous.measurable (by fun_prop)
  rw [h3, ae_map_iff hΨ.aemeasurable hS]
  refine Measure.ae_compProd_of_ae_ae (hΨ hS) (ae_of_all _ fun ω ↦ ?_)
  have h4 : ∀ᵐ r ∂N ω, r.2 = singleArm α l := by
    rw [hNa]
    exact (ae_map_iff (measurable_shiftMap α _).aemeasurable
      ((isClosed_singleton (x := singleArm α l)).preimage continuous_snd).measurableSet).2
        ((withDensity_absolutelyContinuous _ _).ae_le hRl)
  filter_upwards [h4] with r hr s hs i hi
  simp [hr, singleArm, hi, a, min_eq_right hs]

variable {ρ : Measure (α → ℝ)} {𝒦 : Set ((α → ℝ) × (α → ℝ))} {η δ : ℝ}

/-- **An arm behind the leader is not pulled much** [INC-P017, proof of Lemma `lem:follow`, the
comparison]: `E_Q[1_F (τ_k(t) - τ_k(u))] ≤ C (t - u)^{3/2}` on the event `F` that `st(u) ∈ 𝒦`, that
`l` maximises `m_i(t, st(u))`, and that `m_l(t, st(u)) ≥ m_k(t, st(u)) + δ`. -/
lemma exists_setLIntegral_clock_le (hQ : IsGoodPolicy α Q) (hρ : IsLeastFavourableLimit α ρ)
    (h𝒦 : 𝒦 ⊆ stateSpace α) (hcomp : IsCompact 𝒦) (hη : 0 < η)
    (hη' : ∀ s ∈ 𝒦, ∀ k, η ≤ s.2 k / 4) (ht : 0 < t) (l k : α) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ u : I, 0 < u → u < t → ∀ F : Set (Omega α),
      F = {ω | pathState u ω ∈ 𝒦 ∧
          (∀ i, postMean ρ t (pathState u ω) i ≤ postMean ρ t (pathState u ω) l) ∧
          postMean ρ t (pathState u ω) k + δ ≤ postMean ρ t (pathState u ω) l} →
      MeasurableSet F ∧ ∫⁻ ω in F, ENNReal.ofReal (ω.2 t k - ω.2 u k) ∂Q ≤
        ENNReal.ofReal (C * (((t : ℝ) - u) * √((t : ℝ) - u))) := by
  have hm3 : ∀ s ∈ 𝒦, ∀ k, 3 * η + η ≤ s.2 k := fun s hs k ↦ by linarith [hη' s hs k]
  have hG := isClosed_closeStates hcomp hη.le (by positivity) hm3
  have : IsFiniteMeasure ρ := ⟨hρ.mass_le_one.trans_lt ENNReal.one_lt_top⟩
  have hρe := hρ.isExchangeablePrior
  obtain ⟨C₀, hw⟩ := window hQ hρ h𝒦 hcomp hη hη'
  obtain ⟨C₁, hC₁, hb⟩ := exists_forall_mul_stateLikelihood_le hcomp (by positivity) hm3
  obtain ⟨L, hL, hLip⟩ := exists_abs_postMean_sub_le hρe hcomp hη.le (by positivity) hm3
    ⟨unitInterval.coe_pos.2 ht, t.property.2⟩
  have hmb : ∀ s ∈ closeStates 𝒦 η, ∀ (r : ℝ) i, |postMean ρ r s i| ≤ C₁ := fun s hs r i ↦
    abs_postMean_le hρe hρ.mass_le_one hC₁ (hb s hs) r i
  have hsub := subset_closeStates h𝒦 hη.le
  have hmm := fun i ↦ measurable_postMean (ρ := ρ) (t : ℝ) i
  have := hQ.isInvariantPolicy.isLimitPolicy.isProbabilityMeasure
  refine ⟨(2 * L * |C₀| + |C₀|) / δ + |C₀|, fun u hu hut F hFd ↦ ?_⟩
  have hF : MeasurableSet[invariantFiltration α u] F := by
    have h : MeasurableSet {s : (α → ℝ) × (α → ℝ) | s ∈ 𝒦 ∧
        (∀ i, postMean ρ t s i ≤ postMean ρ t s l) ∧ postMean ρ t s k + δ ≤ postMean ρ t s l} := by
      convert hcomp.isClosed.measurableSet.inter ((MeasurableSet.iInter fun i ↦ measurableSet_le
        (hmm i) (hmm l)).inter (measurableSet_le ((hmm k).add_const δ) (hmm l))) using 1
      ext
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact hFd ▸ measurable_pathState_invariantFiltration u h
  replace hFd : ∀ ω ∈ F, pathState u ω ∈ 𝒦 ∧
      (∀ i, postMean ρ t (pathState u ω) i ≤ postMean ρ t (pathState u ω) l) ∧
      postMean ρ t (pathState u ω) k + δ ≤ postMean ρ t (pathState u ω) l := fun ω hω ↦ by
    rwa [hFd] at hω
  have hFm := (invariantFiltration α).le u _ hF
  refine ⟨hFm, ?_⟩
  obtain ⟨Q', hQ', h1, h2, h3⟩ := exists_invariant_switch_singleArm hQ.isInvariantPolicy hu hF l
  set κ : Omega α → I := hittingBtwn pathState (closeStates 𝒦 η)ᶜ u t with hκd
  obtain ⟨hwc, hwR⟩ := hw u t hu hut F hF (fun ω h ↦ (hFd ω h).1) Q' hQ' h1 h2 κ rfl
  have hκ : ∀ ω, κ ω ∈ Set.Icc u t := hittingBtwn_mem_Icc hut.le
  have hκm : ∀ v ≤ t, MeasurableSet[invariantFiltration α v] {ω | κ ω < v} := fun v hv ↦
    measurableSet_hittingBtwn_lt hG hu hv
  have hκM := measurable_of_forall_lt hκ hκm
  set ζ : ℝ := (t : ℝ) - u
  have hζ : 0 < ζ := sub_pos.2 hut
  have hζ1 : ζ ≤ 1 := by linarith [t.property.2, u.property.1]
  have hζs : ζ ≤ √ζ := Real.le_sqrt_of_sq_le (by nlinarith)
  have hζ3 : ζ ^ 3 ≤ ζ * √ζ := by nlinarith [mul_pos hζ hζ, mul_le_mul_of_nonneg_left hζs hζ.le]
  have hκζ : ∀ ω, (κ ω : ℝ) - u ≤ ζ := fun ω ↦ sub_le_sub_right (Subtype.coe_le_coe.2 (hκ ω).2) _
  have hGv : ∀ ω ∈ F, ∀ v ∈ Set.Icc u (κ ω), pathState v ω ∈ closeStates 𝒦 η := fun ω hω v hv ↦ by
    rcases hv.1.eq_or_lt with rfl | h
    · exact hsub (hFd ω hω).1
    · exact pathState_mem_of_le_hittingBtwn hG ⟨h, hv.2⟩
  -- the constant `c_u = m_l(t, st(u))`
  let c : (α → ℝ) × (α → ℝ) → ℝ := 𝒦.indicator fun s ↦ postMean ρ t s l
  have hc : Measurable c := (hmm l).indicator hcomp.isClosed.measurableSet
  have hcF : ∀ ω ∈ F, c (pathState u ω) = postMean ρ t (pathState u ω) l := fun ω hω ↦
    Set.indicator_of_mem (hFd ω hω).1 _
  have hcb : ∀ s, |c s| ≤ C₁ := fun s ↦ by
    by_cases hs : s ∈ 𝒦
    · simpa [c, hs] using hmb s (hsub hs) t l
    · simpa [c, hs] using hC₁
  have hwin := hwc c hc fun s ↦ by
    by_cases hs : s ∈ 𝒦
    · refine le_csSup ⟨C₁, ?_⟩ ⟨l, t, ⟨unitInterval.coe_pos.2 ht, t.property.2⟩, s, hs,
        by simp [c, hs]⟩
      rintro _ ⟨i, r, -, s', hs', rfl⟩
      exact hmb s' (hsub hs') r i
    · simp only [c, Set.indicator_of_notMem hs, abs_zero]
      refine Real.sSup_nonneg ?_
      rintro _ ⟨i, r, -, s', -, rfl⟩
      exact abs_nonneg _
  let P : Omega α → ℝ := fun ω ↦ ∑ i, ∫ v in Set.Ioc u (κ ω),
    (postMean ρ t (pathState v ω) i - c (pathState u ω)) ∂clockMeasure ω.2 i
  let X : Omega α → ℝ := fun ω ↦ ∑ i, (postMean ρ t (pathState u ω) i - c (pathState u ω)) *
    (ω.2 (κ ω) i - ω.2 u i)
  let S : Omega α → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (L * ζ) * ⨆ v ∈ Set.Icc u (κ ω),
    ENNReal.ofReal (stateDist (pathState v ω) (pathState u ω))
  have hPX : ∀ ω ∈ F, ω.2 ∈ allocations α → ENNReal.ofReal |P ω - X ω| ≤ S ω := fun ω hω hω' ↦
    ofReal_abs_window_sub_le (φ := fun i s ↦ postMean ρ t s i) (hκ ω).1 hω' (hGv ω hω) hmm hL hLip
      hζ (hκζ ω) _
  set B : ℝ := L * |C₀| * (ζ * √ζ) with hBd
  have hB : 0 ≤ B := by positivity
  have hC₀F : C₀ * Q.real F ≤ |C₀| := (mul_le_mul_of_nonneg_right (le_abs_self _)
    measureReal_nonneg).trans (mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one)
  have hζC : ζ ^ 3 * (C₀ * Q.real F) ≤ |C₀| * (ζ * √ζ) :=
    (mul_le_mul_of_nonneg_left hC₀F (by positivity)).trans
      ((mul_le_mul_of_nonneg_right hζ3 (abs_nonneg _)).trans_eq (mul_comm _ _))
  have hS : ∀ R, R = Q ∨ R = Q' → ∫⁻ ω in F, S ω ∂R ≤ ENNReal.ofReal B := fun R hR ↦ by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hwR R hR).2 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc L * ζ * (C₀ * √ζ * Q.real F) = L * ζ * √ζ * (C₀ * Q.real F) := by ring
      _ ≤ L * ζ * √ζ * |C₀| := by gcongr
      _ = B := by rw [hBd]; ring
  have hae : ∀ R, IsInvariantPolicy α R → ∀ᵐ ω ∂R.restrict F, ω ∈ F ∧ ω.2 ∈ allocations α :=
    fun R hR ↦ (ae_restrict_mem hFm).and
      (ae_restrict_of_ae (hR.isLimitPolicy.ae_mem.mono fun ω h ↦ h.2))
  -- under `Q'` only the arm `l` is pulled
  have h4 : ∫ ω in F, -P ω ∂Q' ≤ B := by
    refine (ENNReal.ofReal_le_ofReal_iff hB).1
      (TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
        ((lintegral_mono_ae ?_).trans (hS Q' (.inr rfl))))
    filter_upwards [hae Q' hQ', h3] with ω hω hl
    have hX : X ω = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rcases eq_or_ne i l with rfl | hi
      · rw [hcF ω hω.1, sub_self, zero_mul]
      · rw [hl _ (hκ ω).1 i hi, sub_self, mul_zero]
    refine (ENNReal.ofReal_le_ofReal ?_).trans (hPX ω hω.1 hω.2)
    rw [hX, sub_zero]
    exact neg_le_abs _
  -- under `Q` the arm `k` costs `δ` at least
  have h5 : ∫ ω in F, (P ω + δ * (ω.2 (κ ω) k - ω.2 u k)) ∂Q ≤ B := by
    refine (ENNReal.ofReal_le_ofReal_iff hB).1
      (TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
        ((lintegral_mono_ae ?_).trans (hS Q (.inl rfl))))
    filter_upwards [hae Q hQ.isInvariantPolicy] with ω hω
    have hX : X ω ≤ -(δ * (ω.2 (κ ω) k - ω.2 u k)) := by
      have h : ∀ i, 0 ≤ ω.2 (κ ω) i - ω.2 u i := fun i ↦ sub_nonneg.2 (hω.2.1 i (hκ ω).1)
      calc X ω ≤ ∑ i, if i = k then -(δ * (ω.2 (κ ω) k - ω.2 u k)) else 0 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [hcF ω hω.1]
            split_ifs with hi
            · subst hi
              nlinarith [(hFd ω hω.1).2.2, h i]
            · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ((hFd ω hω.1).2.1 i)) (h i)
        _ = _ := by simp
    refine (ENNReal.ofReal_le_ofReal ?_).trans (hPX ω hω.1 hω.2)
    linarith [le_abs_self (P ω - X ω)]
  have hPi : Integrable P (Q.restrict F) := integrable_finsetSum _ fun i _ ↦ by
    obtain ⟨ν, hν, hνa, -, hνi⟩ := exists_window_measure hQ.isInvariantPolicy hF hκ hκm i
    refine (hνi (fun p ↦ postMean ρ t (pathState p.2 p.1) i - c (pathState u p.1)) (.of_bound
      (((hmm i).comp measurable_pathState_joint).sub (hc.comp (measurable_pathState_joint.comp
        (measurable_fst.prodMk measurable_const)))).aestronglyMeasurable (C₁ + C₁)
          (hνa.mono fun p hp ↦ ?_))).1
    exact (norm_sub_le _ _).trans (add_le_add (hmb _ (hGv _ hp.1 _ ⟨hp.2.2.1.le, hp.2.2.2⟩) _ _)
      (hcb _))
  have hcl : ∀ {w w' : Omega α → I}, Measurable w → Measurable w' → (∀ ω, w' ω ≤ w ω) →
      (∀ᵐ ω ∂Q, |ω.2 (w ω) k - ω.2 (w' ω) k| ≤ w ω - w' ω) ∧
      Integrable (fun ω : Omega α ↦ ω.2 (w ω) k - ω.2 (w' ω) k) Q := fun {w w'} hw hw' hle ↦ by
    have h : ∀ᵐ ω ∂Q, |ω.2 (w ω) k - ω.2 (w' ω) k| ≤ w ω - w' ω :=
      hQ.isInvariantPolicy.isLimitPolicy.ae_mem.mono fun ω hω ↦ by
        have h := Incognita.P001.sub_mem_Icc_of_mem_allocations hω.2 (hle ω) k
        rw [abs_of_nonneg h.1]
        exact h.2
    have hm : Measurable fun p : Omega α × I ↦ p.1.2 p.2 k := Continuous.measurable (by fun_prop)
    exact ⟨h, .of_bound ((hm.comp (measurable_id.prodMk hw)).sub
      (hm.comp (measurable_id.prodMk hw'))).aestronglyMeasurable 1 (h.mono fun ω hω ↦
        hω.trans (by linarith [(w ω).property.2, (w' ω).property.1]))⟩
  have hi1 := (hcl hκM measurable_const fun ω ↦ (hκ ω).1).2
  obtain ⟨h6, hi2⟩ := hcl measurable_const hκM fun ω ↦ (hκ ω).2
  have hi3 := (hcl (measurable_const (a := t)) (measurable_const (a := u)) fun ω ↦ hut.le).2
  rw [integral_add hPi (hi1.integrableOn.const_mul δ), integral_const_mul] at h5
  rw [integral_neg] at h4
  -- after `κ`
  have h7 : |∫ ω in F, (ω.2 t k - ω.2 (κ ω) k) ∂Q| ≤ ζ * Q.real (F ∩ {ω | κ ω < t}) :=
    abs_setIntegral_le hFm (fun ω h ↦ by rw [le_antisymm (hκ ω).2 (not_lt.1 h), sub_self])
      (h6.mono fun ω h ↦ h.trans (sub_le_sub_left (Subtype.coe_le_coe.2 (hκ ω).1) _))
  have h8 : ζ * Q.real (F ∩ {ω | κ ω < t}) ≤ |C₀| * (ζ * √ζ) := by
    calc _ ≤ ζ * (C₀ * ζ ^ 2 * Q.real F) := by gcongr; exact (hwR Q (.inl rfl)).1
      _ = ζ ^ 3 * (C₀ * Q.real F) := by ring
      _ ≤ _ := hζC
  have h9 : C₀ * ζ ^ 3 * Q.real F ≤ |C₀| * (ζ * √ζ) := (by ring : _ = _).trans_le hζC
  have h10 : ∫ ω in F, (ω.2 (κ ω) k - ω.2 u k) ∂Q ≤
      (2 * L * |C₀| + |C₀|) / δ * (ζ * √ζ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hδ]
    have h11 : ∫ ω in F, P ω ∂Q' ≤ ∫ ω in F, P ω ∂Q + C₀ * ζ ^ 3 * Q.real F := hwin
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hi3.integrableOn ((hae Q hQ.isInvariantPolicy).mono
    fun ω hω ↦ sub_nonneg.2 (hω.2.1 k hut.le))]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ = ∫ ω in F, (ω.2 (κ ω) k - ω.2 u k) ∂Q + ∫ ω in F, (ω.2 t k - ω.2 (κ ω) k) ∂Q := by
        rw [← integral_add hi1.integrableOn hi2.integrableOn]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    _ ≤ _ := by rw [add_mul]; exact add_le_add h10 (((le_abs_self _).trans h7).trans h8)

end Incognita.P017
