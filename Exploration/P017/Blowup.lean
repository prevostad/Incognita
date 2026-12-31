/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P017.BlowupWindow

/-! # Near a tie, the policy converges to the local game

The end of the proof of [INC-P017, Lemma `lem:blowup`], after the tools of
`Exploration.P017.BlowupWindow`.

* `mixture_ge`: the payoff of the competitor is close to that of the policy of the local game that
  it applies.
* `exists_eventually_payoff_le`: Step 3, the comparison of `Incognita.P017.window` in the units of
  the window. `A` times the time spent outside `J` is subtracted from the payoff of `Q`, for every
  `A`: at the limit no arm outside `J` is pulled. The paper gets this from Lemma `lem:follow`.
* `tendsto_exit`, `tendsto_postMean_sub`: the two claims of (i).
* `blowup`: the type of the frozen statement `Incognita.Statements.P017.blowup`. The hypothesis
  `|a⁰| < 1` is not used.

Draft without `sorry` (not reviewed, namespace `Incognita.Exploration.P017`). It waits for the proof
pull request of `blowup`, which moves the two files to `Incognita/P017/`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval InnerProductSpace

namespace Incognita.Exploration.P017

open Incognita.P017 Incognita.StochasticBandits.LimitGame

section Compare

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {Q : Measure (Omega α)}
  {ρ : Measure (α → ℝ)} {s₀ : (α → ℝ) × (α → ℝ)} {J : Finset α} {ζ : ℕ → ℝ} {u : ℕ → I}
  {F : ℕ → Set (Omega α)}

omit [Nontrivial α] [DecidableEq α] in
/-- The mixtures of the small translations `𝒯_b R` pull the same arms as `R`, and their payoffs are
close to that of `R`. -/
lemma mixture_ge {R μ : Measure (Omega α)} [IsProbabilityMeasure μ]
    {N : Kernel (Omega α) (Omega α)} [IsMarkovKernel N] {b : Omega α → ℝ}
    (hN : ∀ ω, N ω = translate α (b ω) R) (hz : ∀ᵐ p ∂R, ∀ k, k ∉ J → ∀ r : I, p.2 r k = 0)
    {H : Omega α → ℝ} (hHi : Integrable H (N ∘ₘ μ)) {ε D : ℝ}
    (hT : ∀ b, |∫ p, H p ∂translate α b R - ∫ p, H p ∂R| ≤ ε + D * b ^ 2)
    (hb : Integrable (fun ω ↦ b ω ^ 2) μ) :
    (∀ᵐ p ∂(N ∘ₘ μ), ∀ k, k ∉ J → ∀ r : I, p.2 r k = 0) ∧
      ∫ p, H p ∂R - ε - D * ∫ ω, b ω ^ 2 ∂μ ≤ ∫ p, H p ∂(N ∘ₘ μ) := by
  constructor
  · have hc : IsClosed {p : Omega α | ∀ k, k ∉ J → ∀ r : I, p.2 r k = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun r ↦
        isClosed_eq (by fun_prop) continuous_const
    refine Measure.ae_comp_of_ae_ae hc.measurableSet (ae_of_all _ fun ω ↦ ?_)
    rw [hN]
    exact (ae_map_iff (measurable_shiftMap α _).aemeasurable hc.measurableSet).2
      ((withDensity_absolutelyContinuous _ _).ae_le hz)
  · rw [Measure.comp_eq_comp_const_apply] at hHi ⊢
    have hi : Integrable (fun ω ↦ ∫ p, H p ∂N ω) μ := hHi.integral_comp
    have h : ∫ p, H p ∂(N ∘ₖ Kernel.const Unit μ) () = ∫ ω, ∫ p, H p ∂N ω ∂μ := by
      rw [Kernel.integral_comp hHi, Kernel.const_apply]
    rw [h, ← integral_const_mul]
    have h2 : ∫ ω, (∫ p, H p ∂R - ε - D * b ω ^ 2) ∂μ =
        ∫ p, H p ∂R - ε - ∫ ω, D * b ω ^ 2 ∂μ := by
      rw [integral_sub (integrable_const _) (hb.const_mul D)]; simp
    rw [← h2]
    refine integral_mono ((integrable_const _).sub (hb.const_mul D)) hi fun ω ↦ ?_
    simp only [hN]
    linarith [(abs_le.1 (hT (b ω))).1]

/-- **The comparison of the payoffs** [INC-P017, proof of Lemma `lem:blowup`, Step 3]: no policy
`R` that pulls only the arms of `J` has, at the limit, a larger payoff than `Q` on the windows, even
when `A` times the time spent by `Q` outside `J` is subtracted from the payoff of `Q`. -/
lemma exists_eventually_payoff_le (hQ : IsGoodPolicy α Q) (hρ : IsLeastFavourableLimit α ρ)
    (hs₀ : s₀ ∈ stateSpace α) (hJ : (J : Set α) = leaders ρ s₀) (hJn : J.Nonempty)
    (hwin : IsTieWindows Q ρ s₀ J ζ u F) :
    ∃ c : α → ℝ, ∀ r : I, 0 < r → ∀ A : ℝ, 0 ≤ A → ∀ H : Omega α → ℝ,
      (H = fun p ↦ ∑ k, ∑ l, (⟪stateVector ρ s₀ k, stateVector ρ s₀ l⟫_ℝ + c l) *
        ∫ s in Set.Ioc 0 r, p.1 s l ∂clockMeasure p.2 k - A * ∑ k ∈ Jᶜ, p.2 r k) →
      ContinuousOn H {p | p.2 ∈ allocations α} ∧
      (∃ C, ∀ p : Omega α, p.2 ∈ allocations α → |H p| ≤ C * (1 + ‖p.1‖)) ∧
      ∀ R, IsLimitPolicy α R → (∀ᵐ p ∂R, ∀ k, k ∉ J → ∀ r : I, p.2 r k = 0) → ∀ ε > 0,
        ∀ᶠ i in atTop, ∫ p, H p ∂R ≤ ∫ p, H p ∂windowLaw Q (u i) (ζ i) (F i) + ε := by
  have : IsFiniteMeasure ρ := ⟨hρ.mass_le_one.trans_lt ENNReal.one_lt_top⟩
  have hρe := hρ.isExchangeablePrior
  have hQi := hQ.isInvariantPolicy
  have := hQi.isLimitPolicy.isProbabilityMeasure
  obtain ⟨c, hc⟩ := exists_eventually_postMean_window hρe hs₀ hwin
  refine ⟨c, fun r hr A hA H hH ↦ ?_⟩
  set B : α → α → ℝ := fun k l ↦ ⟪stateVector ρ s₀ k, stateVector ρ s₀ l⟫_ℝ + c l with hB
  have hHc : ContinuousOn H {p | p.2 ∈ allocations α} := by
    rw [hH]
    exact (continuousOn_finsetSum _ fun k _ ↦ continuousOn_finsetSum _ fun l _ ↦
      (continuousOn_integral_reward_clock r l k).const_mul _).sub
        (Continuous.continuousOn (by fun_prop))
  set C₂ : ℝ := ∑ k, ∑ l, |B k l| + A * Fintype.card α
  have hC₂ : 0 ≤ C₂ := by positivity
  have hHb : ∀ p : Omega α, p.2 ∈ allocations α → |H p| ≤ C₂ * (1 + ‖p.1‖) := fun p hp ↦ by
    have h1 : ∀ k, |p.2 r k| ≤ 1 := fun k ↦ by
      have h0 : ∀ k, 0 ≤ p.2 r k := fun k ↦ by
        simpa [hp.2.1] using hp.1 k (unitInterval.nonneg' (t := r))
      rw [abs_of_nonneg (h0 k)]
      exact (Finset.single_le_sum (f := fun k ↦ p.2 r k) (fun k _ ↦ h0 k)
        (Finset.mem_univ k)).trans ((hp.2.2 r).trans_le r.property.2)
    have h2 : |A * ∑ k ∈ Jᶜ, p.2 r k| ≤ A * Fintype.card α * (1 + ‖p.1‖) := by
      rw [abs_mul, abs_of_nonneg hA, mul_assoc]
      refine mul_le_mul_of_nonneg_left (((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _).trans
          (Finset.sum_le_sum fun k _ ↦ h1 k))).trans ?_) hA
      simpa using le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (Fintype.card α))
        (le_add_of_nonneg_right (norm_nonneg p.1))
    rw [hH, add_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ h2)
    simp only [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_))
    rw [abs_mul]
    gcongr
    exact (abs_integral_reward_clock_le hp r l k).trans (by linarith)
  refine ⟨hHc, ⟨C₂, hHb⟩, fun R hR hz ε hε ↦ ?_⟩
  obtain ⟨_, _, hHi'⟩ := exists_continuous_eq hHc hHb
  have hHi : ∀ R, IsLimitPolicy α R → Integrable H R := fun R hR ↦ (hHi' R hR).2.2.1
  obtain ⟨Dt, hDt, hT⟩ := exists_abs_integral_translate_sub_le hHc hHb hR
    (show 0 < ε / 8 by positivity)
  obtain ⟨C₃, hC₃, hmom⟩ := exists_moment_le hs₀ hwin
  set D : ℝ := Fintype.card α + 1 + C₂
  have hD : 0 ≤ D := by positivity
  set θ : ℝ := ε / (8 * (D * C₃ + 1))
  have hθ : 0 < θ := by positivity
  have hθD : D * (θ * C₃) ≤ ε / 8 := by
    calc D * (θ * C₃) ≤ θ * (D * C₃ + 1) := by linarith
      _ = ε / 8 := by simp only [θ]; field_simp
  obtain ⟨δ, hδ, hlin⟩ := hc θ hθ
  obtain ⟨𝒦, η, h𝒦, hcomp, hη, hη', hclose, hGev⟩ :=
    exists_compact_tie hQi.isLimitPolicy hs₀ hwin hδ
  have hm3 : ∀ s ∈ 𝒦, ∀ k, 3 * η + η ≤ s.2 k := fun s hs k ↦ by linarith [hη' s hs k]
  have hKG := isClosed_closeStates hcomp hη.le (by positivity) hm3
  obtain ⟨C₀, hw⟩ := window hQ hρ h𝒦 hcomp hη hη'
  obtain ⟨C₁, hC₁, hb⟩ := exists_forall_mul_stateLikelihood_le hcomp (by positivity) hm3
  have hmb : ∀ s ∈ closeStates 𝒦 η, ∀ (t : ℝ) k, |postMean ρ t s k| ≤ C₁ := fun s hs t k ↦
    abs_postMean_le hρe hρ.mass_le_one hC₁ (hb s hs) t k
  obtain ⟨j₀, hj₀⟩ := hJn
  have hj₀' : j₀ ∈ leaders ρ s₀ := hJ ▸ hj₀
  have hgap : ∀ᶠ i in atTop, ∀ k ∉ J, ∀ ω ∈ F i, ω.2 ∈ allocations α →
      (√(ζ i))⁻¹ * (postMean ρ (u i) (pathState (u i) ω) k -
        postMean ρ (u i) (pathState (u i) ω) j₀) ≤ -A := eventually_all.2 fun k ↦ by
    by_cases hk : k ∈ J
    · exact Eventually.of_forall fun _ h ↦ absurd hk h
    · exact (eventually_gap_le hρe hs₀ hwin hj₀' (fun h ↦ hk (by
        rw [← hJ] at h; exact h)) A).mono fun i h _ ↦ h
  set K₀ : ℝ := 2 * ((2 * C₁ + C₂) * |C₀|) + |C₀| + Dt * C₃
  have hsmall : ∀ᶠ i in atTop, ζ i ≤ 1 ∧ K₀ * ζ i ≤ ε / 2 ∧ 1 + θ⁻¹ ≤ (√(ζ i))⁻¹ := by
    have h1 : ∀ {f : ℝ → ℝ}, Continuous f → f 0 = 0 → ∀ {y : ℝ}, 0 < y →
        ∀ᶠ i in atTop, f (ζ i) < y := fun {f} hf hf0 {y} hy ↦
      ((hf.tendsto 0).comp hwin.tendsto_length).eventually_lt_const (by rwa [hf0])
    filter_upwards [h1 continuous_id rfl one_pos, h1 (f := fun x ↦ K₀ * x) (by fun_prop)
      (mul_zero _) (half_pos hε), h1 Real.continuous_sqrt Real.sqrt_zero
        (show 0 < (1 + θ⁻¹)⁻¹ by positivity)] with i h2 h3 h4
    exact ⟨h2.le, h3.le, ((lt_inv_comm₀ (Real.sqrt_pos.2 (hwin.length_pos i))
      (by positivity)).1 h4).le⟩
  filter_upwards [hGev, hmom, hlin, hgap, hsmall,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hθ]
    with i ⟨G, hGF, hG, hGK, hG0, hGc⟩ hmom hlin hgap ⟨hζ1, hζK, hζθ⟩ hiθ
  have hζ := hwin.length_pos i
  have hu := hwin.start_pos i
  have huζ : (u i : ℝ) + ζ i ≤ 1 := by linarith [hwin.end_lt_one i]
  have hGm := (invariantFiltration α).le _ _ hG
  rw [show windowLaw Q (u i) (ζ i) (F i) = windowLaw Q (u i) (ζ i) G by
    rw [windowLaw, windowLaw, hGc]]
  obtain ⟨N, Q', hN, hNb, hQ', htr, hco, hQF, hlaw⟩ := exists_competitor hQi hR hu hζ huζ hG
  have := ProbabilityTheory.cond_isProbabilityMeasure hG0
  have hsζ : 0 < √(ζ i) := Real.sqrt_pos.2 hζ
  have hsq : √(ζ i) * √(ζ i) = ζ i := Real.mul_self_sqrt hζ.le
  have hs1 : √(ζ i) ≤ 1 := Real.sqrt_le_one.2 hζ1
  have hTu : ((windowTime (u i) (ζ i) r : I) : ℝ) - u i = ζ i * r := by
    rw [coe_windowTime hζ.le huζ, add_sub_cancel_left]
  have hr0 : (0 : ℝ) < r := unitInterval.coe_pos.2 hr
  have hTu' : ζ i * r ≤ ζ i := mul_le_of_le_one_right hζ.le r.property.2
  have hut : u i < windowTime (u i) (ζ i) r := by
    rw [← Subtype.coe_lt_coe]; linarith [mul_pos hζ hr0]
  obtain ⟨hwc, hwR⟩ := hw (u i) _ hu hut G hG hGK Q' hQ' htr hco _ rfl
  simp only [hTu] at hwc hwR
  have hreal : Q'.real G = Q.real G := by rw [measureReal_def, hQF, measureReal_def]
  -- the two policies on the window
  have hav := fun (P : Measure (Omega α)) (hP : IsInvariantPolicy α P) (hP' : P = Q ∨ P = Q')
      (hPG : P.real G = Q.real G) (hP0 : P G ≠ 0) ↦
    window_average_le (B := B) (x := |C₀| * ζ i ^ 2) (J := J) (j₀ := j₀) hρe hP h𝒦 hKG
      hcomp.isClosed hη.le hu hζ huζ hG hGK hP0 hC₁ hC₂ hθ hmb
      (fun ω h1 h2 s h3 k ↦ hlin ω (hGF h1) h2 r s (hclose _ h3) k)
      (fun ω h1 h2 k hk ↦ by
        rw [abs_mul, abs_of_pos (inv_pos.2 hsζ), inv_mul_le_iff₀ hsζ]
        refine (hwin.abs_postMean_sub_le i ω (hGF h1) k hk j₀ hj₀).trans ?_
        rw [div_eq_mul_one_div]
        gcongr)
      (fun ω h1 h2 k hk ↦ hgap k hk ω (hGF h1) h2) hζθ hH hHb hHi (hmom G hGF hG P hP hP0).1
      (hmom G hGF hG P hP hP0).2 (((hwR P hP').1).trans (by
        rw [hPG]
        gcongr
        exact le_abs_self _))
  have h1 := (hav Q hQi (.inl rfl) rfl hG0).1
  have hm := hmom G hGF hG Q hQi hG0
  have hX : Integrable (fun ω ↦ (√(ζ i) * empiricalMean (u i) ω) ^ 2)
      (ProbabilityTheory.cond Q G) := by
    refine (hm.1.const_mul (ζ i)).mono' (((measurable_empiricalMean (u i)).const_mul
      _).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, sq √(ζ i), hsq]
    gcongr
    nlinarith [sq_nonneg ‖(windowMap (u i) (ζ i) ω).1‖]
  have hX' : ∫ ω, (√(ζ i) * empiricalMean (u i) ω) ^ 2 ∂ProbabilityTheory.cond Q G ≤
      ζ i * C₃ := by
    refine (integral_mono hX (hm.1.const_mul (ζ i)) fun ω ↦ ?_).trans
      ((integral_const_mul _ _).trans_le (by gcongr; exact hm.2))
    dsimp only
    rw [mul_pow, sq √(ζ i), hsq]
    gcongr
    nlinarith [sq_nonneg ‖(windowMap (u i) (ζ i) ω).1‖]
  obtain ⟨h2, h3⟩ := mixture_ge (μ := ProbabilityTheory.cond Q G) hNb hz (H := H)
    (hlaw ▸ hHi _ (isLimitPolicy_windowLaw hQ'.isLimitPolicy hζ huζ hG.1 (hQF ▸ hG0))) hT hX
  rw [← hlaw] at h2 h3
  have h4 := (hav Q' hQ' (.inr rfl) hreal (hQF ▸ hG0)).2 (h2.mono fun p h k hk ↦ h k hk r)
  -- the inequality of `lem:window`, given `G`
  have hQG : 0 < Q.real G := ENNReal.toReal_pos hG0 (measure_ne_top _ _)
  have h5 := hwc (𝒦.indicator fun s ↦ postMean ρ (u i) s j₀)
    ((measurable_postMean _ j₀).indicator hcomp.isClosed.measurableSet) fun s ↦ by
      by_cases hs : s ∈ 𝒦
      · refine le_csSup ⟨C₁, ?_⟩ ⟨j₀, u i, ⟨unitInterval.coe_pos.2 hu, (u i).property.2⟩, s, hs,
          by simp [hs]⟩
        rintro _ ⟨l, t, -, s', hs', rfl⟩
        exact hmb s' (subset_closeStates h𝒦 hη.le hs') t l
      · simp only [Set.indicator_of_notMem hs, abs_zero]
        refine Real.sSup_nonneg ?_
        rintro _ ⟨l, t, -, s', -, rfl⟩
        exact abs_nonneg _
  have hcond : ∀ (P : Measure (Omega α)) (φ : Omega α → ℝ), ∫ ω, φ ω ∂ProbabilityTheory.cond P G =
      (P.real G)⁻¹ * ∫ ω in G, φ ω ∂P := fun P φ ↦ by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      measureReal_def]
  have hz3 : (ζ i * √(ζ i))⁻¹ * ζ i ^ 3 = ζ i * √(ζ i) := by
    rw [inv_mul_eq_iff_eq_mul₀ (by positivity)]
    linear_combination -(ζ i ^ 2) * hsq
  have hz2 : (√(ζ i))⁻¹ * (|C₀| * ζ i ^ 2) = |C₀| * (ζ i * √(ζ i)) := by
    rw [inv_mul_eq_iff_eq_mul₀ hsζ.ne']
    linear_combination -(|C₀| * ζ i) * hsq
  rw [hcond, hz2] at h1 h4
  rw [hreal] at h4
  have h6 : (ζ i * √(ζ i))⁻¹ * ((Q.real G)⁻¹ * (C₀ * (ζ i * r) ^ 3 * Q.real G)) ≤
      |C₀| * (ζ i * √(ζ i)) := by
    calc _ = (ζ i * √(ζ i))⁻¹ * (C₀ * (ζ i * r) ^ 3) := by
          rw [mul_comm (C₀ * _), inv_mul_cancel_left₀ hQG.ne']
      _ ≤ (ζ i * √(ζ i))⁻¹ * (|C₀| * ζ i ^ 3) := by gcongr; exact le_abs_self _
      _ = |C₀| * ((ζ i * √(ζ i))⁻¹ * ζ i ^ 3) := by ring
      _ = _ := by rw [hz3]
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hQG.le))
    (show 0 ≤ (ζ i * √(ζ i))⁻¹ by positivity)
  rw [mul_add, mul_add] at h7
  have h8 : ζ i * √(ζ i) ≤ ζ i := mul_le_of_le_one_right hζ.le hs1
  have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 2 * ((2 * C₁ + C₂) * |C₀|) + |C₀| by positivity)
  have h10 := mul_le_mul_of_nonneg_left hX' hDt
  linarith

/-- **The state stays close to the tie** during the windows, with a probability that tends to `1`
[INC-P017, proof of Lemma `lem:blowup`, Setting]. -/
lemma tendsto_exit (hQ : IsInvariantPolicy α Q) (hs₀ : s₀ ∈ stateSpace α)
    (hwin : IsTieWindows Q ρ s₀ J ζ u F) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ ProbabilityTheory.cond Q (F i)
      {ω | ∃ r : I, δ < stateDist (pathState (windowTime (u i) (ζ i) r) ω) s₀}) atTop (𝓝 0) := by
  have := hQ.isLimitPolicy.isProbabilityMeasure
  obtain ⟨𝒦, η, h𝒦, hcomp, hη, hη', hclose, hGev⟩ :=
    exists_compact_tie hQ.isLimitPolicy hs₀ hwin hδ
  have hm3 : ∀ s ∈ 𝒦, ∀ k, 3 * η + η ≤ s.2 k := fun s hs k ↦ by linarith [hη' s hs k]
  have hKG := isClosed_closeStates hcomp hη.le (by positivity) hm3
  obtain ⟨C, hC, hstep⟩ := exists_exit_and_move hη hm3 hKG
  have hlim : Tendsto (fun i ↦ ENNReal.ofReal (C * ζ i ^ 2)) atTop (𝓝 0) := by
    have h1 : Continuous fun x : ℝ ↦ ENNReal.ofReal (C * x ^ 2) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa [Function.comp_def] using (h1.tendsto 0).comp hwin.tendsto_length
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hGev] with i ⟨G, _, hG, hGK, hG0, hGc⟩
  have hζ := hwin.length_pos i
  have huζ : (u i : ℝ) + ζ i ≤ 1 := by linarith [hwin.end_lt_one i]
  have hT : ((windowTime (u i) (ζ i) 1 : I) : ℝ) - u i = ζ i := by
    rw [coe_windowTime hζ.le huζ, Set.Icc.coe_one, mul_one, add_sub_cancel_left]
  have hut : u i < windowTime (u i) (ζ i) 1 := by rw [← Subtype.coe_lt_coe]; linarith
  have h1 := (hstep (u i) _ (hwin.start_pos i) hut G hG hGK Q hQ).1
  rw [hT] at h1
  have hGm := (invariantFiltration α).le _ _ hG
  have := ProbabilityTheory.cond_isProbabilityMeasure hG0
  rw [← hGc]
  refine (measure_mono_ae (t := {ω | hittingBtwn pathState (closeStates 𝒦 η)ᶜ (u i)
    (windowTime (u i) (ζ i) 1) ω < windowTime (u i) (ζ i) 1}) ?_).trans ?_
  · filter_upwards [ProbabilityTheory.ae_cond_mem hGm] with ω hω ⟨r, hr⟩
    refine lt_of_not_ge fun h ↦ hr.not_ge (hclose _ ?_)
    rcases (le_windowTime hζ.le huζ r).eq_or_lt with h2 | h2
    · rw [← h2]; exact subset_closeStates h𝒦 hη.le (hGK ω hω)
    · exact pathState_mem_of_le_hittingBtwn hKG
        ⟨h2, (monotone_windowTime hζ.le huζ unitInterval.le_one').trans h⟩
  · rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [measureReal_def, ProbabilityTheory.cond_apply hGm, ENNReal.toReal_mul, ENNReal.toReal_inv,
      inv_mul_le_iff₀ (ENNReal.toReal_pos hG0 (measure_ne_top _ _)), mul_comm]
    exact h1

/-- **The posterior means of the leaders on the windows** [INC-P017, Lemma `lem:blowup`(i), second
claim]. -/
lemma tendsto_postMean_sub [IsFiniteMeasure ρ] (hQ : IsInvariantPolicy α Q)
    (hρ : IsExchangeablePrior ρ) (hs₀ : s₀ ∈ stateSpace α) (hwin : IsTieWindows Q ρ s₀ J ζ u F)
    {j k : α} (hj : j ∈ J) (hk : k ∈ J) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ ProbabilityTheory.cond Q (F i) {ω | ∃ r : I, ε ≤ |(√(ζ i))⁻¹ *
      (postMean ρ (windowTime (u i) (ζ i) r) (pathState (windowTime (u i) (ζ i) r) ω) j -
        postMean ρ (windowTime (u i) (ζ i) r) (pathState (windowTime (u i) (ζ i) r) ω) k) -
      ⟪stateVector ρ s₀ j - stateVector ρ s₀ k,
        ∑ l, (windowMap (u i) (ζ i) ω).1 r l • stateVector ρ s₀ l⟫_ℝ|}) atTop (𝓝 0) := by
  have := hQ.isLimitPolicy.isProbabilityMeasure
  obtain ⟨c, hc⟩ := exists_eventually_postMean_window hρ hs₀ hwin
  obtain ⟨C₃, hC₃, hmom⟩ := exists_moment_le hs₀ hwin
  refine ENNReal.tendsto_nhds_zero.2 fun ε' hε' ↦ ?_
  obtain ⟨e, he, hee⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε' := by
    have h : min ε' 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    exact ⟨(min ε' 1).toReal, ENNReal.toReal_pos (lt_min hε' one_pos).ne' h,
      (ENNReal.ofReal_toReal h).trans_le (min_le_left _ _)⟩
  set θ : ℝ := ε * (e / 2) / (3 * (C₃ + 1))
  have hθ : 0 < θ := by positivity
  have hθC : 3 * θ * C₃ ≤ ε * (e / 2) := by
    calc 3 * θ * C₃ ≤ 3 * θ * (C₃ + 1) := by gcongr; linarith
      _ = _ := by simp only [θ]; field_simp
  obtain ⟨δ, hδ, hlin⟩ := hc θ hθ
  filter_upwards [hlin, hmom, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hθ,
    (tendsto_exit hQ hs₀ hwin hδ).eventually_lt_const (ENNReal.ofReal_pos.2 (half_pos he))]
    with i hlin hmom hiθ hexit
  have hF0 := (hwin.measure_pos i).ne'
  have hFm := (invariantFiltration α).le _ _ (hwin.measurableSet i)
  have := ProbabilityTheory.cond_isProbabilityMeasure hF0
  have hsζ : 0 < √(ζ i) := Real.sqrt_pos.2 (hwin.length_pos i)
  obtain ⟨h1, h2⟩ := hmom _ subset_rfl (hwin.measurableSet i) Q hQ hF0
  set N : Omega α → ℝ := fun ω ↦
    1 + ‖(windowMap (u i) (ζ i) ω).1‖ ^ 2 + empiricalMean (u i) ω ^ 2
  have hN : ∀ ω, 1 ≤ N ω := fun ω ↦ by
    simp only [N]; linarith [sq_nonneg ‖(windowMap (u i) (ζ i) ω).1‖,
      sq_nonneg (empiricalMean (u i) ω)]
  have hmark : ProbabilityTheory.cond Q (F i) {ω | ε ≤ 3 * θ * N ω} ≤ ENNReal.ofReal (e / 2) := by
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left ?_ hε)
    refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦
      mul_nonneg (by positivity) (zero_le_one.trans (hN ω))) (h1.const_mul (3 * θ)) ε).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hθC
  refine (measure_mono_ae (t := {ω | ∃ r : I,
    δ < stateDist (pathState (windowTime (u i) (ζ i) r) ω) s₀} ∪ {ω | ε ≤ 3 * θ * N ω}) ?_).trans
      ((measure_union_le _ _).trans ((add_le_add hexit.le hmark).trans ?_))
  · filter_upwards [ProbabilityTheory.ae_cond_mem hFm,
      (ProbabilityTheory.cond_absolutelyContinuous (μ := Q) (s := F i)).ae_le
        hQ.isLimitPolicy.ae_mem] with ω hω hω' ⟨r, hr⟩
    by_cases hd : ∃ r : I, δ < stateDist (pathState (windowTime (u i) (ζ i) r) ω) s₀
    · exact .inl hd
    · refine .inr (hr.trans ?_)
      have h3 := fun l ↦ hlin ω hω hω'.2 r r (not_lt.1 fun h ↦ hd ⟨r, h⟩) l
      have h4 := hwin.abs_postMean_sub_le i ω hω j hj k hk
      have h5 : |(√(ζ i))⁻¹ * (postMean ρ (u i) (pathState (u i) ω) j -
          postMean ρ (u i) (pathState (u i) ω) k)| ≤ θ * N ω := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hsζ), inv_mul_le_iff₀ hsζ]
        refine h4.trans ?_
        rw [div_eq_mul_one_div]
        gcongr
        exact hiθ.le.trans (le_mul_of_one_le_right hθ.le (hN ω))
      have h6 : ⟪stateVector ρ s₀ j - stateVector ρ s₀ k,
          ∑ l, (windowMap (u i) (ζ i) ω).1 r l • stateVector ρ s₀ l⟫_ℝ =
          ∑ l, (⟪stateVector ρ s₀ j, stateVector ρ s₀ l⟫_ℝ + c l) *
              (windowMap (u i) (ζ i) ω).1 r l -
            ∑ l, (⟪stateVector ρ s₀ k, stateVector ρ s₀ l⟫_ℝ + c l) *
              (windowMap (u i) (ζ i) ω).1 r l := by
        rw [inner_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by
          rw [real_inner_smul_right, inner_sub_left]; ring
      rw [h6]
      have h7 := abs_le.1 (h3 j)
      have h8 := abs_le.1 (h3 k)
      have h9 := abs_le.1 h5
      rw [mul_sub] at h7 h8 h9 ⊢
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    exact hee

end Compare

/-- [INC-P017, Lemma `lem:blowup`] Near a tie, the policy converges to an optimal policy of the
local game. The type is that of `Incognita.Statements.P017.blowup`. -/
theorem blowup
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsGoodPolicy α Q)
    {ρ : MeasureTheory.Measure (α → ℝ)}
    (hρ : Incognita.StochasticBandits.LimitGame.IsLeastFavourableLimit α ρ)
    {s₀ : (α → ℝ) × (α → ℝ)} (hs₀ : s₀ ∈ Incognita.StochasticBandits.LimitGame.stateSpace α)
    (hs₀' : ∑ k, s₀.2 k < 1)
    (htie : (Incognita.StochasticBandits.LimitGame.leaders ρ s₀).Nontrivial)
    {J : Finset α} (hJ : (J : Set α) = Incognita.StochasticBandits.LimitGame.leaders ρ s₀)
    {ζ : ℕ → ℝ} {u : ℕ → unitInterval}
    {F : ℕ → Set (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hwin : Incognita.StochasticBandits.LimitGame.IsTieWindows Q ρ s₀ J ζ u F) :
    ((∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun i ↦ ProbabilityTheory.cond Q (F i)
          {ω | ∃ r : unitInterval, ε ≤ Incognita.StochasticBandits.LimitGame.stateDist
            (Incognita.StochasticBandits.LimitGame.pathState
              (Incognita.StochasticBandits.LimitGame.windowTime (u i) (ζ i) r) ω) s₀})
        Filter.atTop (nhds 0)) ∧
      ∀ j ∈ J, ∀ k ∈ J, ∀ ε : ℝ, 0 < ε →
        Filter.Tendsto (fun i ↦ ProbabilityTheory.cond Q (F i)
          {ω | ∃ r : unitInterval, ε ≤ |(Real.sqrt (ζ i))⁻¹ *
              (Incognita.StochasticBandits.LimitGame.postMean ρ
                  (Incognita.StochasticBandits.LimitGame.windowTime (u i) (ζ i) r)
                  (Incognita.StochasticBandits.LimitGame.pathState
                    (Incognita.StochasticBandits.LimitGame.windowTime (u i) (ζ i) r) ω) j -
                Incognita.StochasticBandits.LimitGame.postMean ρ
                  (Incognita.StochasticBandits.LimitGame.windowTime (u i) (ζ i) r)
                  (Incognita.StochasticBandits.LimitGame.pathState
                    (Incognita.StochasticBandits.LimitGame.windowTime (u i) (ζ i) r) ω) k) -
              inner ℝ (Incognita.StochasticBandits.LimitGame.stateVector ρ s₀ j -
                  Incognita.StochasticBandits.LimitGame.stateVector ρ s₀ k)
                (∑ l, (Incognita.StochasticBandits.LimitGame.windowMap (u i) (ζ i) ω).1 r l •
                  Incognita.StochasticBandits.LimitGame.stateVector ρ s₀ l)|})
          Filter.atTop (nhds 0)) ∧
    ∀ R : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsWindowLimit Q ζ u F R →
      (∀ᵐ p ∂R, ∀ k, k ∉ J → ∀ r : unitInterval, p.2 r k = 0) ∧
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy J
        (R.map (Incognita.StochasticBandits.LimitGame.restrictArms J)) ∧
      ∀ r : unitInterval, 0 < r →
        ∀ R' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega J),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy J R' →
        Incognita.StochasticBandits.LimitGame.localPayoff
            (fun j : J ↦ Incognita.StochasticBandits.LimitGame.stateVector ρ s₀ j) r R' ≤
          Incognita.StochasticBandits.LimitGame.localPayoff
            (fun j : J ↦ Incognita.StochasticBandits.LimitGame.stateVector ρ s₀ j) r
            (R.map (Incognita.StochasticBandits.LimitGame.restrictArms J)) := by
  have : IsFiniteMeasure ρ := ⟨hρ.mass_le_one.trans_lt ENNReal.one_lt_top⟩
  have _ := hs₀'
  have hρe := hρ.isExchangeablePrior
  have hQi := hQ.isInvariantPolicy
  have hJn : J.Nonempty := Finset.coe_nonempty.1 (hJ ▸ htie.nonempty)
  refine ⟨⟨fun ε hε ↦ ?_, fun j hj k hk ε hε ↦ tendsto_postMean_sub hQi hρe hs₀ hwin hj hk hε⟩,
    fun R hR ↦ ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_exit hQi hs₀ hwin (half_pos hε)) (fun _ ↦ zero_le)
        fun i ↦ measure_mono fun ω ⟨r, hr⟩ ↦ ⟨r, (half_lt_self hε).trans_le hr⟩
  have := hQi.isLimitPolicy.isProbabilityMeasure
  obtain ⟨hRp, φ, hφ, hlim⟩ := hR
  have hlaw := fun i ↦ isLimitPolicy_windowLaw hQi.isLimitPolicy (hwin.length_pos i)
    (by linarith [hwin.end_lt_one i]) (hwin.measurableSet i).1 (hwin.measure_pos i).ne'
  let Rs : ℕ → ProbabilityMeasure (Omega α) := fun i ↦ ⟨_, (hlaw (φ i)).isProbabilityMeasure⟩
  let R₁ : ProbabilityMeasure (Omega α) := ⟨R, hRp⟩
  have hRs : Tendsto Rs atTop (𝓝 R₁) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hlim
  have hRl : IsLimitPolicy α R := Incognita.P001.isLimitPolicy_of_tendsto hRs fun i ↦ hlaw (φ i)
  obtain ⟨c, hc⟩ := exists_eventually_payoff_le hQ hρ hs₀ hJ hJn hwin
  let Φ : I → Omega α → ℝ := fun r p ↦
    ∑ k, ∑ l, (inner ℝ (stateVector ρ s₀ k) (stateVector ρ s₀ l) + c l) *
      ∫ s in Set.Ioc 0 r, p.1 s l ∂clockMeasure p.2 k
  -- the inequality of the payoffs at the limit
  have key : ∀ r : I, 0 < r → ∀ A : ℝ, 0 ≤ A → ∀ R₀, IsLimitPolicy α R₀ →
      (∀ᵐ p ∂R₀, ∀ k, k ∉ J → ∀ r : I, p.2 r k = 0) →
      ∫ p, (Φ r p - A * ∑ k ∈ Jᶜ, p.2 r k) ∂R₀ ≤ ∫ p, (Φ r p - A * ∑ k ∈ Jᶜ, p.2 r k) ∂R :=
    fun r hr A hA R₀ hR₀ hz₀ ↦ le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨h1, ⟨C, h2⟩, h3⟩ := hc r hr A hA _ rfl
      exact ge_of_tendsto ((tendsto_integral_of_continuousOn h1 h2 hRs
        fun i ↦ hlaw (φ i)).add_const ε) (hφ.tendsto_atTop.eventually (h3 R₀ hR₀ hz₀ ε hε))
  -- no arm outside `J` is pulled
  have hz : ∀ᵐ p ∂R, ∀ k, k ∉ J → ∀ r : I, p.2 r k = 0 := by
    obtain ⟨j₀, hj₀⟩ := hJn
    obtain ⟨R₀, hR₀, hR₀'⟩ := Incognita.P001.exists_isLimitPolicy_singleArm j₀
    have hz₀ : ∀ᵐ p ∂R₀, ∀ k, k ∉ J → ∀ r : I, p.2 r k = 0 := hR₀'.mono fun p hp k hk r ↦ by
      have : k ≠ j₀ := fun h ↦ hk (h ▸ hj₀)
      simp [hp, singleArm, this]
    let S : Omega α → ℝ := fun p ↦ ∑ k ∈ Jᶜ, p.2 1 k
    have hpos : ∀ᵐ p ∂R, ∀ k r, 0 ≤ p.2 r k := hRl.ae_mem.mono fun p hp k r ↦ by
      simpa [hp.2.2.1] using hp.2.1 k (unitInterval.nonneg' (t := r))
    have hS0 : 0 ≤ᵐ[R] S := hpos.mono fun p hp ↦ Finset.sum_nonneg fun k _ ↦ hp k 1
    have hSi : Integrable S R := integrable_finsetSum _ fun k _ ↦
      Incognita.P001.integrable_alloc hRl k 1
    have hΦi : Integrable (Φ 1) R := by
      obtain ⟨h1, ⟨C, h2⟩, -⟩ := hc 1 one_pos 0 le_rfl _ rfl
      obtain ⟨_, _, h3⟩ := exists_continuous_eq h1 h2
      simpa using (h3 R hRl).2.2.1
    have hle : ∀ A : ℝ, 0 ≤ A → A * ∫ p, S p ∂R ≤ ∫ p, Φ 1 p ∂R - ∫ p, Φ 1 p ∂R₀ := fun A hA ↦ by
      have h1 := key 1 one_pos A hA R₀ hR₀ hz₀
      rw [integral_sub hΦi (hSi.const_mul A), integral_const_mul, integral_congr_ae
        (g := Φ 1) (hz₀.mono fun p hp ↦ by
          simp [Finset.sum_eq_zero fun k hk ↦ hp k (Finset.mem_compl.1 hk) 1])] at h1
      linarith
    have hS : ∫ p, S p ∂R = 0 := by
      refine le_antisymm (le_of_not_gt fun h ↦ ?_) (integral_nonneg_of_ae hS0)
      have h1 := hle ((|∫ p, Φ 1 p ∂R - ∫ p, Φ 1 p ∂R₀| + 1) / ∫ p, S p ∂R) (by positivity)
      rw [div_mul_cancel₀ _ h.ne'] at h1
      linarith [le_abs_self (∫ p, Φ 1 p ∂R - ∫ p, Φ 1 p ∂R₀)]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hS0 hSi).1 hS, hpos, hRl.ae_mem]
      with p h1 h2 h3 k hk r
    exact le_antisymm ((h3.2.1 k unitInterval.le_one').trans_eq
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ h2 k 1).1 h1 k (Finset.mem_compl.2 hk))) (h2 k r)
  refine ⟨hz, isLimitPolicy_map_restrictArms hRl hJn hz, fun r hr R' hR' ↦ ?_⟩
  obtain ⟨R₀, hR₀, hz₀, rfl⟩ := exists_map_restrictArms_eq hR'
  rw [localPayoff_map_restrictArms hR₀ hJn hz₀ (stateVector ρ s₀) c r,
    localPayoff_map_restrictArms hRl hJn hz (stateVector ρ s₀) c r]
  simpa using key r hr 0 le_rfl R₀ hR₀ hz₀

end Incognita.Exploration.P017
