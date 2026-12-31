/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P017.WindowPayoff

/-! # P017, `lem:window`: optimality on short windows

* `exit_and_move`: `(eq:exit)` and `(eq:move)`, for any invariant policy;
* `integral_window_eq`: the payoff of `(eq:window)` in terms of the measures `ν_k` of
  `exists_window_measure`;
* `window`: [INC-P017, Lemma `lem:window`].

Draft (not reviewed, namespace `Incognita.Exploration.P017`): the proof of [INC-P017, Lemma
`lem:window`], with the type of the frozen statement `Incognita.Statements.P017.window`. It waits
for the proof pull requests of `window`, which move these files to `Incognita/P017/`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.Exploration.P017

open Incognita.P017 Incognita.StochasticBandits.LimitGame

section Steps

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {R : Measure (Omega α)}
  {𝒦 : Set ((α → ℝ) × (α → ℝ))} {η : ℝ} {u t : I} {F : Set (Omega α)}

omit [Nontrivial α] in
/-- **Exits and moves** (Step 1 of the proof of [INC-P017, Lemma `lem:window`]), from a random
variable `W` given by `exists_stateDist_le`. -/
lemma exit_and_move (hR : IsInvariantPolicy α R) (hη : 0 < η) (hη' : ∀ s ∈ 𝒦, ∀ k, 4 * η ≤ s.2 k)
    (hG : IsClosed (closeStates 𝒦 η)) (hu : 0 < u) (hut : u < t)
    (hF : MeasurableSet[invariantFiltration α u] F) (hFK : ∀ ω ∈ F, pathState u ω ∈ 𝒦)
    {C : ℝ≥0} {W : Omega α → ℝ} (hWm : Measurable W) (hW0 : ∀ ω, 0 ≤ W ω)
    (hW : ∀ ω : Omega α, ω.2 ∈ allocations α → ∀ v ∈ Set.Icc u t,
      stateDist (pathState v ω) (pathState u ω) ≤ √((t : ℝ) - u) * W ω)
    (hWC : ∫⁻ ω in F, ENNReal.ofReal (W ω ^ 4) ∂R ≤ C * R F) :
    R.real (F ∩ {ω | hittingBtwn pathState (closeStates 𝒦 η)ᶜ u t ω < t}) ≤
        C / η ^ 4 * ((t : ℝ) - u) ^ 2 * R.real F ∧
      ∫⁻ ω in F, ⨆ v ∈ Set.Icc u (hittingBtwn pathState (closeStates 𝒦 η)ᶜ u t ω),
          ENNReal.ofReal (stateDist (pathState v ω) (pathState u ω)) ∂R ≤
        ENNReal.ofReal ((1 + C) * √((t : ℝ) - u) * R.real F) := by
  have := hR.isLimitPolicy.isProbabilityMeasure
  have hFm := (invariantFiltration α).le u _ hF
  have hζ : (0 : ℝ) < (t : ℝ) - u := sub_pos.2 hut
  set ζ : ℝ := (t : ℝ) - u
  have hRF : R F = ENNReal.ofReal (R.real F) := (ofReal_measureReal (measure_ne_top R F)).symm
  have hW4 : Measurable fun ω ↦ ENNReal.ofReal (W ω ^ 4) := (hWm.pow_const 4).ennreal_ofReal
  constructor
  · set A := F ∩ {ω | hittingBtwn pathState (closeStates 𝒦 η)ᶜ u t ω < t}
    have hAm : MeasurableSet A := hFm.inter
      ((invariantFiltration α).le t _ (measurableSet_hittingBtwn_lt hG hu le_rfl))
    have h1 : ENNReal.ofReal (η ^ 4) * R A ≤ ENNReal.ofReal (ζ ^ 2) * (C * R F) := by
      calc ENNReal.ofReal (η ^ 4) * R A = ∫⁻ _ in A, ENNReal.ofReal (η ^ 4) ∂R := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ ω in A, ENNReal.ofReal (ζ ^ 2) * ENNReal.ofReal (W ω ^ 4) ∂R := by
            refine setLIntegral_mono_ae' hAm (hR.isLimitPolicy.ae_mem.mono fun ω hω hωA ↦ ?_)
            obtain ⟨v, hv, hvG⟩ := (hittingBtwn_lt_iff t le_rfl).1 hωA.2
            have h2 : pathState v ω ∈ stateSpace α := pathState_mem_stateSpace
              (hu.trans_le hv.1) hω.2 fun k ↦ by
                have h3 : 4 * η ≤ ω.2 u k := hη' _ (hFK ω hωA.1) k
                linarith [hω.2.1 k hv.1]
            have h3 : η < stateDist (pathState v ω) (pathState u ω) := by
              by_contra hcon
              exact hvG ⟨h2, _, hFK ω hωA.1, not_lt.1 hcon⟩
            have h4 := h3.le.trans (hW ω hω.2 v ⟨hv.1, hv.2.le⟩)
            rw [← ENNReal.ofReal_mul (sq_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hη.le h4 4).trans_eq ?_)
            rw [mul_pow, show √ζ ^ 4 = (√ζ ^ 2) ^ 2 by ring, Real.sq_sqrt hζ.le]
        _ ≤ ∫⁻ ω in F, ENNReal.ofReal (ζ ^ 2) * ENNReal.ofReal (W ω ^ 4) ∂R :=
            lintegral_mono_set Set.inter_subset_left
        _ ≤ _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hη.le 4),
      ENNReal.toReal_ofReal (sq_nonneg ζ), ENNReal.coe_toReal, ← measureReal_def] at h2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  · calc _ ≤ ∫⁻ ω in F, ENNReal.ofReal √ζ * (1 + ENNReal.ofReal (W ω ^ 4)) ∂R := by
          refine lintegral_mono_ae (ae_restrict_of_ae (hR.isLimitPolicy.ae_mem.mono fun ω hω ↦ ?_))
          refine iSup₂_le fun v hv ↦ ?_
          have h1 := hW ω hω.2 v ⟨hv.1, hv.2.trans (hittingBtwn_le ω)⟩
          have h2 : W ω ≤ 1 + W ω ^ 4 := by
            nlinarith [hW0 ω, sq_nonneg (W ω - 1), sq_nonneg (W ω ^ 2 - 1)]
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (pow_nonneg (hW0 ω) 4),
            ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
          exact ENNReal.ofReal_le_ofReal
            (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)))
      _ ≤ ENNReal.ofReal √ζ * (R F + C * R F) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
            setLIntegral_one]
          gcongr
      _ = _ := by
          rw [hRF, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
            ← ENNReal.ofReal_add measureReal_nonneg (by positivity),
            ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
          congr 1
          ring

omit [Nontrivial α] in
/-- **The payoff of a window**: `∑_k ∫_(u, κ] c_u dτ_k = c_u (κ - u)`. -/
lemma integral_window_eq (hR : IsLimitPolicy α R) {κ : Omega α → I}
    (hκM : Measurable κ) (hκ : ∀ ω, κ ω ∈ Set.Icc u t) {ν : α → Measure (Omega α × I)}
    (hνf : ∀ k, IsFiniteMeasure (ν k))
    (hν : ∀ k, ∀ f : Omega α × I → ℝ, Integrable f (ν k) →
      Integrable (fun ω ↦ ∫ v in Set.Ioc u (κ ω), f (ω, v) ∂clockMeasure ω.2 k) (R.restrict F) ∧
      ∫ p, f p ∂ν k = ∫ ω in F, ∫ v in Set.Ioc u (κ ω), f (ω, v) ∂clockMeasure ω.2 k ∂R)
    {m : α → Omega α × I → ℝ} (hm : ∀ k, Integrable (m k) (ν k)) {c : Omega α → ℝ}
    (hc : Measurable c) {M : ℝ} (hcM : ∀ ω, |c ω| ≤ M) :
    ∫ ω in F, ∑ k, ∫ v in Set.Ioc u (κ ω), (m k (ω, v) - c ω) ∂clockMeasure ω.2 k ∂R =
      ∑ k, ∫ p, m k p ∂ν k - (((t : ℝ) - u) * ∫ ω in F, c ω ∂R -
        ∫ ω in F, c ω * ((t : ℝ) - κ ω) ∂R) := by
  have := hR.isProbabilityMeasure
  have hci : ∀ k, Integrable (fun p : Omega α × I ↦ c p.1) (ν k) := fun k ↦
    Integrable.of_bound (hc.comp measurable_fst).aestronglyMeasurable M
      (ae_of_all _ fun p ↦ hcM p.1)
  have h1 := fun k ↦ hν k (fun p ↦ m k p - c p.1) ((hm k).sub (hci k))
  have h2 := fun k ↦ hν k (fun p ↦ c p.1) (hci k)
  rw [integral_finsetSum _ fun k _ ↦ (h1 k).1]
  simp only [← (h1 _).2]
  simp only [integral_sub (hm _) (hci _), Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_congr rfl fun k _ ↦ (h2 k).2, ← integral_finsetSum _ fun k _ ↦ (h2 k).1,
    ← integral_const_mul, ← integral_sub]
  · refine integral_congr_ae (ae_restrict_of_ae (hR.ae_mem.mono fun ω hω ↦ ?_))
    have h3 : ∀ k, (clockMeasure ω.2 k).real (Set.Ioc u (κ ω)) = ω.2 (κ ω) k - ω.2 u k :=
      fun k ↦ by
        rw [measureReal_def, clockMeasure_Ioc (hω.2.1 k),
          ENNReal.toReal_ofReal (sub_nonneg.2 (hω.2.1 k (hκ ω).1))]
    simp only [setIntegral_const, h3, smul_eq_mul]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hω.2.2.2, hω.2.2.2]
    ring
  · exact (Integrable.of_bound hc.aestronglyMeasurable M (ae_of_all _ hcM)).const_mul _
  · refine Integrable.of_bound (hc.mul (measurable_const.sub
      (measurable_subtypeVal.comp hκM))).aestronglyMeasurable (M * 1) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h4 : (κ ω : ℝ) ≤ t := (hκ ω).2
    have h5 := (κ ω).property.1
    exact mul_le_mul (hcM ω) (abs_le.2 ⟨by linarith, by linarith [t.property.2]⟩) (abs_nonneg _)
      ((abs_nonneg _).trans (hcM ω))

end Steps

/-- [INC-P017, Lemma `lem:window`] **Optimality on short windows**: the frozen statement
`Incognita.Statements.P017.window`. -/
theorem window
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsGoodPolicy α Q)
    {ρ : MeasureTheory.Measure (α → ℝ)}
    (hρ : Incognita.StochasticBandits.LimitGame.IsLeastFavourableLimit α ρ)
    {𝒦 : Set ((α → ℝ) × (α → ℝ))}
    (h𝒦 : 𝒦 ⊆ Incognita.StochasticBandits.LimitGame.stateSpace α) (hcomp : IsCompact 𝒦)
    {η : ℝ} (hη : 0 < η) (hη' : ∀ s ∈ 𝒦, ∀ k, η ≤ s.2 k / 4) :
    ∃ C : ℝ, ∀ u t : unitInterval, 0 < u → u < t →
      ∀ F : Set (Incognita.StochasticBandits.LimitGame.Omega α),
      @MeasurableSet _ (Incognita.StochasticBandits.LimitGame.invariantFiltration α u) F →
      (∀ ω ∈ F, Incognita.StochasticBandits.LimitGame.pathState u ω ∈ 𝒦) →
      ∀ Q' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
      Incognita.StochasticBandits.LimitGame.IsInvariantPolicy α Q' →
      Q'.trim ((Incognita.StochasticBandits.LimitGame.filtration α).le u) =
        Q.trim ((Incognita.StochasticBandits.LimitGame.filtration α).le u) →
      Q'.restrict Fᶜ = Q.restrict Fᶜ →
      ∀ κ : Incognita.StochasticBandits.LimitGame.Omega α → unitInterval,
      κ = MeasureTheory.hittingBtwn Incognita.StochasticBandits.LimitGame.pathState
        (Incognita.StochasticBandits.LimitGame.closeStates 𝒦 η)ᶜ u t →
      (∀ c : (α → ℝ) × (α → ℝ) → ℝ, Measurable c →
        (∀ s, |c s| ≤ sSup {x | ∃ k, ∃ r ∈ Set.Ioc (0 : ℝ) 1, ∃ s' ∈ 𝒦,
          x = |Incognita.StochasticBandits.LimitGame.postMean ρ r s' k|}) →
            ∫ ω in F, ∑ k, ∫ v in Set.Ioc u (κ ω),
                (Incognita.StochasticBandits.LimitGame.postMean ρ t
                    (Incognita.StochasticBandits.LimitGame.pathState v ω) k -
                  c (Incognita.StochasticBandits.LimitGame.pathState u ω))
                ∂Incognita.StochasticBandits.LimitGame.clockMeasure ω.2 k ∂Q' ≤
            ∫ ω in F, ∑ k, ∫ v in Set.Ioc u (κ ω),
                (Incognita.StochasticBandits.LimitGame.postMean ρ t
                    (Incognita.StochasticBandits.LimitGame.pathState v ω) k -
                  c (Incognita.StochasticBandits.LimitGame.pathState u ω))
                ∂Incognita.StochasticBandits.LimitGame.clockMeasure ω.2 k ∂Q +
              C * ((t : ℝ) - u) ^ 3 * Q.real F) ∧
      ∀ R : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
        R = Q ∨ R = Q' →
        R.real (F ∩ {ω | κ ω < t}) ≤ C * ((t : ℝ) - u) ^ 2 * Q.real F ∧
        ∫⁻ ω in F, ⨆ v ∈ Set.Icc u (κ ω),
            ENNReal.ofReal (Incognita.StochasticBandits.LimitGame.stateDist
              (Incognita.StochasticBandits.LimitGame.pathState v ω)
              (Incognita.StochasticBandits.LimitGame.pathState u ω)) ∂R ≤
          ENNReal.ofReal (C * Real.sqrt ((t : ℝ) - u) * Q.real F) := by
  have hQi := hQ.isInvariantPolicy
  have hm4 : ∀ s ∈ 𝒦, ∀ k, 4 * η ≤ s.2 k := fun s hs k ↦ by linarith [hη' s hs k]
  have hm1 : ∀ s ∈ 𝒦, ∀ k, 3 * η + η ≤ s.2 k := fun s hs k ↦ by linarith [hm4 s hs k]
  have hm2 : ∀ s ∈ 𝒦, ∀ k, 2 * η + 2 * η ≤ s.2 k := fun s hs k ↦ by linarith [hm4 s hs k]
  have hG := isClosed_closeStates hcomp hη.le (by positivity) hm1
  have hG2 := isClosed_closeStates hcomp (by positivity) (by positivity) hm2
  have hsub : closeStates 𝒦 η ⊆ closeStates 𝒦 (2 * η) := fun s ⟨h, s', hs', hd⟩ ↦
    ⟨h, s', hs', hd.trans (by linarith)⟩
  obtain ⟨C₁, hC₁, hb⟩ := exists_forall_mul_stateLikelihood_le hcomp (by positivity) hm2
  obtain ⟨C₀, hC₀⟩ := exists_stateDist_le (α := α) (m := 4 * η) (by positivity)
  set M : ℝ := sSup {x | ∃ k, ∃ r ∈ Set.Ioc (0 : ℝ) 1, ∃ s' ∈ 𝒦, x = |postMean ρ r s' k|}
  set C₂ : ℝ := C₀ / η ^ 4
  have hC₂ : 0 ≤ C₂ := by positivity
  set K : ℝ := (Fintype.card α : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  refine ⟨(2 * K * C₁ + 2 * |M|) * C₂ + C₂ + (1 + C₀), fun u t hu hut F hF hFK Q' hQ' htrim hcompl
    κ hκdef ↦ ?_⟩
  have := hQi.isLimitPolicy.isProbabilityMeasure
  have := hQ'.isLimitPolicy.isProbabilityMeasure
  have hFm := (invariantFiltration α).le u _ hF
  have hζ : (0 : ℝ) < (t : ℝ) - u := sub_pos.2 hut
  have hQF : Q' F = Q F := by
    rw [← trim_measurableSet_eq ((filtration α).le u) hF.1, htrim,
      trim_measurableSet_eq ((filtration α).le u) hF.1]
  have hQFr : Q'.real F = Q.real F := by rw [measureReal_def, hQF, measureReal_def]
  -- an event of probability `0`
  rcases eq_or_ne (Q F) 0 with h0 | h0
  · have h1 : ∀ R, R = Q ∨ R = Q' → R F = 0 := by
      rintro R (rfl | rfl)
      exacts [h0, hQF.trans h0]
    refine ⟨fun c _ _ ↦ ?_, fun R hR ↦ ?_⟩
    · rw [Measure.restrict_eq_zero.2 (h1 Q' (Or.inr rfl)), Measure.restrict_eq_zero.2 h0]
      simp [measureReal_def, h0]
    · rw [Measure.restrict_eq_zero.2 (h1 R hR), measureReal_def,
        measure_mono_null Set.inter_subset_left (h1 R hR)]
      simp [measureReal_def, h0]
  -- the time `u` is bounded below
  have hu4 : 4 * η ≤ u := by
    obtain ⟨ω, hωF, hω⟩ : ∃ ω, ω ∈ F ∧ ω.2 ∈ allocations α := by
      by_contra hcon
      push Not at hcon
      exact h0 (measure_mono_null (t := {ω | ω.1 0 = 0 ∧ ω.2 ∈ allocations α}ᶜ)
        (fun ω hω h ↦ hcon ω hω h.2) hQi.isLimitPolicy.ae_mem)
    obtain ⟨k⟩ : Nonempty α := inferInstance
    have h1 : 4 * η ≤ ω.2 u k := hm4 _ (hFK ω hωF) k
    refine h1.trans ?_
    rw [← hω.2.2 u]
    exact Finset.single_le_sum (f := fun k ↦ ω.2 u k) (fun k _ ↦ by
      have h2 : 4 * η ≤ ω.2 u k := hm4 _ (hFK ω hωF) k
      linarith) (Finset.mem_univ k)
  obtain ⟨W, hWm, hW0, hW, hWC⟩ := hC₀ u t hu4 hut
  have hstep : ∀ R, R = Q ∨ R = Q' → R.real (F ∩ {ω | κ ω < t}) ≤
        C₂ * ((t : ℝ) - u) ^ 2 * Q.real F ∧
      ∫⁻ ω in F, ⨆ v ∈ Set.Icc u (κ ω),
          ENNReal.ofReal (stateDist (pathState v ω) (pathState u ω)) ∂R ≤
        ENNReal.ofReal ((1 + C₀) * √((t : ℝ) - u) * Q.real F) := by
    rintro R (rfl | rfl)
    · rw [hκdef]
      exact exit_and_move hQi hη hm4 hG hu hut hF hFK hWm hW0 hW (hWC _ hQi F hF)
    · rw [hκdef, ← hQFr]
      exact exit_and_move hQ' hη hm4 hG hu hut hF hFK hWm hW0 hW (hWC _ hQ' F hF)
  have hq : 0 ≤ Q.real F := measureReal_nonneg
  refine ⟨fun c hc hcM ↦ ?_, fun R hR ↦ ⟨(hstep R hR).1.trans ?_, (hstep R hR).2.trans
    (ENNReal.ofReal_le_ofReal ?_)⟩⟩
  rotate_left
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hq
    have : 0 ≤ (2 * K * C₁ + 2 * |M|) * C₂ := by positivity
    linarith [C₀.coe_nonneg]
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hq
    have : 0 ≤ (2 * K * C₁ + 2 * |M|) * C₂ := by positivity
    linarith
  -- `(eq:window)`
  have hκ : ∀ ω, κ ω ∈ Set.Icc u t := fun ω ↦ by rw [hκdef]; exact hittingBtwn_mem_Icc hut.le ω
  have hκm : ∀ v ≤ t, MeasurableSet[invariantFiltration α v] {ω | κ ω < v} := fun v hv ↦ by
    rw [hκdef]; exact measurableSet_hittingBtwn_lt hG hu hv
  have hκM := measurable_of_forall_lt hκ hκm
  have hFG : ∀ ω ∈ F, ∀ v ∈ Set.Ioc u (κ ω), pathState v ω ∈ closeStates 𝒦 (2 * η) :=
    fun ω _ v hv ↦ by
      rw [hκdef] at hv
      exact hsub (pathState_mem_of_le_hittingBtwn hG hv)
  have hκG : ∀ R, R = Q ∨ R = Q' → ∀ᵐ ω ∂R, ω ∈ F → κ ω < t →
      ∃ b > κ ω, ∀ v ∈ Set.Ioc (κ ω) b, pathState v ω ∈ closeStates 𝒦 (2 * η) := fun R hR ↦ by
    have h1 : IsLimitPolicy α R := by
      rcases hR with rfl | rfl
      exacts [hQi.isLimitPolicy, hQ'.isLimitPolicy]
    filter_upwards [h1.ae_mem] with ω hω hωF hωt
    rw [hκdef] at hωt ⊢
    exact exists_pathState_mem_closeStates h𝒦 hη (by positivity) hm1 hG hω.2 hu hut.le
      (hFK ω hωF) hωt
  choose ν hνf hνa hν hνi using fun k ↦ exists_window_measure hQi.isLimitPolicy hFm hκM u k
  choose ν' hνf' hνa' hν' hνi' using fun k ↦ exists_window_measure hQ'.isLimitPolicy hFm hκM u k
  set e : ℝ := C₂ * ((t : ℝ) - u) ^ 2 * Q.real F
  have he : 0 ≤ e := by positivity
  have hmain := sum_integral_postMean_sub_le hQ hρ hQ' hu hut.le hF htrim hcompl hκ hκm hC₁
    hG2.measurableSet hb hκG hFG (fun R hR ↦ (hstep R hR).1) hνf hνf' hνa hνa' hν hν'
  -- the posterior means are integrable for `ν_k`
  have hρf : IsFiniteMeasure ρ := ⟨hρ.mass_le_one.trans_lt ENNReal.one_lt_top⟩
  have hgood : ∀ p : Omega α × I,
      p.1 ∈ F ∧ p.1.2 ∈ allocations α ∧ p.2 ∈ Set.Ioc u (κ p.1) →
      p.1.2 ∈ allocations α ∧ 0 < p.2 ∧ ∀ g : α → ℝ, ∑ k, g k = 0 →
        (1 + ∑ k, g k ^ 2) ^ 2 * invariantLikelihood g p.2 p.1 ≤ C₁ := fun p hp ↦ by
    have hp0 : 0 < p.2 := unitInterval.nonneg'.trans_lt hp.2.2.1
    refine ⟨hp.2.1, hp0, fun g hg ↦ ?_⟩
    rw [← stateLikelihood_pathState hp0 hp.2.1]
    exact hb _ (hFG _ hp.1 _ hp.2.2) g hg
  have hmi := fun k ↦ (integral_mul_integral_invariantLikelihood hρ.isExchangeablePrior (t : ℝ) k
    ((hνa k).mono hgood)).1
  have hmi' := fun k ↦ (integral_mul_integral_invariantLikelihood hρ.isExchangeablePrior (t : ℝ) k
    ((hνa' k).mono hgood)).1
  have hst := measurable_pathState_invariantFiltration (α := α) u
  have hcu : Measurable fun ω : Omega α ↦ c (pathState u ω) :=
    hc.comp (hst.mono ((invariantFiltration α).le u) le_rfl)
  rw [integral_window_eq hQi.isLimitPolicy hκM hκ hνf hνi hmi hcu fun ω ↦ hcM _,
    integral_window_eq hQ'.isLimitPolicy hκM hκ hνf' hνi' hmi' hcu fun ω ↦ hcM _]
  -- the terms of `c` before `u` are the same, and those after `κ` are small
  have hpast : ∫ ω in F, c (pathState u ω) ∂Q' = ∫ ω in F, c (pathState u ω) ∂Q := by
    have h1 : StronglyMeasurable[filtration α u] (F.indicator fun ω ↦ c (pathState u ω)) :=
      ((hc.comp (hst.mono (fun _ h ↦ h.1) le_rfl)).stronglyMeasurable).indicator hF.1
    rw [← integral_indicator hFm, ← integral_indicator hFm,
      integral_trim ((filtration α).le u) h1, htrim, ← integral_trim ((filtration α).le u) h1]
  have hafter : ∀ R, R = Q ∨ R = Q' →
      |∫ ω in F, c (pathState u ω) * ((t : ℝ) - κ ω) ∂R| ≤ |M| * ((t : ℝ) - u) * e := fun R hR ↦ by
    have : IsProbabilityMeasure R := by rcases hR with rfl | rfl <;> infer_instance
    have hE : MeasurableSet {ω | κ ω < t} := hκM measurableSet_Iio
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {ω | κ ω < t}) fun ω hω ↦ by
      rw [le_antisymm (hκ ω).2 (not_lt.1 hω), sub_self, mul_zero], ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := |M| * ((t : ℝ) - u)) (measure_lt_top _ _)
      fun ω _ ↦ ?_).trans ?_
    · have h1 : (u : ℝ) ≤ κ ω := (hκ ω).1
      have h2 : (κ ω : ℝ) ≤ t := (hκ ω).2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (t : ℝ) - κ ω)]
      exact mul_le_mul ((hcM _).trans (le_abs_self M)) (by linarith) (by linarith) (abs_nonneg M)
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [measureReal_restrict_apply hE, Set.inter_comm]
      exact (hstep R hR).1
  have h1 := abs_le.1 (hafter Q (Or.inl rfl))
  have h2 := abs_le.1 (hafter Q' (Or.inr rfl))
  rw [Finset.sum_sub_distrib] at hmain
  rw [hpast]
  have h3 : ((2 * K * C₁ + 2 * |M|) * C₂ + C₂ + (1 + C₀)) * ((t : ℝ) - u) ^ 3 * Q.real F =
      2 * K * C₁ * ((t : ℝ) - u) * e + 2 * (|M| * ((t : ℝ) - u) * e) +
        (C₂ + (1 + C₀)) * ((t : ℝ) - u) ^ 3 * Q.real F := by
    simp only [e]; ring
  have h4 : 0 ≤ (C₂ + (1 + C₀)) * ((t : ℝ) - u) ^ 3 * Q.real F := by positivity
  rw [h3]
  linarith [h1.1, h1.2, h2.1, h2.2]

end Incognita.Exploration.P017
