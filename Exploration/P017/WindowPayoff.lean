/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P017.WindowLimit
public import Incognita.P017.Invariant

/-! # The payoffs of two policies on a window

Steps 2 to 4 of the proof of [INC-P017, Lemma `lem:window`], for a random time `κ ∈ [u, t]`. Under
Assumption `ass:good`, `∑_k E[1_F ∫_(u, κ] m_k(t, st(v)) dτ_k(v)]` is, for the policy `Q'`, at most
its value for `Q` plus `2 K C (t - u) e` (`sum_integral_postMean_sub_le`), where `C` bounds
`(1 + |g|²)² Λ_g(s)` near `𝒦` and `e` bounds the probabilities of `F ∩ {κ < t}`.

Draft (not reviewed, namespace `Incognita.Exploration.P017`): a step of the proof of
[INC-P017, Lemma `lem:window`]. It waits for the proof pull request of `window`, which moves it to
`Incognita/P017/`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.Exploration.P017

open Incognita.P017 Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {R Q Q' : Measure (Omega α)}
  {u t : I} {F : Set (Omega α)} {κ : Omega α → I} {C e : ℝ}

/-- For `g ∈ S`, `E_R[1_F Λ_g(t) (τ_k(t) - τ_k(u))]` is `∫ Λ_g dν`, for the measure `ν` of
`exists_window_measure`, up to `(t - u) C e / (1 + |g|²)²`. -/
lemma abs_toReal_sub_integral_le (hR : IsInvariantPolicy α R) (hu : 0 < u) (hut : u ≤ t)
    (hF : MeasurableSet[invariantFiltration α u] F) (hκ : ∀ ω, κ ω ∈ Set.Icc u t)
    (hκm : ∀ v ≤ t, MeasurableSet[invariantFiltration α v] {ω | κ ω < v})
    (hC : 0 ≤ C) {G : Set ((α → ℝ) × (α → ℝ))} (hG : MeasurableSet G)
    (hGC : ∀ s ∈ G, ∀ g : α → ℝ, ∑ k, g k = 0 → (1 + ∑ k, g k ^ 2) ^ 2 * stateLikelihood g s ≤ C)
    (hκG : ∀ᵐ ω ∂R, ω ∈ F → κ ω < t → ∃ b > κ ω, ∀ v ∈ Set.Ioc (κ ω) b, pathState v ω ∈ G)
    (hFG : ∀ ω ∈ F, ∀ v ∈ Set.Ioc u (κ ω), pathState v ω ∈ G)
    (he : R.real (F ∩ {ω | κ ω < t}) ≤ e) {k : α} {ν : Measure (Omega α × I)}
    (hν : ∀ f : Omega α × I → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂ν =
        ∫⁻ ω in F, ∫⁻ v in Set.Ioc u (κ ω), f (ω, v) ∂clockMeasure ω.2 k ∂R)
    {g : α → ℝ} (hg : ∑ k, g k = 0) :
    |(∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g t ω) *
        ENNReal.ofReal (ω.2 t k - ω.2 u k) ∂R).toReal -
      ∫ p, invariantLikelihood g p.2 p.1 ∂ν| ≤
        ((t : ℝ) - u) * (C / (1 + ∑ k, g k ^ 2) ^ 2) * e := by
  have := hR.isLimitPolicy.isProbabilityMeasure
  have hκM := measurable_of_forall_lt hκ hκm
  have hg0 : 0 < (1 + ∑ k, g k ^ 2) ^ 2 := by positivity
  have hM : ∀ s ∈ G, stateLikelihood g s ≤ C / (1 + ∑ k, g k ^ 2) ^ 2 := fun s hs ↦ by
    rw [le_div_iff₀ hg0, mul_comm]
    exact hGC s hs g hg
  set M : ℝ := C / (1 + ∑ k, g k ^ 2) ^ 2
  have hut' : (0 : ℝ) ≤ (t : ℝ) - u := sub_nonneg.2 hut
  have hbdd : ∀ ω ∈ F, ω.2 ∈ allocations α → ∀ v ∈ Set.Ioc u (κ ω),
      invariantLikelihood g v ω ≤ M := fun ω hωF hω v hv ↦ by
    rw [← stateLikelihood_pathState (unitInterval.nonneg'.trans_lt hv.1) hω]
    exact hM _ (hFG ω hωF v hv)
  have h1 := lintegral_invariantLikelihood_mul_clock hR g k hu hF hκ hκm hbdd
  rw [← hν _ (measurable_invariantLikelihood_prod g)] at h1
  obtain ⟨h2, h3⟩ := lintegral_clock_le_add (F := F) hR.isLimitPolicy hκM hκ g k
  rw [h1] at h2 h3
  have h4 := setLIntegral_invariantLikelihood_lt_le hR g hu hF hκ hκm hG hM hκG
  set A := ∫⁻ p, ENNReal.ofReal (invariantLikelihood g p.2 p.1) ∂ν
  set B := ∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g t ω) *
    ENNReal.ofReal (ω.2 t k - ω.2 u k) ∂R
  have hint : ∫ p, invariantLikelihood g p.2 p.1 ∂ν = A.toReal := by
    refine integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p ↦ (Real.exp_pos _).le) ?_
    exact (measurable_invariantLikelihood_joint.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have h5 : B ≤ A + ENNReal.ofReal ((t : ℝ) - u) *
      (ENNReal.ofReal M * R (F ∩ {ω | κ ω < t})) := h3.trans (by gcongr)
  have hAf : A ≠ ⊤ := by
    rw [← h1]
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← lintegral_invariantLikelihood hR g (hu.trans_le hut)]
    refine le_trans (lintegral_mono_ae ?_) (setLIntegral_le_lintegral F _)
    filter_upwards [ae_restrict_of_ae hR.isLimitPolicy.ae_mem] with ω hω
    exact (mul_le_mul_right ((clockMeasure_le_volume hω.2 k _).trans prob_le_one) _).trans_eq
      (mul_one _)
  have hBf : B ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) h5
  have hM0 : 0 ≤ M := by positivity
  rw [hint, abs_of_nonneg (sub_nonneg.2 ((ENNReal.toReal_le_toReal hAf hBf).2 h2)),
    sub_le_iff_le_add']
  have h6 := (ENNReal.toReal_le_toReal hBf (by finiteness)).2 h5
  rw [ENNReal.toReal_add hAf (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hut'] at h6
  refine h6.trans (add_le_add_right ?_ _)
  rw [mul_assoc]
  rw [ENNReal.toReal_ofReal hM0]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hM0) hut'

/-- **The payoff for a finite prior** (Step 2 of the proof of [INC-P017, Lemma `lem:window`]). If
`r_t(Q, g) - r_t(Q', g) ≥ D(g) - E` for `g ∈ S`, where `Q` satisfies Assumption `ass:good`, then
`∫ D dπ_t ≤ 1/(n+1) + E` for every prior `π` with `b(π) ≥ V_K - 1/(n+1)`. -/
lemma integral_le_of_forall_riskAt (hQ : IsGoodPolicy α Q) (hQ' : IsInvariantPolicy α Q')
    (ht : 0 < t) {D : (α → ℝ) → ℝ} (hD : Continuous D) {B E : ℝ}
    (hDB : ∀ g, ∑ k, g k = 0 → |D g| ≤ B)
    (hrisk : ∀ g, ∑ k, g k = 0 → riskAt Q' g t ≠ ⊤ ∧
      D g ≤ (riskAt Q g t).toReal - (riskAt Q' g t).toReal + E)
    {π : Measure (α → ℝ)} {n : ℕ} (hπ : IsProbabilityMeasure π)
    (hfin : ∃ F : Finset (α → ℝ), π (↑F)ᶜ = 0) (hπe : IsExchangeablePrior π)
    (hπV : value α ≤ invariantBayesValue α π + ((n : ℝ≥0∞) + 1)⁻¹) :
    ∫ g, D g ∂scaledPrior t π ≤ 1 / ((n : ℝ) + 1) + E := by
  have hVf : value α ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Incognita.P001.bounds (α := α)).2
  set V : ℝ := (value α).toReal
  have hV : value α = ENNReal.ofReal V := (ENNReal.ofReal_toReal hVf).symm
  have hs0 : 0 ≤ √(t : ℝ) := Real.sqrt_nonneg _
  have hs1 : √(t : ℝ) ≤ 1 := Real.sqrt_le_one.2 t.property.2
  have hS := (hπe.scaledPrior (t : ℝ)).ae_sum_eq_zero
  have hπt : IsProbabilityMeasure (scaledPrior (t : ℝ) π) := by
    unfold scaledPrior
    infer_instance
  have hDi : Integrable D (scaledPrior t π) :=
    Integrable.of_bound hD.aestronglyMeasurable B (hS.mono fun g hg ↦ hDB g hg)
  have hfi : Integrable (fun g ↦ V * √(t : ℝ) + E - D g) (scaledPrior t π) :=
    (integrable_const _).sub hDi
  -- the risk of `Q'` is at most `V √t + E - D`
  have h1 : ∀ᵐ g ∂scaledPrior t π, 0 ≤ V * √(t : ℝ) + E - D g ∧
      riskAt Q' g t ≤ ENNReal.ofReal (V * √(t : ℝ) + E - D g) := hS.mono fun g hg ↦ by
    obtain ⟨h2, h3⟩ := hrisk g hg
    have h4 : (riskAt Q g t).toReal ≤ V * √(t : ℝ) := by
      have h5 := hQ.riskAt_le t ht g
      rw [hV, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h5
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg ENNReal.toReal_nonneg hs0) h5
    have h6 : (riskAt Q' g t).toReal ≤ V * √(t : ℝ) + E - D g := by linarith
    exact ⟨ENNReal.toReal_nonneg.trans h6, (ENNReal.le_ofReal_iff_toReal_le h2
      (ENNReal.toReal_nonneg.trans h6)).2 h6⟩
  have h2 := (invariant_scaled ht hfin hπe hQ').trans (lintegral_mono_ae (h1.mono fun g h ↦ h.2))
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (h1.mono fun g h ↦ h.1),
    integral_sub (integrable_const _) hDi, integral_const, probReal_univ, one_smul] at h2
  have h3 : 0 ≤ V * √(t : ℝ) + E - ∫ g, D g ∂scaledPrior t π := by
    have h4 := integral_nonneg_of_ae (h1.mono fun g h ↦ h.1)
    rwa [integral_sub (integrable_const _) hDi, integral_const, probReal_univ, one_smul] at h4
  have h4 : ENNReal.ofReal (√(t : ℝ) * V) ≤ ENNReal.ofReal
      (V * √(t : ℝ) + E - ∫ g, D g ∂scaledPrior t π + √(t : ℝ) * (1 / ((n : ℝ) + 1))) := by
    rw [ENNReal.ofReal_add h3 (by positivity), ENNReal.ofReal_mul hs0, ENNReal.ofReal_mul hs0,
      ← hV]
    refine (mul_le_mul_right hπV _).trans ?_
    rw [mul_add]
    refine add_le_add h2 (mul_le_mul_right (le_of_eq ?_) _)
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity)
      zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  have h6 : √(t : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) :=
    mul_le_of_le_one_left (by positivity) hs1
  linarith

/-- **The payoffs on a window, up to `κ`** (Steps 2 to 4 of the proof of [INC-P017, Lemma
`lem:window`]). The measures `ν_k` and `ν'_k` are those of `exists_window_measure`, for `Q` and
`Q'`. -/
lemma sum_integral_postMean_sub_le (hQ : IsGoodPolicy α Q) {ρ : Measure (α → ℝ)}
    (hρ : IsLeastFavourableLimit α ρ) (hQ' : IsInvariantPolicy α Q') (hu : 0 < u) (hut : u ≤ t)
    (hF : MeasurableSet[invariantFiltration α u] F)
    (htrim : Q'.trim ((filtration α).le u) = Q.trim ((filtration α).le u))
    (hcompl : Q'.restrict Fᶜ = Q.restrict Fᶜ) (hκ : ∀ ω, κ ω ∈ Set.Icc u t)
    (hκm : ∀ v ≤ t, MeasurableSet[invariantFiltration α v] {ω | κ ω < v})
    (hC : 0 ≤ C) {G : Set ((α → ℝ) × (α → ℝ))} (hG : MeasurableSet G)
    (hGC : ∀ s ∈ G, ∀ g : α → ℝ, ∑ k, g k = 0 → (1 + ∑ k, g k ^ 2) ^ 2 * stateLikelihood g s ≤ C)
    (hκG : ∀ R, R = Q ∨ R = Q' → ∀ᵐ ω ∂R, ω ∈ F → κ ω < t →
      ∃ b > κ ω, ∀ v ∈ Set.Ioc (κ ω) b, pathState v ω ∈ G)
    (hFG : ∀ ω ∈ F, ∀ v ∈ Set.Ioc u (κ ω), pathState v ω ∈ G)
    (he : ∀ R, R = Q ∨ R = Q' → R.real (F ∩ {ω | κ ω < t}) ≤ e)
    {ν ν' : α → Measure (Omega α × I)} (hνf : ∀ k, IsFiniteMeasure (ν k))
    (hνf' : ∀ k, IsFiniteMeasure (ν' k))
    (hνa : ∀ k, ∀ᵐ p ∂ν k, p.1 ∈ F ∧ p.1.2 ∈ allocations α ∧ p.2 ∈ Set.Ioc u (κ p.1))
    (hνa' : ∀ k, ∀ᵐ p ∂ν' k, p.1 ∈ F ∧ p.1.2 ∈ allocations α ∧ p.2 ∈ Set.Ioc u (κ p.1))
    (hν : ∀ k, ∀ f : Omega α × I → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂ν k =
      ∫⁻ ω in F, ∫⁻ v in Set.Ioc u (κ ω), f (ω, v) ∂clockMeasure ω.2 k ∂Q)
    (hν' : ∀ k, ∀ f : Omega α × I → ℝ≥0∞, Measurable f → ∫⁻ p, f p ∂ν' k =
      ∫⁻ ω in F, ∫⁻ v in Set.Ioc u (κ ω), f (ω, v) ∂clockMeasure ω.2 k ∂Q') :
    ∑ k, (∫ p, postMean ρ t (pathState p.2 p.1) k ∂ν' k -
      ∫ p, postMean ρ t (pathState p.2 p.1) k ∂ν k) ≤
        2 * Fintype.card α * C * ((t : ℝ) - u) * e := by
  have ht : 0 < t := hu.trans_le hut
  have hρf : IsFiniteMeasure ρ := ⟨hρ.mass_le_one.trans_lt ENNReal.one_lt_top⟩
  have hut' : (0 : ℝ) ≤ (t : ℝ) - u := sub_nonneg.2 hut
  have he0 : 0 ≤ e := measureReal_nonneg.trans (he Q (Or.inl rfl))
  have hgood : ∀ p : Omega α × I,
      p.1 ∈ F ∧ p.1.2 ∈ allocations α ∧ p.2 ∈ Set.Ioc u (κ p.1) →
      p.1.2 ∈ allocations α ∧ 0 < p.2 ∧ ∀ g : α → ℝ, ∑ k, g k = 0 →
        (1 + ∑ k, g k ^ 2) ^ 2 * invariantLikelihood g p.2 p.1 ≤ C := fun p hp ↦ by
    have hp0 : 0 < p.2 := unitInterval.nonneg'.trans_lt hp.2.2.1
    refine ⟨hp.2.1, hp0, fun g hg ↦ ?_⟩
    rw [← stateLikelihood_pathState hp0 hp.2.1]
    exact hGC _ (hFG _ hp.1 _ hp.2.2) g hg
  have hgν := fun k ↦ (hνa k).mono hgood
  have hgν' := fun k ↦ (hνa' k).mono hgood
  let D : (α → ℝ) → ℝ := fun h ↦ ∑ k, h k * (∫ p, invariantLikelihood h p.2 p.1 ∂ν' k -
    ∫ p, invariantLikelihood h p.2 p.1 ∂ν k)
  have hDc : Continuous D := continuous_finsetSum _ fun k _ ↦ (continuous_apply k).mul
    ((continuous_integral_invariantLikelihood (hgν' k)).sub
      (continuous_integral_invariantLikelihood (hgν k)))
  -- the integral of `D` for the prior `ρ_t`, by Fubini
  have hDρ : ∫ g, D g ∂scaledPrior t ρ = ∑ k, (∫ p, postMean ρ t (pathState p.2 p.1) k ∂ν' k -
      ∫ p, postMean ρ t (pathState p.2 p.1) k ∂ν k) := by
    have h1 := fun k ↦ integral_mul_integral_invariantLikelihood hρ.isExchangeablePrior (t : ℝ) k
      (hgν k)
    have h2 := fun k ↦ integral_mul_integral_invariantLikelihood hρ.isExchangeablePrior (t : ℝ) k
      (hgν' k)
    have h3 : ∀ k ∈ Finset.univ, Integrable (fun h : α → ℝ ↦
        h k * ∫ p, invariantLikelihood h p.2 p.1 ∂ν' k -
          h k * ∫ p, invariantLikelihood h p.2 p.1 ∂ν k) (scaledPrior t ρ) :=
      fun k _ ↦ (h2 k).2.1.sub (h1 k).2.1
    simp only [D, mul_sub]
    rw [integral_finsetSum _ h3]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_sub (h2 k).2.1 (h1 k).2.1, (h1 k).2.2, (h2 k).2.2]
  rw [← hDρ]
  -- the decay of `D`
  set B : ℝ := ∑ k, C * ((ν' k).real Set.univ + (ν k).real Set.univ)
  have hB : 0 ≤ B := by positivity
  have hΛ : ∀ {ν₀ : Measure (Omega α × I)} [IsFiniteMeasure ν₀] {g : α → ℝ}, ∑ k, g k = 0 →
      (∀ᵐ p ∂ν₀, p.1.2 ∈ allocations α ∧ 0 < p.2 ∧ ∀ g : α → ℝ, ∑ k, g k = 0 →
        (1 + ∑ k, g k ^ 2) ^ 2 * invariantLikelihood g p.2 p.1 ≤ C) →
      |∫ p, invariantLikelihood g p.2 p.1 ∂ν₀| ≤
        C / (1 + ∑ k, g k ^ 2) ^ 2 * ν₀.real Set.univ := fun {ν₀ _ g} hg h ↦ by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const (h.mono fun p hp ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ invariantLikelihood g p.2 p.1 from
      (Real.exp_pos _).le), le_div_iff₀ (by positivity), mul_comm]
    exact hp.2.2 g hg
  have hDb : ∀ g : α → ℝ, ∑ k, g k = 0 → |D g| ≤ B / (1 + ∑ k, g k ^ 2) := fun g hg ↦ by
    have hr : 0 < 1 + ∑ k, g k ^ 2 := by positivity
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul]
    have h1 := (abs_sub _ _).trans (add_le_add (hΛ hg (hgν' k)) (hΛ hg (hgν k)))
    refine (mul_le_mul (abs_le_one_add_sum_sq g k) h1 (abs_nonneg _) hr.le).trans_eq ?_
    field_simp
  refine integral_scaledPrior_le hρ ht t.property.2 hDc hB hDb fun π n hπ hfin hπe hπV ↦ ?_
  refine integral_le_of_forall_riskAt hQ hQ' ht hDc (B := B) (fun g hg ↦ (hDb g hg).trans
    (div_le_self hB (le_add_of_nonneg_right (by positivity)))) (fun g hg ↦ ?_) hπ hfin hπe hπV
  -- the risks
  obtain ⟨h1, -, h3⟩ := riskAt_toReal_sub_eq hQ.isInvariantPolicy hQ' hu hut hF htrim hcompl g
  refine ⟨h1, ?_⟩
  rw [h3, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  have hr : 0 < 1 + ∑ k, g k ^ 2 := by positivity
  have h4 : ∀ k, |g k| * (C / (1 + ∑ k, g k ^ 2) ^ 2) ≤ C := fun k ↦ by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_left ((abs_le_one_add_sum_sq g k).trans ?_) hC
    nlinarith [show 0 ≤ ∑ k, g k ^ 2 by positivity]
  refine (Finset.sum_le_sum (g := fun _ ↦ 2 * C * ((t : ℝ) - u) * e) fun k _ ↦ ?_).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)
  have h5 := abs_toReal_sub_integral_le hQ.isInvariantPolicy hu hut hF hκ hκm hC hG hGC
    (hκG Q (Or.inl rfl)) hFG (he Q (Or.inl rfl)) (hν k) hg
  have h6 := abs_toReal_sub_integral_le hQ' hu hut hF hκ hκm hC hG hGC
    (hκG Q' (Or.inr rfl)) hFG (he Q' (Or.inr rfl)) (hν' k) hg
  set b := (∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g t ω) *
    ENNReal.ofReal (ω.2 t k - ω.2 u k) ∂Q).toReal
  set b' := (∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g t ω) *
    ENNReal.ofReal (ω.2 t k - ω.2 u k) ∂Q').toReal
  set a := ∫ p, invariantLikelihood g p.2 p.1 ∂ν k
  set a' := ∫ p, invariantLikelihood g p.2 p.1 ∂ν' k
  calc g k * (a' - a) - g k * (b' - b) = g k * ((b - a) - (b' - a')) := by ring
    _ ≤ |g k| * (|b - a| + |b' - a'|) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    _ ≤ |g k| * (((t : ℝ) - u) * (C / (1 + ∑ k, g k ^ 2) ^ 2) * e +
          ((t : ℝ) - u) * (C / (1 + ∑ k, g k ^ 2) ^ 2) * e) := by gcongr
    _ = 2 * (|g k| * (C / (1 + ∑ k, g k ^ 2) ^ 2)) * ((t : ℝ) - u) * e := by ring
    _ ≤ 2 * C * ((t : ℝ) - u) * e := by gcongr; exact h4 k

end Incognita.Exploration.P017
