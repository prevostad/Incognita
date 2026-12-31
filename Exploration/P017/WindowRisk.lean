/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P017.WindowTime

/-! # The risks of two policies that differ on a window

Steps 2 and 3 of the proof of [INC-P017, Lemma `lem:window`]. Let `Q` and `Q'` be two invariant
policies with the same law of the paths stopped at `u`, and of the paths outside `F ∈ 𝒥_u`.

* `riskAt_toReal_sub_eq`: `r_t(Q, g) - r_t(Q', g)` is the difference of the
  `E[1_F Λ_g(t) ∑_k g_k (τ_k(t) - τ_k(u))]` under `Q'` and `Q`;
* `lintegral_clock_le_add`: these expectations change by at most
  `(t - u) E[1_F 1{κ < t} Λ_g(t)]` when `τ_k(t)` is replaced by `τ_k(κ)`.

Draft (not reviewed, namespace `Incognita.Exploration.P017`): a step of the proof of
[INC-P017, Lemma `lem:window`]. It waits for the proof pull request of `window`, which moves it to
`Incognita/P017/`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal unitInterval

namespace Incognita.Exploration.P017

open Incognita.P017 Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] {R Q Q' : Measure (Omega α)}
  {u t : I} {F : Set (Omega α)}

omit [Fintype α] [Nontrivial α] [DecidableEq α] in
lemma measurable_ofReal_clock [Finite α] (v : I) (k : α) :
    Measurable fun ω : Omega α ↦ ENNReal.ofReal (ω.2 v k) :=
  (Continuous.measurable (by fun_prop) : Measurable fun ω : Omega α ↦ ω.2 v k).ennreal_ofReal

/-- `E_R[ℓ_g(t) τ_k(t)]` is the sum of the part of the paths outside `F`, of the part of `τ_k(u)` on
`F`, and of the part of `τ_k(t) - τ_k(u)` on `F`, for `F ∈ 𝒥_u`. -/
lemma lintegral_likelihoodAt_mul_clock_eq (hR : IsInvariantPolicy α R) (hu : 0 < u) (hut : u ≤ t)
    (hF : MeasurableSet[invariantFiltration α u] F) (g : α → ℝ) (k : α) :
    ∫⁻ ω, ENNReal.ofReal (likelihoodAt g t ω) * ENNReal.ofReal (ω.2 t k) ∂R =
      ∫⁻ ω in Fᶜ, ENNReal.ofReal (likelihoodAt g t ω) * ENNReal.ofReal (ω.2 t k) ∂R +
      (∫⁻ ω, ENNReal.ofReal (likelihoodAt g u ω) *
          F.indicator (fun ω ↦ ENNReal.ofReal (ω.2 u k)) ω ∂R +
        ∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g t ω) *
          ENNReal.ofReal (ω.2 t k - ω.2 u k) ∂R) := by
  have hFm := (invariantFiltration α).le u _ hF
  have hle : ∀ s : I, invariantFiltration α s ≤ filtration α s := fun s _ h ↦ h.1
  have hℓ := fun s ↦ measurable_ofReal_likelihoodAt' (T := I) g s
  -- the part of `τ_k(u)`: `ℓ_g` is a martingale
  have h1 : Measurable[invariantFiltration α u]
      (F.indicator fun ω : Omega α ↦ ENNReal.ofReal (ω.2 u k)) :=
    (measurable_clock_invariantFiltration u k).ennreal_ofReal.indicator hF
  have h1' := h1.mono (hle u) le_rfl
  rw [← lintegral_likelihood_mul hR.isLimitPolicy g u h1', lintegral_likelihood_mul
    hR.isLimitPolicy g t (h1'.mono ((filtration α).mono hut) le_rfl)]
  -- the part of the increment: `(eq:flat)`
  have h2 : Measurable[invariantFiltration α t]
      (F.indicator fun ω : Omega α ↦ ENNReal.ofReal (ω.2 t k - ω.2 u k)) :=
    ((measurable_clock_invariantFiltration t k).sub
      ((measurable_clock_invariantFiltration u k).mono ((invariantFiltration α).mono hut)
        le_rfl)).ennreal_ofReal.indicator ((invariantFiltration α).mono hut _ hF)
  have h3 : ∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g t ω) *
      ENNReal.ofReal (ω.2 t k - ω.2 u k) ∂R = ∫⁻ ω, ENNReal.ofReal (likelihoodAt g t ω) *
        F.indicator (fun ω ↦ ENNReal.ofReal (ω.2 t k - ω.2 u k)) ω ∂R := by
    rw [flat_likelihood hR (hu.trans_le hut) g h2, ← lintegral_indicator hFm]
    exact lintegral_congr fun ω ↦ by by_cases h : ω ∈ F <;> simp [h]
  have h4 : Measurable fun ω : Omega α ↦ ENNReal.ofReal (likelihoodAt g t ω) *
      F.indicator (fun ω ↦ ENNReal.ofReal (ω.2 u k)) ω :=
    (hℓ t).mul (h1.mono ((invariantFiltration α).le u) le_rfl)
  have h5 : Measurable fun ω : Omega α ↦
      ENNReal.ofReal (likelihoodAt g t ω) * ENNReal.ofReal (ω.2 t k) :=
    (hℓ t).mul (measurable_ofReal_clock t k)
  rw [h3, ← lintegral_add_left h4, ← lintegral_indicator hFm.compl,
    ← lintegral_add_left (h5.indicator hFm.compl)]
  refine lintegral_congr_ae (hR.isLimitPolicy.ae_mem.mono fun ω hω ↦ ?_)
  have h0 : 0 ≤ ω.2 u k := by simpa [hω.2.2.1] using hω.2.1 k (unitInterval.nonneg' (t := u))
  by_cases h : ω ∈ F
  · simp only [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.notMem_compl_iff.2 h), zero_add]
    rw [← mul_add, ← ENNReal.ofReal_add h0 (sub_nonneg.2 (hω.2.1 k hut)), add_sub_cancel]
  · simp [h]

/-- **The difference of the risks** (Step 2 of the proof of [INC-P017, Lemma `lem:window`]). -/
lemma riskAt_toReal_sub_eq (hQ : IsInvariantPolicy α Q) (hQ' : IsInvariantPolicy α Q')
    (hu : 0 < u) (hut : u ≤ t) (hF : MeasurableSet[invariantFiltration α u] F)
    (htrim : Q'.trim ((filtration α).le u) = Q.trim ((filtration α).le u))
    (hcompl : Q'.restrict Fᶜ = Q.restrict Fᶜ) (g : α → ℝ) :
    riskAt Q' g t ≠ ⊤ ∧
      (∀ R : Measure (Omega α), IsInvariantPolicy α R → ∀ k, ∫⁻ ω in F,
        ENNReal.ofReal (invariantLikelihood g t ω) * ENNReal.ofReal (ω.2 t k - ω.2 u k) ∂R ≠ ⊤) ∧
      (riskAt Q g t).toReal - (riskAt Q' g t).toReal = ∑ k, g k *
        ((∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g t ω) *
            ENNReal.ofReal (ω.2 t k - ω.2 u k) ∂Q').toReal -
          (∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g t ω) *
            ENNReal.ofReal (ω.2 t k - ω.2 u k) ∂Q).toReal) := by
  have hFm := (invariantFiltration α).le u _ hF
  have ht : 0 < t := hu.trans_le hut
  have hℓ := fun s ↦ measurable_ofReal_likelihoodAt' (T := I) g s
  set M : ℝ := ⨆ i, g i
  have hM : ∀ k, 0 ≤ M - g k := fun k ↦
    sub_nonneg.2 (le_ciSup (Set.finite_range g).bddAbove k)
  let T : Measure (Omega α) → α → ℝ≥0∞ := fun R k ↦
    ∫⁻ ω, ENNReal.ofReal (likelihoodAt g t ω) * ENNReal.ofReal (ω.2 t k) ∂R
  let b : Measure (Omega α) → α → ℝ≥0∞ := fun R k ↦ ∫⁻ ω in F,
    ENNReal.ofReal (invariantLikelihood g t ω) * ENNReal.ofReal (ω.2 t k - ω.2 u k) ∂R
  let c : α → ℝ≥0∞ := fun k ↦
    ∫⁻ ω in Fᶜ, ENNReal.ofReal (likelihoodAt g t ω) * ENNReal.ofReal (ω.2 t k) ∂Q +
      ∫⁻ ω, ENNReal.ofReal (likelihoodAt g u ω) *
          F.indicator (fun ω ↦ ENNReal.ofReal (ω.2 u k)) ω ∂Q
  -- the two policies have the same integrals of the functions of the paths stopped at `u`
  have hpast : ∀ φ : Omega α → ℝ≥0∞, Measurable[filtration α u] φ → ∫⁻ ω, φ ω ∂Q' = ∫⁻ ω, φ ω ∂Q :=
    fun φ hφ ↦ by
      rw [← lintegral_trim ((filtration α).le u) hφ, htrim, lintegral_trim ((filtration α).le u) hφ]
  have hTQ : ∀ k, T Q k = c k + b Q k := fun k ↦
    (lintegral_likelihoodAt_mul_clock_eq hQ hu hut hF g k).trans (add_assoc _ _ _).symm
  have hTQ' : ∀ k, T Q' k = c k + b Q' k := fun k ↦ by
    refine (lintegral_likelihoodAt_mul_clock_eq hQ' hu hut hF g k).trans ?_
    rw [hcompl, ← add_assoc]
    congr 2
    exact hpast _ ((measurable_ofReal_likelihoodAt g u).mul
      (((measurable_clock_invariantFiltration u k).ennreal_ofReal.indicator hF).mono
        (fun _ h ↦ h.1) le_rfl))
  have hT1 : ∀ R, IsInvariantPolicy α R → ∀ k, T R k ≤ 1 := fun R hR k ↦ by
    rw [← lintegral_likelihoodAt_unit hR.isLimitPolicy g t]
    refine lintegral_mono_ae (hR.isLimitPolicy.ae_mem.mono fun ω hω ↦ ?_)
    refine (mul_le_mul_right (ENNReal.ofReal_le_one.2 ?_) _).trans_eq (mul_one _)
    refine le_trans ?_ t.property.2
    rw [← hω.2.2.2 t]
    exact Finset.single_le_sum (f := fun k ↦ ω.2 t k) (fun k _ ↦ by
      simpa [hω.2.2.1] using hω.2.1 k (unitInterval.nonneg' (t := t))) (Finset.mem_univ k)
  have hbT : ∀ R, IsInvariantPolicy α R → ∀ k, b R k ≤ 1 := fun R hR k ↦ by
    refine le_trans ?_ (hT1 R hR k)
    simp only [T]
    rw [lintegral_likelihoodAt_mul_clock_eq hR hu hut hF g k]
    exact le_add_self.trans le_add_self
  have hbf : ∀ R, IsInvariantPolicy α R → ∀ k, b R k ≠ ⊤ := fun R hR k ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (hbT R hR k)
  have hcf : ∀ k, c k ≠ ⊤ := fun k ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans ((hTQ k).symm.trans_le (hT1 Q hQ k)))
  -- the risk
  have hrisk : ∀ R, IsInvariantPolicy α R →
      riskAt R g t = ∑ k, ENNReal.ofReal (M - g k) * T R k := fun R hR ↦ by
    simp only [T, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h1 : ∀ k ∈ Finset.univ, Measurable fun ω : Omega α ↦ ENNReal.ofReal (M - g k) *
        (ENNReal.ofReal (likelihoodAt g t ω) * ENNReal.ofReal (ω.2 t k)) := fun k _ ↦
      ((hℓ t).mul (measurable_ofReal_clock t k)).const_mul _
    rw [riskAt, ← lintegral_finsetSum _ h1]
    refine lintegral_congr_ae (hR.isLimitPolicy.ae_mem.mono fun ω hω ↦ ?_)
    have h0 : ∀ k, 0 ≤ ω.2 t k := fun k ↦ by
      simpa [hω.2.2.1] using hω.2.1 k (unitInterval.nonneg' (t := t))
    have hℓ0 : 0 ≤ likelihoodAt g t ω := (Real.exp_pos _).le
    dsimp only
    rw [lossAt, ENNReal.ofReal_mul hℓ0, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg (hM k) (h0 k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.ofReal_mul (hM k)]
    ring
  have hriskR : ∀ R, IsInvariantPolicy α R → (∀ k, T R k = c k + b R k) →
      (riskAt R g t).toReal = ∑ k, (M - g k) * ((c k).toReal + (b R k).toReal) := fun R hR h ↦ by
    rw [hrisk R hR, ENNReal.toReal_sum fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hT1 R hR k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hM k), h k,
      ENNReal.toReal_add (hcf k) (hbf R hR k)]
  -- the sum over the arms of the increments of the clocks is `t - u`
  have hsum : ∀ R, IsInvariantPolicy α R → ∑ k, b R k = ENNReal.ofReal ((t : ℝ) - u) *
      ∫⁻ ω, ENNReal.ofReal (likelihoodAt g u ω) * F.indicator 1 ω ∂R := fun R hR ↦ by
    have hind : Measurable[invariantFiltration α u] (F.indicator (1 : Omega α → ℝ≥0∞)) :=
      measurable_const.indicator hF
    have hinc : ∀ k, Measurable fun ω : Omega α ↦ ENNReal.ofReal (ω.2 t k - ω.2 u k) := fun k ↦
      (Continuous.measurable (by fun_prop) :
        Measurable fun ω : Omega α ↦ ω.2 t k - ω.2 u k).ennreal_ofReal
    have hΛ : Measurable fun ω : Omega α ↦ ENNReal.ofReal (invariantLikelihood g t ω) :=
      ((measurable_invariantLikelihood_invariantFiltration g t).mono
        ((invariantFiltration α).le t) le_rfl).ennreal_ofReal
    rw [flat_likelihood hR hu g hind, ← lintegral_invariantLikelihood_mul hR g hu hut hind,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [b]
    have h1 : ∀ k ∈ Finset.univ, Measurable fun ω : Omega α ↦
        ENNReal.ofReal (invariantLikelihood g t ω) * ENNReal.ofReal (ω.2 t k - ω.2 u k) :=
      fun k _ ↦ hΛ.mul (hinc k)
    rw [← lintegral_finsetSum _ h1, ← lintegral_indicator hFm]
    refine lintegral_congr_ae (hR.isLimitPolicy.ae_mem.mono fun ω hω ↦ ?_)
    by_cases h : ω ∈ F
    · simp only [Set.indicator_of_mem h, Pi.one_apply, mul_one]
      rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        sub_nonneg.2 (hω.2.1 k hut), Finset.sum_sub_distrib, hω.2.2.2, hω.2.2.2, mul_comm]
    · simp [h]
  have hsumR : ∑ k, (b Q' k).toReal = ∑ k, (b Q k).toReal := by
    have h1 := hpast (fun ω ↦ ENNReal.ofReal (likelihoodAt g u ω) * F.indicator 1 ω)
      ((measurable_ofReal_likelihoodAt g u).mul
        ((measurable_const.indicator hF).mono (fun _ h ↦ h.1) le_rfl))
    rw [← ENNReal.toReal_sum fun k _ ↦ hbf Q' hQ' k, ← ENNReal.toReal_sum fun k _ ↦ hbf Q hQ k,
      hsum Q' hQ', hsum Q hQ, h1]
  refine ⟨?_, hbf, ?_⟩
  · rw [hrisk Q' hQ']
    exact ENNReal.sum_ne_top.2 fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hT1 Q' hQ' k))
  · rw [hriskR Q hQ hTQ, hriskR Q' hQ' hTQ', ← Finset.sum_sub_distrib]
    have h1 : ∀ k, (M - g k) * ((c k).toReal + (b Q k).toReal) -
        (M - g k) * ((c k).toReal + (b Q' k).toReal) =
          M * (b Q k).toReal - M * (b Q' k).toReal +
            g k * ((b Q' k).toReal - (b Q k).toReal) := fun k ↦ by ring
    simp only [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumR,
      sub_self, zero_add]

omit [Nontrivial α] in
/-- After a random time `κ ∈ [u, t]` the clock of `k` increases by at most `t - u`, and only on
`{κ < t}`. -/
lemma lintegral_clock_le_add (hR : IsLimitPolicy α R) {κ : Omega α → I}
    (hκM : Measurable κ) (hκ : ∀ ω, κ ω ∈ Set.Icc u t) (g : α → ℝ) (k : α) :
    ∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g t ω) *
        clockMeasure ω.2 k (Set.Ioc u (κ ω)) ∂R ≤
      ∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g t ω) *
        ENNReal.ofReal (ω.2 t k - ω.2 u k) ∂R ∧
    ∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g t ω) *
        ENNReal.ofReal (ω.2 t k - ω.2 u k) ∂R ≤
      ∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g t ω) *
        clockMeasure ω.2 k (Set.Ioc u (κ ω)) ∂R + ENNReal.ofReal ((t : ℝ) - u) *
          ∫⁻ ω in F ∩ {ω | κ ω < t}, ENNReal.ofReal (invariantLikelihood g t ω) ∂R := by
  have hae : ∀ᵐ ω ∂R.restrict F, ω.2 ∈ allocations α :=
    ae_restrict_of_ae (hR.ae_mem.mono fun ω h ↦ h.2)
  refine ⟨lintegral_mono_ae (hae.mono fun ω hω ↦ ?_), ?_⟩
  · rw [clockMeasure_Ioc (hω.1 k)]
    gcongr
    exact hω.1 k (hκ ω).2
  · have hE : MeasurableSet {ω | κ ω < t} := hκM measurableSet_Iio
    have hΛ : Measurable fun ω : Omega α ↦ ENNReal.ofReal (invariantLikelihood g t ω) :=
      ((measurable_invariantLikelihood_invariantFiltration g t).mono
        ((invariantFiltration α).le t) le_rfl).ennreal_ofReal
    rw [Set.inter_comm, ← Measure.restrict_restrict hE, ← lintegral_indicator hE,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_right _ ((hΛ.indicator hE).const_mul _)]
    refine lintegral_mono_ae (hae.mono fun ω hω ↦ ?_)
    have h1 : 0 ≤ ω.2 (κ ω) k - ω.2 u k := sub_nonneg.2 (hω.1 k (hκ ω).1)
    have h2 : 0 ≤ ω.2 t k - ω.2 (κ ω) k := sub_nonneg.2 (hω.1 k (hκ ω).2)
    rw [clockMeasure_Ioc (hω.1 k), show ω.2 t k - ω.2 u k =
      (ω.2 (κ ω) k - ω.2 u k) + (ω.2 t k - ω.2 (κ ω) k) by ring, ENNReal.ofReal_add h1 h2, mul_add]
    refine add_le_add_right ?_ _
    by_cases h : κ ω < t
    · rw [Set.indicator_of_mem (show ω ∈ {ω | κ ω < t} from h), mul_comm]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      have h3 := clockMeasure_le_volume hω k (Set.Ioc (κ ω) t)
      rw [clockMeasure_Ioc (hω.1 k), unitInterval.volume_Ioc] at h3
      have h4 : (0 : ℝ) ≤ (t : ℝ) - κ ω := sub_nonneg.2 (hκ ω).2
      have h5 : (u : ℝ) ≤ κ ω := (hκ ω).1
      linarith [(ENNReal.ofReal_le_ofReal_iff h4).1 h3]
    · rw [le_antisymm (hκ ω).2 (not_lt.1 h)]
      simp

end Incognita.Exploration.P017
