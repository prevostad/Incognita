/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.GaussSmooth
public import Incognita.P017.Invariant
public import Incognita.P017.WindowPath
public import Incognita.StochasticBandits.TieWindows

/-! # Optimality on short windows

The proof of [INC-P017, Lemma `lem:window`], `Incognita.P017.window`: exits and moves (Step 1,
`exists_exit_and_move`), the risk at `t` in terms of the measures of `exists_window_measure` (Steps
2 and 3, `exists_abs_riskAt_toReal_sub_le`: the regret is a function of the clocks, so the risk of
`R ∈ 𝒲^inv` is a mean under the law `Λ_g(t) dR`), and the passage to the limit `ρ` of the priors
(Step 4, `integral_scaledPrior_le`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section

variable {α : Type*} [Fintype α] {R Q Q' : Measure (Omega α)} {u t : I} {F : Set (Omega α)}
  {κ : Omega α → I} {C e : ℝ}

omit [Fintype α] in
/-- The integral on `F` of a function that vanishes when `κ = t`. -/
lemma abs_setIntegral_le {μ : Measure (Omega α)} [IsFiniteMeasure μ] (hF : MeasurableSet F)
    {f : Omega α → ℝ} {L : ℝ} (h0 : ∀ ω, ¬κ ω < t → f ω = 0) (hL : ∀ᵐ ω ∂μ, |f ω| ≤ L) :
    |∫ ω in F, f ω ∂μ| ≤ L * μ.real (F ∩ {ω | κ ω < t}) := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hF
    (Set.inter_subset_left (t := {ω | κ ω < t})) fun ω hω ↦ h0 ω fun h ↦ hω.2 ⟨hω.1, h⟩]
  simpa only [Real.norm_eq_abs] using norm_setIntegral_le_of_norm_le_const_ae' (measure_lt_top μ _)
    (hL.mono fun ω h _ ↦ (Real.norm_eq_abs (f ω)).trans_le h)

variable [DecidableEq α]

/-- **The payoff of a window** in terms of the measures `ν_k` of `exists_window_measure`: the term
of `c` is `(t - u) E_R[1_F c]` when the window is not left before `t`. -/
lemma abs_payoff_sub_le (hR : IsLimitPolicy α R) (hF : MeasurableSet F)
    (hκ : ∀ ω, κ ω ∈ Set.Icc u t) (he : R.real (F ∩ {ω | κ ω < t}) ≤ e)
    {ν : α → Measure (Omega α × I)} (hνf : ∀ k, IsFiniteMeasure (ν k))
    (hν : ∀ k, ∀ f : Omega α × I → ℝ, Integrable f (ν k) →
      Integrable (fun ω ↦ ∫ v in Set.Ioc u (κ ω), f (ω, v) ∂clockMeasure ω.2 k) (R.restrict F) ∧
      ∫ p, f p ∂ν k = ∫ ω in F, ∫ v in Set.Ioc u (κ ω), f (ω, v) ∂clockMeasure ω.2 k ∂R)
    {m : α → Omega α × I → ℝ} (hm : ∀ k, Integrable (m k) (ν k)) {c : Omega α → ℝ}
    (hc : Measurable c) {M : ℝ} (hcM : ∀ ω, |c ω| ≤ M) :
    |∫ ω in F, ∑ k, ∫ v in Set.Ioc u (κ ω), (m k (ω, v) - c ω) ∂clockMeasure ω.2 k ∂R -
      (∑ k, ∫ p, m k p ∂ν k - ((t : ℝ) - u) * ∫ ω in F, c ω ∂R)| ≤ M * ((t : ℝ) - u) * e := by
  have := hR.isProbabilityMeasure
  have hM : 0 ≤ M := (abs_nonneg _).trans (hcM (0, 0))
  have hut : (0 : ℝ) ≤ (t : ℝ) - u := sub_nonneg.2 ((hκ (0, 0)).1.trans (hκ (0, 0)).2)
  have hci : ∀ k, Integrable (fun p : Omega α × I ↦ c p.1) (ν k) := fun k ↦
    .of_bound (hc.comp measurable_fst).aestronglyMeasurable M (ae_of_all _ fun p ↦ hcM p.1)
  have h1 := fun k ↦ hν k (fun p ↦ m k p - c p.1) ((hm k).sub (hci k))
  have h2 := fun k ↦ hν k (fun p ↦ c p.1) (hci k)
  have h3 : ∀ᵐ ω ∂R, ∑ k, ∫ v in Set.Ioc u (κ ω), c ω ∂clockMeasure ω.2 k = c ω * (κ ω - u) :=
    hR.ae_mem.mono fun ω hω ↦ by
      have h4 : ∀ k, (clockMeasure ω.2 k).real (Set.Ioc u (κ ω)) = ω.2 (κ ω) k - ω.2 u k :=
        fun k ↦ by rw [measureReal_def, clockMeasure_Ioc (hω.2.1 k),
          ENNReal.toReal_ofReal (sub_nonneg.2 (hω.2.1 k (hκ ω).1))]
      simp only [setIntegral_const, h4, smul_eq_mul]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hω.2.2.2, hω.2.2.2, mul_comm]
  rw [integral_finsetSum _ fun k _ ↦ (h1 k).1]
  simp only [← (h1 _).2]
  simp only [integral_sub (hm _) (hci _), Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun k _ ↦ (h2 k).2, ← integral_finsetSum _ fun k _ ↦ (h2 k).1,
    sub_sub_sub_cancel_left, ← integral_const_mul, ← integral_sub
      ((Integrable.of_bound hc.aestronglyMeasurable M (ae_of_all _ hcM)).const_mul _)
      (integrable_finsetSum _ fun k _ ↦ (h2 k).1),
    setIntegral_congr_ae (g := fun ω ↦ c ω * ((t : ℝ) - κ ω)) hF
      (h3.mono fun ω h _ ↦ by rw [h]; ring)]
  refine (abs_setIntegral_le (κ := κ) (t := t) (L := M * ((t : ℝ) - u)) hF (fun ω h ↦ ?_)
    (ae_of_all _ fun ω ↦ ?_)).trans (by gcongr)
  · rw [le_antisymm (hκ ω).2 (not_lt.1 h), sub_self, mul_zero]
  · have h4 : (κ ω : ℝ) ≤ t := (hκ ω).2
    have h5 : (u : ℝ) ≤ κ ω := (hκ ω).1
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h4)]
    exact mul_le_mul (hcM ω) (by linarith) (by linarith) hM

variable [Nontrivial α]

/-- **The risks at `t`** (Steps 2 and 3 of the proof of [INC-P017, Lemma `lem:window`]): the risk of
`R ∈ {Q, Q'}` is `-∑_k g_k ∫ Λ_g dν_k`, for the measures `ν_k` of `exists_window_measure`, up to an
error `C (t - u) e` and to a term `P` of the past at `u` and of the paths outside `F`. -/
lemma exists_abs_riskAt_toReal_sub_le (hinv : ∀ R, R = Q ∨ R = Q' → IsInvariantPolicy α R)
    (hu : 0 < u) (hF : MeasurableSet[invariantFiltration α u] F)
    (htrim : Q'.trim ((filtration α).le u) = Q.trim ((filtration α).le u))
    (hcompl : Q'.restrict Fᶜ = Q.restrict Fᶜ) (hκ : ∀ ω, κ ω ∈ Set.Icc u t)
    (hκm : ∀ v ≤ t, MeasurableSet[invariantFiltration α v] {ω | κ ω < v}) (hC : 0 ≤ C)
    {g : α → ℝ} (hκC : ∀ R, R = Q ∨ R = Q' → ∀ᵐ ω ∂R, ω ∈ F → κ ω < t →
      (1 + ∑ k, g k ^ 2) ^ 2 * invariantLikelihood g (κ ω) ω ≤ C)
    (he : ∀ R, R = Q ∨ R = Q' → R.real (F ∩ {ω | κ ω < t}) ≤ e) :
    ∃ P : ℝ, ∀ R, R = Q ∨ R = Q' → ∀ ν : α → Measure (Omega α × I),
      (∀ k, ∫⁻ p, ENNReal.ofReal (invariantLikelihood g p.2 p.1) ∂ν k =
        ∫⁻ ω in F, ENNReal.ofReal (invariantLikelihood g t ω) *
          clockMeasure ω.2 k (Set.Ioc u (κ ω)) ∂R) →
      riskAt R g t ≠ ⊤ ∧ |(riskAt R g t).toReal +
        ∑ k, g k * ∫ p, invariantLikelihood g p.2 p.1 ∂ν k - P| ≤ C * ((t : ℝ) - u) * e := by
  have hut : u ≤ t := (hκ (0, 0)).1.trans (hκ (0, 0)).2
  have hut' : (0 : ℝ) ≤ (t : ℝ) - u := sub_nonneg.2 hut
  have hle := (invariantFiltration α).le u
  have hFm := hle _ hF
  have hκM := measurable_of_forall_lt hκ hκm
  have hloss : ∀ v, Measurable[invariantFiltration α v] fun ω : Omega α ↦ lossAt g v ω := fun v ↦
    Finset.measurable_fun_sum _ fun k _ ↦ (measurable_clock_invariantFiltration v k).const_mul _
  set L : Omega α → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (invariantLikelihood g t ω)
  have hL : Measurable L := ((measurable_invariantLikelihood_invariantFiltration g t).mono
    ((invariantFiltration α).le t) le_rfl).ennreal_ofReal
  let ψ : Omega α → ℝ := fun ω ↦ lossAt g u ω + (⨆ i, g i) * ((t : ℝ) - u)
  -- the term of the past is the same for the two policies
  obtain ⟨P, hpast⟩ : ∃ P, ∀ R, R = Q ∨ R = Q' →
      ∫ ω in F, ψ ω ∂R.withDensity L + ∫ ω in Fᶜ, lossAt g t ω ∂R.withDensity L = P := by
    refine ⟨∫ ω in F, ψ ω ∂Q.withDensity L + ∫ ω in Fᶜ, lossAt g t ω ∂Q.withDensity L, ?_⟩
    rintro R (rfl | rfl)
    · rfl
    have hψ := ((hloss u).add_const ((⨆ i, g i) * ((t : ℝ) - u))).stronglyMeasurable
    rw [restrict_withDensity hFm.compl, restrict_withDensity hFm.compl, hcompl,
      setIntegral_trim hle hψ hF, setIntegral_trim hle hψ hF]
    congr 3
    refine @Measure.ext _ (invariantFiltration α u) _ _ fun A hA ↦ ?_
    have hm : Measurable[filtration α u] (A.indicator fun ω : Omega α ↦
        ENNReal.ofReal (invariantLikelihood g u ω)) :=
      ((measurable_invariantLikelihood_invariantFiltration g u).ennreal_ofReal.indicator hA).mono
        (fun _ h ↦ h.1) le_rfl
    rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA, withDensity_apply _ (hle _ hA),
      withDensity_apply _ (hle _ hA), setLIntegral_invariantLikelihood (hinv _ (.inr rfl)) g hu hut
      hA, setLIntegral_invariantLikelihood (hinv _ (.inl rfl)) g hu hut hA, ← lintegral_indicator
      (hle _ hA), ← lintegral_indicator (hle _ hA), ← lintegral_trim ((filtration α).le u) hm,
      htrim, lintegral_trim ((filtration α).le u) hm]
  refine ⟨P, fun R hRQ ν hν ↦ ?_⟩
  rw [← hpast R hRQ]
  have hR := hinv R hRQ
  have := hR.isLimitPolicy.isProbabilityMeasure
  have : IsProbabilityMeasure (R.withDensity L) := ⟨by
    rw [withDensity_apply _ .univ, setLIntegral_univ,
      lintegral_invariantLikelihood hR g (hu.trans_le hut)]⟩
  have hae : ∀ᵐ ω ∂R.withDensity L, ω.2 ∈ allocations α :=
    (withDensity_absolutelyContinuous _ _).ae_le (hR.isLimitPolicy.ae_mem.mono fun ω h ↦ h.2)
  have hτ : ∀ ω : Omega α, ω.2 ∈ allocations α → ∀ v k, 0 ≤ ω.2 v k ∧ ω.2 v k ≤ 1 :=
    fun ω hω v k ↦ by
      have h := Incognita.P001.sub_mem_Icc_of_mem_allocations hω (unitInterval.nonneg' (t := v)) k
      simp only [hω.2.1, Pi.zero_apply, sub_zero, Set.Icc.coe_zero] at h
      exact ⟨h.1, h.2.trans v.property.2⟩
  have hm : ∀ {w : Omega α → I}, Measurable w → ∀ k, Measurable fun ω : Omega α ↦ ω.2 (w ω) k :=
    fun hw k ↦ (Continuous.measurable (by fun_prop) :
      Measurable fun p : Omega α × I ↦ p.1.2 p.2 k).comp (measurable_id.prodMk hw)
  have hi : ∀ {w : Omega α → I}, Measurable w → ∀ k,
      Integrable (fun ω : Omega α ↦ ω.2 (w ω) k) (R.withDensity L) := fun {w} hw k ↦
    .of_bound (hm hw k).aestronglyMeasurable 1 (hae.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hτ ω hω _ k).1]; exact (hτ ω hω _ k).2)
  have hli : ∀ v, Integrable (fun ω : Omega α ↦ lossAt g v ω) (R.withDensity L) := fun v ↦
    integrable_finsetSum _ fun k _ ↦ (hi measurable_const k).const_mul _
  have hψi : Integrable ψ (R.withDensity L) := (hli u).add (integrable_const _)
  have hlψ : Integrable (fun ω ↦ lossAt g t ω - ψ ω) (R.withDensity L) := (hli t).sub hψi
  have hiκ : ∀ k, Integrable (fun ω : Omega α ↦ g k * (ω.2 (κ ω) k - ω.2 u k)) (R.withDensity L) :=
    fun k ↦ ((hi hκM k).sub (hi measurable_const k)).const_mul _
  -- the risk is the mean of the regret under `Λ_g(t) dR`
  have h1 : riskAt R g t = ∫⁻ ω, ENNReal.ofReal (lossAt g t ω) ∂R.withDensity L := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hL
      ((hloss t).mono ((invariantFiltration α).le t) le_rfl).ennreal_ofReal]
    exact (lintegral_congr fun ω ↦ ENNReal.ofReal_mul (Real.exp_pos _).le).trans
      (flat_likelihood hR (hu.trans_le hut) g (hloss t).ennreal_ofReal)
  have h2 : ∀ k, ∫ p, invariantLikelihood g p.2 p.1 ∂ν k =
      ∫ ω in F, (ω.2 (κ ω) k - ω.2 u k) ∂R.withDensity L := fun k ↦ by
    have h : Measurable fun ω : Omega α ↦ ω.2 (κ ω) k - ω.2 u k :=
      (hm hκM k).sub (hm measurable_const k)
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun p : Omega α × I ↦
      invariantLikelihood g p.2 p.1) (ae_of_all _ fun p ↦ (Real.exp_pos _).le)
      (measurable_invariantLikelihood_joint.comp measurable_prodMk_left).aestronglyMeasurable, hν,
      integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae (hae.mono fun ω hω ↦
        sub_nonneg.2 (hω.1 k (hκ ω).1))) h.aestronglyMeasurable,
      setLIntegral_withDensity_eq_setLIntegral_mul _ hL h.ennreal_ofReal hFm]
    refine congrArg _ (lintegral_congr_ae (ae_restrict_of_ae
      (hR.isLimitPolicy.ae_mem.mono fun ω hω ↦ ?_)))
    simp only [Pi.mul_apply, L, clockMeasure_Ioc (hω.2.1 k)]
  refine ⟨h1 ▸ (hli t).lintegral_lt_top.ne, ?_⟩
  -- the clocks at `t` are replaced by the clocks at `κ`
  have h3 : ∫ ω in F, ∑ k, g k * (ω.2 (κ ω) k - ω.2 t k) ∂R.withDensity L =
      ∫ ω in F, lossAt g t ω ∂R.withDensity L - ∫ ω in F, ψ ω ∂R.withDensity L +
        ∑ k, g k * ∫ p, invariantLikelihood g p.2 p.1 ∂ν k := by
    simp only [h2, ← integral_const_mul]
    rw [← integral_finsetSum _ fun k _ ↦ (hiκ k).integrableOn, ← integral_sub (hli t).integrableOn
      hψi.integrableOn, ← integral_add hlψ.integrableOn
        (integrable_finsetSum _ fun k _ ↦ hiκ k).integrableOn]
    refine setIntegral_congr_ae hFm (hae.mono fun ω hω _ ↦ ?_)
    simp only [ψ]
    rw [← hω.2.2 t, ← hω.2.2 u]
    simp only [lossAt, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [h1, ← integral_eq_lintegral_of_nonneg_ae (f := fun ω ↦ lossAt g t ω) (hae.mono fun ω hω ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sub_nonneg.2 (le_ciSup (Set.finite_range g).bddAbove
      k)) (hτ ω hω t k).1) (hli t).1, ← integral_add_compl hFm (hli t), add_right_comm,
    add_sub_add_right_eq_sub, add_sub_right_comm, ← h3]
  set r : ℝ := 1 + ∑ k, g k ^ 2
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  refine (abs_setIntegral_le (κ := κ) (t := t) (L := r * ((t : ℝ) - u)) hFm (fun ω h ↦ ?_)
    (hae.mono fun ω hω ↦ ?_)).trans ?_
  · simp [le_antisymm (hκ ω).2 (not_lt.1 h)]
  · calc _ ≤ ∑ k, r * (ω.2 t k - ω.2 (κ ω) k) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hω.1 k (hκ ω).2))]
          exact mul_le_mul_of_nonneg_right
            ((norm_le_pi_norm g k).trans (norm_prod_le_iff.1 (norm_monomials_le g)).1)
            (sub_nonneg.2 (hω.1 k (hκ ω).2))
      _ ≤ r * ((t : ℝ) - u) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, hω.2.2, hω.2.2]
          have h4 : (u : ℝ) ≤ κ ω := (hκ ω).1
          gcongr
  · have h4 := setLIntegral_invariantLikelihood_lt_le hR g hu hF hκ hκm (M := C / r ^ 2)
      ((hκC R hRQ).mono fun ω h h5 h6 ↦ (le_div_iff₀' (by positivity)).2 (h h5 h6))
    rw [← withDensity_apply _ (hFm.inter (show MeasurableSet {ω | κ ω < t} from
      hκM measurableSet_Iio))] at h4
    have h5 : (R.withDensity L).real (F ∩ {ω | κ ω < t}) ≤ C / r ^ 2 * e := by
      refine (ENNReal.toReal_mono (by finiteness) h4).trans ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      exact mul_le_mul_of_nonneg_left (he R hRQ) (by positivity)
    have he0 : 0 ≤ e := measureReal_nonneg.trans (he R hRQ)
    calc _ ≤ r * ((t : ℝ) - u) * (C / r ^ 2 * e) := by gcongr
      _ = C * ((t : ℝ) - u) * e / r := by field_simp
      _ ≤ _ := div_le_self (by positivity) hr

omit [DecidableEq α] in
/-- **The posterior means by Fubini's theorem**: for finite measures `ν_k` on the pairs of a path
and a time at which `(1 + |g|²)² Λ_g ≤ C` on `S`, the function `g ↦ ∑_k g_k ∫ Λ_g dν_k` is
continuous, `O(1 / (1 + |g|²))` on `S`, and has the integral `∑_k ∫ m_k(t, st) dν_k` for `ρ_t`. -/
lemma integral_sum_mul_integral_invariantLikelihood {ν : α → Measure (Omega α × I)}
    (hνf : ∀ k, IsFiniteMeasure (ν k)) {ρ : Measure (α → ℝ)} [IsFiniteMeasure ρ]
    (hρ : IsExchangeablePrior ρ) (t : ℝ) (hν : ∀ k, ∀ᵐ p ∂ν k, p.1.2 ∈ allocations α ∧ 0 < p.2 ∧
      ∀ g : α → ℝ, ∑ k, g k = 0 → (1 + ∑ k, g k ^ 2) ^ 2 * invariantLikelihood g p.2 p.1 ≤ C) :
    Continuous (fun g : α → ℝ ↦ ∑ k, g k * ∫ p, invariantLikelihood g p.2 p.1 ∂ν k) ∧
    (∃ B, ∀ g : α → ℝ, ∑ k, g k = 0 →
      |∑ k, g k * ∫ p, invariantLikelihood g p.2 p.1 ∂ν k| ≤ B / (1 + ∑ k, g k ^ 2)) ∧
    (∀ k, Integrable (fun p : Omega α × I ↦ postMean ρ t (pathState p.2 p.1) k) (ν k)) ∧
    Integrable (fun g : α → ℝ ↦ ∑ k, g k * ∫ p, invariantLikelihood g p.2 p.1 ∂ν k)
      (scaledPrior t ρ) ∧
    ∫ g, ∑ k, g k * ∫ p, invariantLikelihood g p.2 p.1 ∂ν k ∂scaledPrior t ρ =
      ∑ k, ∫ p, postMean ρ t (pathState p.2 p.1) k ∂ν k := by
  have : IsFiniteMeasure (scaledPrior t ρ) := by unfold scaledPrior; infer_instance
  have hpos : ∀ (g : α → ℝ) (p : Omega α × I), 0 ≤ invariantLikelihood g p.2 p.1 := fun g p ↦
    (Real.exp_pos _).le
  have hsq : ∀ g : α → ℝ, 0 ≤ ∑ k, g k ^ 2 := fun g ↦ by positivity
  -- a constant added to all the coordinates does not change `Λ_g`
  have hall : ∀ k, ∀ g : α → ℝ, ∀ᵐ p ∂ν k, ‖invariantLikelihood g p.2 p.1‖ ≤ C := fun k g ↦
    (hν k).mono fun p hp ↦ by
      set c : ℝ := -((Fintype.card α : ℝ)⁻¹ * ∑ j, g j)
      have h := hp.2.2 (g + fun _ ↦ c) (by
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, c]
        field_simp
        ring)
      rw [invariantLikelihood_add_const hp.2.1 hp.1] at h
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos g p)]
      exact (le_mul_of_one_le_left (hpos g p)
        (one_le_pow₀ (le_add_of_nonneg_right (hsq _)))).trans h
  have hq : ∀ k, Integrable (fun q : (α → ℝ) × (Omega α × I) ↦
      q.1 k * invariantLikelihood q.1 q.2.2 q.2.1) ((scaledPrior t ρ).prod (ν k)) := fun k ↦ by
    refine Integrable.of_bound (((measurable_pi_apply k).comp measurable_fst).mul
      measurable_invariantLikelihood_joint).aestronglyMeasurable C ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hρ.scaledPrior t).ae_sum_eq_zero,
      Measure.quasiMeasurePreserving_snd.ae (hν k)] with q hq1 hq2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos q.1 q.2)]
    refine (mul_le_mul_of_nonneg_right (((norm_le_pi_norm q.1 k).trans
      (norm_prod_le_iff.1 (norm_monomials_le q.1)).1).trans ?_) (hpos q.1 q.2)).trans
        (hq2.2.2 q.1 hq1)
    nlinarith [hsq q.1]
  have hpost : ∀ k, (fun p : Omega α × I ↦ ∫ g, g k * invariantLikelihood g p.2 p.1
      ∂scaledPrior t ρ) =ᵐ[ν k] fun p ↦ postMean ρ t (pathState p.2 p.1) k := fun k ↦
    (hν k).mono fun p hp ↦ by simp only [postMean, stateLikelihood_pathState hp.2.1 hp.1]
  have h2 := fun k ↦ (hq k).integral_prod_left
  simp only [integral_const_mul] at h2
  refine ⟨continuous_finsetSum _ fun k _ ↦ (continuous_apply k).mul (continuous_of_dominated
    (bound := fun _ ↦ C) (fun g ↦ (measurable_invariantLikelihood_joint.comp
      measurable_prodMk_left).aestronglyMeasurable) (hall k) (integrable_const C) (ae_of_all _
        fun p ↦ by unfold invariantLikelihood; fun_prop)), ⟨∑ k, C * (ν k).real Set.univ,
    fun g hg ↦ ?_⟩, fun k ↦ (hq k).integral_prod_right.congr (hpost k),
    integrable_finsetSum _ fun k _ ↦ h2 k, ?_⟩
  · have hr : 0 < 1 + ∑ k, g k ^ 2 := by linarith [hsq g]
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have h := norm_integral_le_of_norm_le_const (μ := ν k)
      (f := fun p ↦ invariantLikelihood g p.2 p.1) (C := C / (1 + ∑ k, g k ^ 2) ^ 2)
      ((hν k).mono fun p hp ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hpos g p), le_div_iff₀' (by positivity)]
        exact hp.2.2 g hg)
    rw [abs_mul]
    refine (mul_le_mul ((norm_le_pi_norm g k).trans (norm_prod_le_iff.1 (norm_monomials_le g)).1)
      h (norm_nonneg _) hr.le).trans_eq ?_
    field_simp
  · rw [integral_finsetSum _ fun k _ ↦ h2 k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [← integral_const_mul]
    rw [integral_integral_swap (hq k)]
    exact integral_congr_ae (hpost k)

/-- **From the priors `ρ^n` to their limit** (Steps 2 and 4 of the proof of [INC-P017, Lemma
`lem:window`]): `Q` has the risk `V_K √t` at most, the priors `ρ^n` have a Bayes value of almost
`V_K`, and the test functions of `ρ^n → ρ` are cut at `± B / (1 + |g|²)` outside `S`. -/
lemma integral_scaledPrior_le (hQ : IsGoodPolicy α Q) {ρ : Measure (α → ℝ)}
    (hρ : IsLeastFavourableLimit α ρ) (hQ' : IsInvariantPolicy α Q') (ht : 0 < t)
    {D : (α → ℝ) → ℝ} (hDc : Continuous D) {B E : ℝ}
    (hDb : ∀ g : α → ℝ, ∑ k, g k = 0 → |D g| ≤ B / (1 + ∑ k, g k ^ 2))
    (hrisk : ∀ g : α → ℝ, ∑ k, g k = 0 → riskAt Q' g t ≠ ⊤ ∧
      D g ≤ (riskAt Q g t).toReal - (riskAt Q' g t).toReal + E) :
    ∫ g, D g ∂scaledPrior t ρ ≤ E := by
  have ht0 : (0 : ℝ) < t := unitInterval.coe_pos.2 ht
  have ht1 : (t : ℝ) ≤ 1 := t.property.2
  have hB : 0 ≤ B := by simpa using (abs_nonneg _).trans (hDb 0 (by simp))
  -- the test function
  let b : (α → ℝ) → ℝ := fun g ↦ B * (1 + ∑ k, g k ^ 2)⁻¹
  have hb0 : ∀ g, 0 ≤ b g := fun g ↦ by positivity
  have hbc : Continuous b := continuous_const.mul
    (Continuous.inv₀ (by fun_prop) fun g ↦ by positivity)
  let f : (α → ℝ) → ℝ := fun g ↦ max (-b g) (min (b g) (D ((√(t : ℝ))⁻¹ • g)))
  have hfc : Continuous f := hbc.neg.max (hbc.min (hDc.comp (by fun_prop)))
  have hf0 : Tendsto f (cocompact (α → ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm (a := b) (fun g ↦ abs_le.2 ⟨le_max_left _ _,
      max_le (by linarith [hb0 g]) (min_le_left _ _)⟩) ?_
    rw [← mul_zero B]
    refine (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun g ↦ ?_)
      (tendsto_norm_cocompact_atTop (E := α → ℝ)))).const_mul B
    exact (norm_prod_le_iff.1 (norm_monomials_le g)).1
  have hint : ∀ π : Measure (α → ℝ), IsExchangeablePrior π →
      ∫ g, D g ∂scaledPrior t π = ∫ g, f g ∂π := fun π hπ ↦ by
    rw [scaledPrior, integral_map (by fun_prop) hDc.aestronglyMeasurable]
    refine integral_congr_ae (hπ.ae_sum_eq_zero.mono fun g hg ↦ ?_)
    have h1 := hDb ((√(t : ℝ))⁻¹ • g) (by simp [← Finset.mul_sum, hg])
    have h2 : B / (1 + ∑ k, ((√(t : ℝ))⁻¹ • g) k ^ 2) ≤ b g := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) _)) hB
      rw [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt ht0.le]
      exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_inv₀ ht0).2 ht1)
    have h3 := abs_le.1 (h1.trans h2)
    simp only [f, min_eq_right h3.2, max_eq_right h3.1]
  obtain ⟨ρs, hρs, hlim⟩ := hρ.exists_seq
  rw [hint ρ hρ.isExchangeablePrior]
  have hE := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add_const E
  rw [zero_add] at hE
  refine le_of_tendsto_of_tendsto' (hlim f hfc hf0) hE fun n ↦ ?_
  -- the inequality for the prior `ρ^n`
  obtain ⟨hπ, hfin, hπe, hπV⟩ := hρs n
  rw [← hint _ hπe]
  set π := ρs n
  have : IsProbabilityMeasure (scaledPrior (t : ℝ) π) := by unfold scaledPrior; infer_instance
  have hVf : value α ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Incognita.P001.bounds (α := α)).2
  set V : ℝ := (value α).toReal
  have hS := (hπe.scaledPrior (t : ℝ)).ae_sum_eq_zero
  have hDi : Integrable D (scaledPrior t π) := .of_bound hDc.aestronglyMeasurable B
    (hS.mono fun g hg ↦ (hDb g hg).trans (div_le_self hB (le_add_of_nonneg_right (by positivity))))
  have h1 : ∀ᵐ g ∂scaledPrior t π, 0 ≤ √(t : ℝ) * V + E - D g ∧
      riskAt Q' g t ≤ ENNReal.ofReal (√(t : ℝ) * V + E - D g) := hS.mono fun g hg ↦ by
    have h2 := ENNReal.toReal_mono (by finiteness) (hQ.riskAt_le t ht g)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), mul_comm] at h2
    have h3 : (riskAt Q' g t).toReal ≤ √(t : ℝ) * V + E - D g := by linarith [(hrisk g hg).2]
    exact ⟨ENNReal.toReal_nonneg.trans h3, (ENNReal.le_ofReal_iff_toReal_le (hrisk g hg).1
      (ENNReal.toReal_nonneg.trans h3)).2 h3⟩
  have hX := integral_nonneg_of_ae (h1.mono fun g h ↦ h.1)
  have h2 := (invariant_scaled ht hfin hπe hQ').trans (lintegral_mono_ae (h1.mono fun g h ↦ h.2))
  have hXi : Integrable (fun g ↦ √(t : ℝ) * V + E - D g) (scaledPrior t π) :=
    (integrable_const _).sub hDi
  rw [← ofReal_integral_eq_lintegral_ofReal hXi (h1.mono fun g h ↦ h.1)] at h2
  have h3 : ENNReal.ofReal (√(t : ℝ) * V) ≤
      ENNReal.ofReal (∫ g, (√(t : ℝ) * V + E - D g) ∂scaledPrior t π + 1 / ((n : ℝ) + 1)) := by
    rw [ENNReal.ofReal_add hX (by positivity), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ENNReal.ofReal_toReal hVf]
    refine (mul_le_mul_right hπV _).trans ?_
    rw [mul_add]
    refine add_le_add h2 ((mul_le_of_le_one_left'
      (ENNReal.ofReal_le_one.2 (Real.sqrt_le_one.2 ht1))).trans_eq ?_)
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity)
      zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  rw [integral_sub (integrable_const _) hDi, integral_const, probReal_univ, one_smul] at h4
  linarith

end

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
  have hm3 : ∀ s ∈ 𝒦, ∀ k, 3 * η + η ≤ s.2 k := fun s hs k ↦ by linarith [hη' s hs k]
  have hG := isClosed_closeStates hcomp hη.le (by positivity) hm3
  obtain ⟨C₁, hC₁, hb⟩ := exists_forall_mul_stateLikelihood_le hcomp (by positivity) hm3
  obtain ⟨C₀, hC₀, hstep⟩ := exists_exit_and_move hη hm3 hG
  set M : ℝ := sSup {x | ∃ k, ∃ r ∈ Set.Ioc (0 : ℝ) 1, ∃ s' ∈ 𝒦, x = |postMean ρ r s' k|}
  refine ⟨2 * (C₁ + |M|) * C₀ + C₀, fun u t hu hut F hF hFK Q' hQ' htrim hcompl κ hκd ↦ ?_⟩
  have hinv : ∀ R, R = Q ∨ R = Q' → IsInvariantPolicy α R := by
    rintro _ (rfl | rfl)
    exacts [hQ.isInvariantPolicy, hQ']
  have hRF : ∀ R, R = Q ∨ R = Q' → R.real F = Q.real F := by
    rintro _ (rfl | rfl)
    · rfl
    · rw [measureReal_def, ← trim_measurableSet_eq ((filtration α).le u) hF.1, htrim,
        trim_measurableSet_eq ((filtration α).le u) hF.1, measureReal_def]
  have hs := fun R hR ↦ hRF R hR ▸ hstep u t hu hut F hF hFK R (hinv R hR)
  simp only [← hκd] at hs
  have hζ : (0 : ℝ) < (t : ℝ) - u := sub_pos.2 hut
  have hCle : C₀ ≤ 2 * (C₁ + |M|) * C₀ + C₀ := le_add_of_nonneg_left (by positivity)
  refine ⟨fun c hc hcM ↦ ?_, fun R hR ↦
    ⟨(hs R hR).1.trans (by gcongr), (hs R hR).2.trans (by gcongr)⟩⟩
  -- `(eq:window)`
  have hκ : ∀ ω, κ ω ∈ Set.Icc u t := hκd ▸ hittingBtwn_mem_Icc hut.le
  have hκm : ∀ v ≤ t, MeasurableSet[invariantFiltration α v] {ω | κ ω < v} := fun v hv ↦
    hκd ▸ measurableSet_hittingBtwn_lt hG hu hv
  have hgood : ∀ ω ∈ F, ω.2 ∈ allocations α → ∀ v ∈ Set.Icc u (κ ω), ω.2 ∈ allocations α ∧ 0 < v ∧
      ∀ g : α → ℝ, ∑ k, g k = 0 → (1 + ∑ k, g k ^ 2) ^ 2 * invariantLikelihood g v ω ≤ C₁ :=
    fun ω hωF hω v hv ↦ by
      refine ⟨hω, hu.trans_le hv.1, fun g hg ↦ ?_⟩
      rw [← stateLikelihood_pathState (hu.trans_le hv.1) hω]
      refine hb _ ?_ g hg
      rcases hv.1.eq_or_lt with rfl | h
      · exact subset_closeStates h𝒦 hη.le (hFK ω hωF)
      · exact pathState_mem_of_le_hittingBtwn hG ⟨h, hκd ▸ hv.2⟩
  choose ν hνf hνa hν hνi using fun R hR k ↦ exists_window_measure (hinv R hR) hF hκ hκm k
  have hg := fun R hR k ↦ (hνa R hR k).mono fun p hp ↦
    hgood _ hp.1 hp.2.1 _ ⟨hp.2.2.1.le, hp.2.2.2⟩
  set e : ℝ := C₀ * ((t : ℝ) - u) ^ 2 * Q.real F
  have : IsFiniteMeasure ρ := ⟨hρ.mass_le_one.trans_lt ENNReal.one_lt_top⟩
  have hD := fun R hR ↦ integral_sum_mul_integral_invariantLikelihood (hνf R hR)
    hρ.isExchangeablePrior (t : ℝ) (hg R hR)
  obtain ⟨hDc, ⟨B, hB⟩, -, hDi, hDρ⟩ := hD Q (.inl rfl)
  obtain ⟨hDc', ⟨B', hB'⟩, -, hDi', hDρ'⟩ := hD Q' (.inr rfl)
  have hmain := integral_scaledPrior_le hQ hρ hQ' (hu.trans hut) (hDc'.sub hDc) (B := B' + B)
    (E := 2 * (C₁ * ((t : ℝ) - u) * e)) (fun g hgS ↦ by
      rw [add_div]; exact (abs_sub _ _).trans (add_le_add (hB' g hgS) (hB g hgS))) fun g hgS ↦ by
      obtain ⟨P, hP⟩ := exists_abs_riskAt_toReal_sub_le hinv hu hF htrim hcompl hκ hκm hC₁
        (fun R hR ↦ (hinv R hR).isLimitPolicy.ae_mem.mono fun ω hω hωF _ ↦
          (hgood ω hωF hω.2 _ ⟨(hκ ω).1, le_rfl⟩).2.2 g hgS) fun R hR ↦ (hs R hR).1
      have h1 := hP Q (.inl rfl) _ fun k ↦ hν Q (.inl rfl) k g
      have h2 := hP Q' (.inr rfl) _ fun k ↦ hν Q' (.inr rfl) k g
      exact ⟨h2.1, by
        rw [Pi.sub_apply]; linarith [(abs_le.1 h1.2).1, (abs_le.1 h2.2).2]⟩
  rw [integral_sub' hDi' hDi, hDρ, hDρ'] at hmain
  have hst := hc.comp (measurable_pathState_invariantFiltration (α := α) u)
  have hp := fun R hR ↦ abs_payoff_sub_le (hinv R hR).isLimitPolicy
    ((invariantFiltration α).le u _ hF) hκ (hs R hR).1 (hνf R hR) (hνi R hR) (hD R hR).2.2.1
      (hst.mono ((invariantFiltration α).le u) le_rfl) fun ω ↦ hcM _
  have h1 := hp Q (.inl rfl)
  have h2 := hp Q' (.inr rfl)
  have h := (hst.mono (fun _ h ↦ h.1) le_rfl : Measurable[filtration α u] _).stronglyMeasurable
  rw [setIntegral_trim ((filtration α).le u) h hF.1, htrim,
    ← setIntegral_trim ((filtration α).le u) h hF.1] at h2
  have h4 : M * ((t : ℝ) - u) * e ≤ |M| * ((t : ℝ) - u) * e := by gcongr; exact le_abs_self M
  have h5 : (2 * (C₁ + |M|) * C₀ + C₀) * ((t : ℝ) - u) ^ 3 * Q.real F =
      2 * (C₁ * ((t : ℝ) - u) * e) + 2 * (|M| * ((t : ℝ) - u) * e) +
        C₀ * ((t : ℝ) - u) ^ 3 * Q.real F := by simp only [e]; ring
  have h6 : 0 ≤ C₀ * ((t : ℝ) - u) ^ 3 * Q.real F := by positivity
  simp only [Function.comp_apply] at h1 h2
  linarith [(abs_le.1 h1).1, (abs_le.1 h2).2]

end Incognita.P017
