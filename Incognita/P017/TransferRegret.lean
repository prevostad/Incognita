/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.TransferCoupling
public import Incognita.StochasticBandits.LocalFamily
public import Incognita.StochasticBandits.WorstCaseRegret
public import Mathlib.Algebra.Order.Group.CompleteLattice

/-!
# P017, `lem:transfer`: the regrets at all times converge to the risks of one limit policy

Proof of [INC-P017, Lemma `lem:transfer`], from the simulated policies of
`Incognita/P017/TransferCoupling.lean`.

* `tendsto_integral_mul_sub`: Scheffé's argument. `L_j` and `M_h` have mean `1` and `L_j` is close
  to `M_h` in probability, so `E[L_j φ_j] - E[M_h ψ_j] → 0` for bounded `φ_j`, `ψ_j` that are close
  in probability.
* `exists_tendsto_regret_sub`: the regrets and the risks of the simulated policies have the same
  limits, at one time and for one instance.
* `transfer_regret`: the frozen statement. The subsequence comes from the compactness of `𝒲` and
  the continuity of the risks (`exists_tendsto_riskAt_unit`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P017

open Incognita.StochasticBandits Incognita.StochasticBandits.LimitGame

section Limits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Chebyshev's inequality along a sequence: if `E[X_j²] ≤ e_j → 0`, then `X_j → 0` in
probability. -/
lemma tendsto_measure_le_abs_of_lintegral_sq_le {X : ℕ → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hXe : ∀ j, ∫⁻ ω, ENNReal.ofReal (X j ω ^ 2) ∂P ≤ ENNReal.ofReal (e j)) {δ : ℝ}
    (hδ : 0 < δ) : Tendsto (fun j ↦ P {ω | δ ≤ |X j ω|}) atTop (𝓝 0) := by
  have hlim : Tendsto (fun j ↦ ENNReal.ofReal (e j) / ENNReal.ofReal (δ ^ 2)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal he)
      (Or.inr (ENNReal.ofReal_pos.2 (show 0 < δ ^ 2 by positivity)).ne')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun j ↦ ?_
  have hmk := meas_ge_le_lintegral_div (μ := P)
    (ENNReal.measurable_ofReal.comp ((hX j).pow_const 2)).aemeasurable
    (ENNReal.ofReal_pos.2 (show 0 < δ ^ 2 by positivity)).ne' ENNReal.ofReal_ne_top
  refine (measure_mono fun ω hω ↦ ?_).trans (hmk.trans (by gcongr; exact hXe j))
  refine ENNReal.ofReal_le_ofReal ?_
  change δ ^ 2 ≤ X j ω ^ 2
  rw [← sq_abs (X j ω)]
  exact pow_le_pow_left₀ hδ.le hω 2

/-- **Scheffé's argument**: let `M ≥ 0` and `L_j ≥ 0` have mean `1`, let `|φ_j|, |ψ_j| ≤ B`, and
suppose that, for every `η > 0`, `M - L_j ≤ η M` and `|φ_j - ψ_j| ≤ η` outside sets of probability
tending to `0`. Then `E[L_j φ_j] - E[M ψ_j] → 0`. -/
lemma tendsto_integral_mul_sub {M : Ω → ℝ} (hM : Integrable M P)
    (hM0 : ∀ ω, 0 ≤ M ω) (hM1 : ∫ ω, M ω ∂P = 1) {L φ ψ : ℕ → Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ j in atTop, Integrable (L j) P ∧ (∀ᵐ ω ∂P, 0 ≤ L j ω) ∧ ∫ ω, L j ω ∂P = 1 ∧
      AEStronglyMeasurable (φ j) P ∧ AEStronglyMeasurable (ψ j) P ∧
      ∀ᵐ ω ∂P, |φ j ω| ≤ B ∧ |ψ j ω| ≤ B)
    (hS : ∀ η > 0, ∃ S : ℕ → Set Ω, Tendsto (fun j ↦ P (S j)) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ω ∉ S j → M ω - L j ω ≤ η * M ω ∧ |φ j ω - ψ j ω| ≤ η) :
    Tendsto (fun j ↦ ∫ ω, L j ω * φ j ω ∂P - ∫ ω, M ω * ψ j ω ∂P) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε / (2 * (2 * B + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨S, hS0, hSj⟩ := hS η hη0
  have hSM : Tendsto (fun j ↦ 3 * B * ∫ ω in toMeasurable P (S j), M ω ∂P) atTop (𝓝 0) := by
    have := (hM.tendsto_setIntegral_nhds_zero (s := fun j ↦ toMeasurable P (S j))
      (by simpa only [Function.comp_def, measure_toMeasurable] using hS0)).const_mul (3 * B)
    simpa using this
  filter_upwards [h, hSj, (tendsto_order.1 hSM).2 (ε / 2) (by positivity)] with j
    ⟨hL, hL0, hL1, hφ, hψ, hb⟩ hj hsmall
  have hLφ : Integrable (fun ω ↦ L j ω * φ j ω) P :=
    hL.mul_bdd (c := B) hφ (hb.mono fun ω hω ↦ hω.1)
  have hMψ : Integrable (fun ω ↦ M ω * ψ j ω) P :=
    hM.mul_bdd (c := B) hψ (hb.mono fun ω hω ↦ hω.2)
  have hSm : MeasurableSet (toMeasurable P (S j)) := measurableSet_toMeasurable _ _
  have hbound : ∀ᵐ ω ∂P, |L j ω * φ j ω - M ω * ψ j ω| ≤
      B * (L j ω - M ω) + (2 * B + 1) * η * M ω +
        3 * B * (toMeasurable P (S j)).indicator M ω := by
    filter_upwards [hL0, hb, hj] with ω h0 ⟨hb1, hb2⟩ hgood
    have hm := hM0 ω
    by_cases hω : ω ∈ toMeasurable P (S j)
    · rw [Set.indicator_of_mem hω]
      have h1 : |L j ω * φ j ω| ≤ L j ω * B := by
        rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hb1 h0
      have h2 : |M ω * ψ j ω| ≤ M ω * B := by
        rw [abs_mul, abs_of_nonneg hm]; exact mul_le_mul_of_nonneg_left hb2 hm
      have h3 : 0 ≤ (2 * B + 1) * η * M ω := by positivity
      have h4 : 0 ≤ B * M ω := by positivity
      linarith [abs_sub (L j ω * φ j ω) (M ω * ψ j ω)]
    · rw [Set.indicator_of_notMem hω]
      obtain ⟨g1, g2⟩ := hgood fun hmem ↦ hω (subset_toMeasurable _ _ hmem)
      have hηM : 0 ≤ η * M ω := by positivity
      have h1 : |L j ω - M ω| ≤ (L j ω - M ω) + 2 * (η * M ω) := by
        rw [abs_le]
        constructor <;> linarith
      have h2 : |(L j ω - M ω) * φ j ω| ≤ ((L j ω - M ω) + 2 * (η * M ω)) * B := by
        rw [abs_mul]
        exact mul_le_mul h1 hb1 (abs_nonneg _) ((abs_nonneg _).trans h1)
      have h3 : |M ω * (φ j ω - ψ j ω)| ≤ M ω * η := by
        rw [abs_mul, abs_of_nonneg hm]
        exact mul_le_mul_of_nonneg_left g2 hm
      have h4 : L j ω * φ j ω - M ω * ψ j ω =
          (L j ω - M ω) * φ j ω + M ω * (φ j ω - ψ j ω) := by ring
      rw [h4]
      refine (abs_add_le _ _).trans ((add_le_add h2 h3).trans_eq ?_)
      ring
  have hi1 : Integrable (fun ω ↦ B * (L j ω - M ω)) P := (hL.sub hM).const_mul B
  have hi2 : Integrable (fun ω ↦ (2 * B + 1) * η * M ω) P := hM.const_mul _
  have hi12 : Integrable (fun ω ↦ B * (L j ω - M ω) + (2 * B + 1) * η * M ω) P := hi1.add hi2
  have hi3 : Integrable (fun ω ↦ 3 * B * (toMeasurable P (S j)).indicator M ω) P :=
    (hM.indicator hSm).const_mul _
  rw [Real.dist_eq, sub_zero, ← integral_sub hLφ hMψ]
  calc |∫ ω, (L j ω * φ j ω - M ω * ψ j ω) ∂P|
      ≤ ∫ ω, |L j ω * φ j ω - M ω * ψ j ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (B * (L j ω - M ω) + (2 * B + 1) * η * M ω +
          3 * B * (toMeasurable P (S j)).indicator M ω) ∂P :=
        integral_mono_ae (hLφ.sub hMψ).abs (hi12.add hi3) hbound
    _ = (2 * B + 1) * η + 3 * B * ∫ ω in toMeasurable P (S j), M ω ∂P := by
        rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
          integral_const_mul, integral_const_mul, integral_sub hL hM, hL1, hM1,
          integral_indicator hSm]
        ring
    _ < ε := by
        have : (2 * B + 1) * η = ε / 2 := by rw [hη]; field_simp
        linarith

/-- If `r_j - R_j → 0` and `ofReal r_j → ℓ` in `[0, ∞]`, then `ofReal R_j → ℓ`. -/
lemma tendsto_ofReal_of_sub {r R : ℕ → ℝ} (h : Tendsto (fun j ↦ R j - r j) atTop (𝓝 0))
    {ℓ : ℝ≥0∞} (hr : Tendsto (fun j ↦ ENNReal.ofReal (r j)) atTop (𝓝 ℓ)) :
    Tendsto (fun j ↦ ENNReal.ofReal (R j)) atTop (𝓝 ℓ) := by
  have h0 : Tendsto (fun j ↦ ENNReal.ofReal |R j - r j|) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h.abs
  have hlow := ENNReal.Tendsto.sub hr h0 (Or.inr ENNReal.zero_ne_top)
  have hup := hr.add h0
  rw [tsub_zero] at hlow
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun j ↦ ?_) fun j ↦ ?_
  · refine tsub_le_iff_right.2 (le_trans ?_ ENNReal.ofReal_add_le)
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (R j - r j)])
  · refine le_trans ?_ ENNReal.ofReal_add_le
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (R j - r j)])

end Limits

section Main

variable {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {C : Set (Measure ℝ)} {ν₀ : Measure ℝ} {D : Set ℝ} {s : ℝ → ℝ}
  {c : ℝ} {p : ℕ → ℝ → ℝ → ℝ}

omit [Fintype α] [DecidableEq α] in
/-- The gaps of the local instance `h` are `c (max h - h_k)/√T + o(1/√T)`. -/
lemma tendsto_sqrt_mul_gap [Finite α] (hloc : IsLocalFamily C ν₀ D s c p) {h : α → ℝ}
    (hh : ∀ k, h k ∈ D) (k : α) :
    Tendsto (fun T : ℕ ↦ √T * Bandits.gap (localInstance ν₀ p T h) k) atTop
      (𝓝 (c * ((⨆ i, h i) - h k))) := by
  have := Fintype.ofFinite α
  have hm := fun i ↦ hloc.tendsto_mean (h i) (hh i)
  have hsup : Continuous fun x : α → ℝ ↦ ⨆ i, x i := by
    simp_rw [← Finset.sup'_univ_eq_ciSup]
    exact Continuous.finset_sup'_apply _ fun i _ ↦ continuous_apply i
  have h1 := ((hsup.tendsto _).comp (tendsto_pi_nhds.2 hm)).sub (hm k)
  have e : c * ((⨆ i, h i) - h k) = (⨆ i, c * h i) - c * h k := by
    rw [mul_sub, Real.mul_iSup_of_nonneg hloc.pos.le]
  rw [e]
  refine h1.congr fun T ↦ ?_
  change (⨆ i, √T * (∫ z, z ∂localLaw ν₀ p T (h i) - ∫ z, z ∂ν₀)) -
      √T * (∫ z, z ∂localLaw ν₀ p T (h k) - ∫ z, z ∂ν₀) =
    √T * ((⨆ i, ∫ z, z ∂localLaw ν₀ p T (h i)) - ∫ z, z ∂localLaw ν₀ p T (h k))
  rw [← Real.mul_iSup_of_nonneg (Real.sqrt_nonneg _), ← ciSup_sub (Finite.bddAbove_range _)]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ} {Y : Ω → α → C(ℝ≥0, ℝ)}

/-- **The coupling estimate of [INC-P017, Lemma `lem:transfer`] at one time**: along simulated
policies as in `exists_simulated_coupling`, the regrets `R_j` over `n_j ≤ T_j` rounds in the local
instance `h`, divided by `√T_j`, and `c` times the risks `r_j` have the same limits. -/
lemma exists_tendsto_regret_sub (hM : IsStrongModel α P U Y) (hloc : IsLocalFamily C ν₀ D s c p)
    {h : α → ℝ} (hh : ∀ k, h k ∈ D) {T : ℕ → ℕ} (hT1 : ∀ j, 1 ≤ T j)
    (hT : Tendsto T atTop atTop) (alg : ℕ → Learning.Algorithm Unit α ℝ) {n : ℕ → ℕ}
    (hn : ∀ j, n j ≤ T j) {V : ℝ} {u₀ : ℕ → ℝ → ℕ → I} {Z : ℕ → Ω → ℕ → α → ℝ}
    {τ E W : ℕ → α → Ω → ℝ} (hm : ∀ j, Measurable fun ω ↦ (u₀ j (U ω), Z j ω))
    (hlaw : ∀ j, P.map (fun ω ↦ (u₀ j (U ω), fun a (i : Fin (T j)) ↦ Z j ω i a)) =
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)).prod
        (Measure.pi fun _ : α ↦ Measure.pi fun _ : Fin (T j) ↦ ν₀))
    (hEm : ∀ j k, Measurable (E j k)) (hWm : ∀ j k, Measurable (W j k))
    (hτm : ∀ j k, AEMeasurable (τ j k) P)
    (hE : ∀ j k, ∫⁻ ω, ENNReal.ofReal (E j k ω ^ 2) ∂P ≤ ENNReal.ofReal (V / T j))
    (hW : ∀ j k, ∫⁻ ω, ENNReal.ofReal ((W j k ω - Y ω k 1) ^ 2) ∂P ≤
      ENNReal.ofReal √(V / T j))
    (hsc : ∀ j, ∀ᵐ ω ∂P, ∀ k, ∑ i : Fin (T j), s (Z j ω i k) = √(T j) * W j k ω)
    (hτ : ∀ j, ∀ᵐ ω ∂P, ∀ k, 0 ≤ τ j k ω ∧ τ j k ω ≤ 1 ∧
      |(Learning.pullCount (Bandits.ArrayModel.action (alg j)) k (n j)
        (u₀ j (U ω), Z j ω) : ℝ) / T j - τ j k ω| ≤ 2 * ∑ i, E j i ω + 1 / T j) :
    ∃ R r : ℕ → ℝ, (∀ᶠ j in atTop, worstCaseRegret (alg j) {localInstance ν₀ p (T j) h} (n j) /
        ENNReal.ofReal √(T j) = ENNReal.ofReal (R j)) ∧
      (∀ j, ENNReal.ofReal (r j) = ENNReal.ofReal c * ∫⁻ ω, ENNReal.ofReal
        (Real.exp (∑ k, h k * Y ω k 1 - (∑ k, h k ^ 2) / 2) *
          ∑ k, ((⨆ i, h i) - h k) * τ j k ω) ∂P) ∧
      Tendsto (fun j ↦ R j - r j) atTop (𝓝 0) := by
  have hPr := hM.isProbabilityMeasure
  have hν₀ := hloc.isProbabilityMeasure
  have hc := hloc.pos
  have hTr : ∀ j, (0 : ℝ) < T j := fun j ↦ by exact_mod_cast hT1 j
  set M : Ω → ℝ := fun ω ↦ Real.exp (∑ k, h k * Y ω k 1 - (∑ k, h k ^ 2) / 2) with hMdef
  have hYm : ∀ k, Measurable fun ω ↦ Y ω k 1 := fun k ↦
    (continuous_eval_const 1).measurable.comp ((measurable_pi_apply k).comp hM.measurable_Y)
  have hMm : Measurable M := by fun_prop
  have hM0 : ∀ ω, 0 ≤ M ω := fun ω ↦ (Real.exp_pos _).le
  have hMl : ∫⁻ ω, ENNReal.ofReal (M ω) ∂P = 1 := by
    simpa using Incognita.P001.lintegral_exp_cell_eq_one hM h fun _ ↦ 1
  have hint : ∀ {F : Ω → ℝ}, Measurable F → (∀ ω, 0 ≤ F ω) →
      ∫⁻ ω, ENNReal.ofReal (F ω) ∂P = 1 → Integrable F P ∧ ∫ ω, F ω ∂P = 1 :=
    fun hFm hF0 hF ↦ ⟨(lintegral_ofReal_ne_top_iff_integrable hFm.aestronglyMeasurable
      (ae_of_all _ hF0)).1 (by simp [hF]), by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF0) hFm.aestronglyMeasurable, hF]
      simp⟩
  obtain ⟨hMi, hM1⟩ := hint hMm hM0 hMl
  set Δ : α → ℝ := fun k ↦ (⨆ i, h i) - h k with hΔ
  have hΔ0 : ∀ k, 0 ≤ Δ k := Incognita.P001.sub_iSup_nonneg h
  set L : ℕ → Ω → ℝ := fun j ω ↦ ∏ a, ∏ i : Fin (T j), p (T j) (h a) (Z j ω i a) with hL
  set N : ℕ → α → Ω → ℝ := fun j k ω ↦ (Learning.pullCount
    (Bandits.ArrayModel.action (alg j)) k (n j) (u₀ j (U ω), Z j ω) : ℝ) with hN
  have hNm : ∀ j k, Measurable (N j k) := fun j k ↦ measurable_from_top.comp
    ((Learning.measurable_pullCount (Bandits.ArrayModel.measurable_action (alg j)) k (n j)).comp
      (hm j))
  have hN0 : ∀ j k ω, 0 ≤ N j k ω := fun j k ω ↦ Nat.cast_nonneg _
  have hNT : ∀ j k ω, N j k ω ≤ T j := fun j k ω ↦ by
    exact Nat.cast_le.2 ((Learning.pullCount_le _ _ _).trans (hn j))
  have hNT1 : ∀ j k ω, N j k ω / T j ≤ 1 := fun j k ω ↦ (div_le_one (hTr j)).2 (hNT j k ω)
  set g : ℕ → α → ℝ := fun j k ↦ √(T j) * Bandits.gap (localInstance ν₀ p (T j) h) k with hg
  have hglim : ∀ k, Tendsto (fun j ↦ g j k) atTop (𝓝 (c * Δ k)) := fun k ↦
    (tendsto_sqrt_mul_gap hloc hh k).comp hT
  set φ : ℕ → Ω → ℝ := fun j ω ↦ ∑ k, g j k * (N j k ω / T j) with hφ
  set ψ : ℕ → Ω → ℝ := fun j ω ↦ c * ∑ k, Δ k * τ j k ω with hψ
  have hφm : ∀ j, Measurable (φ j) := by fun_prop
  have hψm : ∀ j, AEMeasurable (ψ j) P := fun j ↦
    (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hτm j k).const_mul _).const_mul _
  set S : ℝ := ∑ k, Δ k with hS
  have hψb : ∀ j, ∀ᵐ ω ∂P, 0 ≤ ψ j ω ∧ ψ j ω ≤ c * S := fun j ↦ (hτ j).mono fun ω hω ↦
    ⟨mul_nonneg hc.le (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hΔ0 k) (hω k).1),
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
        mul_le_of_le_one_right (hΔ0 k) (hω k).2.1) hc.le⟩
  -- the laws of the instance, for `j` large
  have hev : ∀ᶠ j in atTop, ∀ a, Measurable (p (T j) (h a)) ∧ (∀ z, 0 ≤ p (T j) (h a) z) ∧
      IsProbabilityMeasure (localLaw ν₀ p (T j) (h a)) := eventually_all.2 fun a ↦
    (hT.eventually (hloc.eventually_law (h a) (hh a))).mono fun j hj ↦ ⟨hj.1, hj.2.1, hj.2.2.1⟩
  have hrow : ∀ j, Measurable fun ω ↦ (u₀ j (U ω), fun a (i : Fin (T j)) ↦ Z j ω i a) :=
    fun j ↦ (show Measurable fun x : (ℕ → I) × (ℕ → α → ℝ) ↦
      (x.1, fun a (i : Fin (T j)) ↦ x.2 i a) by fun_prop).comp (hm j)
  have hZm : ∀ j (i : ℕ) a, Measurable fun ω ↦ Z j ω i a := fun j i a ↦
    (measurable_pi_apply a).comp ((measurable_pi_apply i).comp (measurable_snd.comp (hm j)))
  have hLprop : ∀ᶠ j in atTop, Integrable (L j) P ∧ (∀ ω, 0 ≤ L j ω) ∧ ∫ ω, L j ω ∂P = 1 ∧
      worstCaseRegret (alg j) {localInstance ν₀ p (T j) h} (n j) / ENNReal.ofReal √(T j) =
        ENNReal.ofReal (∫ ω, L j ω * φ j ω ∂P) := by
    filter_upwards [hev] with j hj
    have hL0 : ∀ ω, 0 ≤ L j ω := fun ω ↦
      Finset.prod_nonneg fun a _ ↦ Finset.prod_nonneg fun i _ ↦ (hj a).2.1 _
    have hLm : Measurable (L j) := Finset.measurable_prod _ fun a _ ↦
      Finset.measurable_prod _ fun i _ ↦ (hj a).1.comp (hZm j i a)
    have hLo : ∀ ω, ∏ a, ∏ i : Fin (T j), ENNReal.ofReal (p (T j) (h a) (Z j ω i a)) =
        ENNReal.ofReal (L j ω) := fun ω ↦ by
      rw [hL, ENNReal.ofReal_prod_of_nonneg fun a _ ↦ Finset.prod_nonneg fun i _ ↦ (hj a).2.1 _]
      exact Finset.prod_congr rfl fun a _ ↦
        (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hj a).2.1 _).symm
    have hMk : IsMarkovKernel (localInstance ν₀ p (T j) h) := ⟨fun a ↦ (hj a).2.2⟩
    have hfm : ∀ a, Measurable fun z ↦ ENNReal.ofReal (p (T j) (h a) z) := fun a ↦
      ENNReal.measurable_ofReal.comp (hj a).1
    have hone := lintegral_prod_density_mul_eq (localInstance ν₀ p (T j) h) hfm (fun a ↦ rfl)
      (hrow j) (hlaw j) (G := fun _ ↦ 1) measurable_const
    simp only [mul_one, hLo, lintegral_const, measure_univ] at hone
    obtain ⟨hLi, hL1⟩ := hint hLm hL0 hone
    refine ⟨hLi, hL0, hL1, ?_⟩
    have hreg := integral_regret_eq_sum_gap_mul_lintegral_density (alg j)
      (localInstance ν₀ p (T j) h) hfm (fun a ↦ rfl) (hrow j) (hlaw j) (hn j)
    have hX : ∀ k, (∫⁻ ω, (∏ a, ∏ i : Fin (T j), ENNReal.ofReal (p (T j) (h a) (Z j ω i a))) *
        (Learning.pullCount (Bandits.ArrayModel.action (alg j)) k (n j)
          (u₀ j (U ω), Z j ω) : ℝ≥0∞) ∂P).toReal = ∫ ω, L j ω * N j k ω ∂P := fun k ↦ by
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun ω ↦ mul_nonneg (hL0 ω) (hN0 j k ω))
        (hLm.mul (hNm j k)).aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun ω ↦ ?_
      rw [hLo, ENNReal.ofReal_mul (hL0 ω), hN, ENNReal.ofReal_natCast]
    simp only [hX] at hreg
    have hw : worstCaseRegret (alg j) {localInstance ν₀ p (T j) h} (n j) =
        ENNReal.ofReal (∑ k, Bandits.gap (localInstance ν₀ p (T j) h) k *
          ∫ ω, L j ω * N j k ω ∂P) := by
      rw [worstCaseRegret, iSup_singleton, iSup_pos hMk, ← hreg]
    have hLN : ∀ k, Integrable (fun ω ↦ L j ω * N j k ω) P := fun k ↦
      hLi.mul_bdd (c := T j) (hNm j k).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hN0 j k ω)]
        exact hNT j k ω)
    have hR : ∫ ω, L j ω * φ j ω ∂P = ∑ k, g j k / T j * ∫ ω, L j ω * N j k ω ∂P := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun k _ ↦ (hLN k).const_mul _]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      simp only [hφ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hw, ← ENNReal.ofReal_div_of_pos (Real.sqrt_pos.2 (hTr j)), hR, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : √(T j : ℝ) / T j = 1 / √(T j : ℝ) := Real.sqrt_div_self'
    calc Bandits.gap (localInstance ν₀ p (T j) h) k * (∫ ω, L j ω * N j k ω ∂P) / √(T j : ℝ)
        = Bandits.gap (localInstance ν₀ p (T j) h) k * (1 / √(T j : ℝ)) *
          ∫ ω, L j ω * N j k ω ∂P := by ring
      _ = _ := by rw [← hsq, hg]; ring
  refine ⟨fun j ↦ ∫ ω, L j ω * φ j ω ∂P, fun j ↦ ∫ ω, M ω * ψ j ω ∂P,
    hLprop.mono fun j hj ↦ hj.2.2.2, fun j ↦ ?_, ?_⟩
  · -- the risk
    rw [ofReal_integral_eq_lintegral_ofReal (hMi.mul_bdd (hψm j).aestronglyMeasurable
        ((hψb j).mono fun ω hω ↦ (abs_of_nonneg hω.1).trans_le hω.2))
        ((hψb j).mono fun ω hω ↦ mul_nonneg (hM0 ω) hω.1),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω ↦ ?_
    rw [← ENNReal.ofReal_mul hc.le]
    congr 1
    simp only [hψ]
    ring
  -- the bounds of `φ` and `ψ`
  have hgB : ∀ᶠ j in atTop, ∀ k, |g j k| ≤ c * Δ k + 1 := eventually_all.2 fun k ↦ by
    have h1 := (hglim k).abs
    rw [abs_of_nonneg (mul_nonneg hc.le (hΔ0 k))] at h1
    exact (h1.eventually (gt_mem_nhds (lt_add_one _))).mono fun j hj ↦ le_of_lt hj
  refine tendsto_integral_mul_sub hMi hM0 hM1 (B := ∑ k, (c * Δ k + 1))
    (Finset.sum_nonneg fun k _ ↦ add_nonneg (mul_nonneg hc.le (hΔ0 k)) zero_le_one) ?_ ?_
  · filter_upwards [hLprop, hgB] with j hj hgj
    refine ⟨hj.1, ae_of_all _ hj.2.1, hj.2.2.1, (hφm j).aestronglyMeasurable,
      (hψm j).aestronglyMeasurable, (hψb j).mono fun ω hω ↦ ⟨?_, ?_⟩⟩
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (div_nonneg (hN0 j k ω) (hTr j).le)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hNT1 j k ω)).trans (hgj k)
    · rw [abs_of_nonneg hω.1]
      refine hω.2.trans ?_
      rw [hS, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ le_add_of_nonneg_right zero_le_one
  -- the exceptional events
  intro η hη
  set K : ℝ := (Fintype.card α : ℝ) with hK
  set H : ℝ := ∑ k, |h k| with hH
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hH0 : 0 ≤ H := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hΔ0 k
  set A : ℝ := K + H + 2 * c * S * K + 1 with hA
  have hcSK : 0 ≤ 2 * c * S * K := by positivity
  have hA0 : 0 < A := by positivity
  set δ : ℝ := η / (2 * A) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδA : δ * A = η / 2 := by rw [hδ]; field_simp
  let B₁ : ℕ → α → Set Ω := fun j k ↦ {ω | (fun i : Fin (T j) ↦ Z j ω i k) ∈
    {y : Fin (T j) → ℝ | (∃ i, p (T j) (h k) (y i) = 0) ∨ δ ≤ |∑ i, Real.log (p (T j) (h k) (y i)) -
      h k / √(T j) * ∑ i, s (y i) + h k ^ 2 / 2|}}
  let B₂ : ℕ → α → Set Ω := fun j k ↦ {ω | δ ≤ |W j k ω - Y ω k 1|}
  let B₃ : ℕ → α → Set Ω := fun j k ↦ {ω | δ ≤ |E j k ω|}
  have hVT : Tendsto (fun j ↦ V / T j) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hT).const_div_atTop V
  have hB₁ : ∀ k, Tendsto (fun j ↦ P (B₁ j k)) atTop (𝓝 0) := fun k ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hloc.tendsto_logLikelihood (h k) (hh k) δ hδ0).comp hT)
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hev] with j hj
    have hpm := (hj k).1
    have hsm := hloc.measurable_score
    have hAm : MeasurableSet {y : Fin (T j) → ℝ | (∃ i, p (T j) (h k) (y i) = 0) ∨
        δ ≤ |∑ i, Real.log (p (T j) (h k) (y i)) -
          h k / √(T j) * ∑ i, s (y i) + h k ^ 2 / 2|} := by
      have hf : Measurable fun y : Fin (T j) → ℝ ↦ |∑ i, Real.log (p (T j) (h k) (y i)) -
          h k / √(T j) * ∑ i, s (y i) + h k ^ 2 / 2| := by fun_prop
      rw [Set.ofPred_or, Set.ofPred_exists]
      refine MeasurableSet.union ?_ (measurableSet_le measurable_const hf)
      exact MeasurableSet.iUnion fun i ↦
        measurableSet_eq_fun (hpm.comp (measurable_pi_apply i)) measurable_const
    refine (measure_row_mem_eq (hrow j) (hlaw j) k hAm).trans_le (measure_mono fun ζ hζ ↦ ?_)
    refine ⟨T j, le_rfl, hζ.imp (fun ⟨i, hi⟩ ↦ ⟨i, i.isLt, hi⟩) fun h1 ↦ ?_⟩
    beta_reduce at h1
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ Real.log (p (T j) (h k) (ζ i))) (T j),
      Fin.sum_univ_eq_sum_range (fun i ↦ s (ζ i)) (T j)] at h1
    have hTj := (hTr j).ne'
    rwa [show h k ^ 2 * (T j : ℝ) / (2 * T j) = h k ^ 2 / 2 by field_simp]
  have hB₂ : ∀ k, Tendsto (fun j ↦ P (B₂ j k)) atTop (𝓝 0) := fun k ↦
    tendsto_measure_le_abs_of_lintegral_sq_le (fun j ↦ (hWm j k).sub (hYm k))
      (by simpa using hVT.sqrt) (fun j ↦ hW j k) hδ0
  have hB₃ : ∀ k, Tendsto (fun j ↦ P (B₃ j k)) atTop (𝓝 0) := fun k ↦
    tendsto_measure_le_abs_of_lintegral_sq_le (fun j ↦ hEm j k) hVT (fun j ↦ hE j k) hδ0
  refine ⟨fun j ↦ ⋃ k, (B₁ j k ∪ B₂ j k ∪ B₃ j k), ?_, ?_⟩
  · have hlim : Tendsto (fun j ↦ ∑ k, (P (B₁ j k) + P (B₂ j k) + P (B₃ j k))) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun k _ ↦ ((hB₁ k).add (hB₂ k)).add (hB₃ k)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun j ↦ (measure_iUnion_fintype_le _ _).trans ?_
    exact Finset.sum_le_sum fun k _ ↦ (measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl)
  have herr : Tendsto (fun j ↦ ∑ k, |g j k - c * Δ k| + c * S / T j) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun k _ ↦
      ((hglim k).sub (tendsto_const_nhds (x := c * Δ k))).abs).add
        ((tendsto_natCast_atTop_atTop.comp hT).const_div_atTop (c * S))
  filter_upwards [hev, (tendsto_order.1 herr).2 (η / 2) (by positivity)] with j hj hjerr
  filter_upwards [hsc j, hτ j] with ω hs hτω hω
  simp only [Set.mem_iUnion, Set.mem_union, not_exists, not_or] at hω
  constructor
  · -- the likelihood ratio
    have hpos : ∀ k (i : Fin (T j)), 0 < p (T j) (h k) (Z j ω i k) := fun k i ↦
      lt_of_le_of_ne ((hj k).2.1 _) fun h0 ↦ (hω k).1.1 (Or.inl ⟨i, h0.symm⟩)
    have hLexp : L j ω = Real.exp (∑ k, ∑ i : Fin (T j), Real.log (p (T j) (h k) (Z j ω i k))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ (Real.exp_log (hpos k i)).symm
    have hk : ∀ k, h k * Y ω k 1 - h k ^ 2 / 2 - δ * (1 + |h k|) ≤
        ∑ i : Fin (T j), Real.log (p (T j) (h k) (Z j ω i k)) := fun k ↦ by
      have h1 : |∑ i : Fin (T j), Real.log (p (T j) (h k) (Z j ω i k)) -
          h k / √(T j) * ∑ i : Fin (T j), s (Z j ω i k) + h k ^ 2 / 2| < δ :=
        not_le.1 fun hle ↦ (hω k).1.1 (Or.inr hle)
      have h2 : |W j k ω - Y ω k 1| < δ := not_le.1 (hω k).1.2
      have hsq : √(T j : ℝ) ≠ 0 := (Real.sqrt_pos.2 (hTr j)).ne'
      rw [hs k, ← mul_assoc, div_mul_cancel₀ _ hsq] at h1
      have h3 : |h k * (W j k ω - Y ω k 1)| ≤ |h k| * δ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2.le (abs_nonneg _)
      have h4 := (abs_lt.1 h1).1
      have h5 := (abs_le.1 h3).1
      linarith
    have hsum : ∑ k, h k * Y ω k 1 - (∑ k, h k ^ 2) / 2 - δ * (K + H) ≤
        ∑ k, ∑ i : Fin (T j), Real.log (p (T j) (h k) (Z j ω i k)) := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun k _ ↦ hk k)
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_div]
      simp [hK, hH]
    have hLM : M ω * Real.exp (-(δ * (K + H))) ≤ L j ω := by
      rw [hLexp, hMdef, ← Real.exp_add, ← sub_eq_add_neg]
      exact Real.exp_le_exp.2 hsum
    have h2 := Real.add_one_le_exp (-(δ * (K + H)))
    have h3 : δ * (K + H) ≤ δ * A := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    linarith [mul_le_mul_of_nonneg_left (show 1 - η ≤ _ by linarith) (hM0 ω)]
  · -- the allocations
    have hEs : ∑ i, E j i ω ≤ K * δ := by
      refine (Finset.sum_le_sum fun i _ ↦
        (le_abs_self _).trans (not_le.1 (hω i).2).le).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hterm : ∀ k, |g j k * (N j k ω / T j) - c * (Δ k * τ j k ω)| ≤
        |g j k - c * Δ k| + c * Δ k * (2 * (K * δ) + 1 / T j) := fun k ↦ by
      have e : g j k * (N j k ω / T j) - c * (Δ k * τ j k ω) =
          (g j k - c * Δ k) * (N j k ω / T j) + c * Δ k * (N j k ω / T j - τ j k ω) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (div_nonneg (hN0 j k ω) (hTr j).le)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hNT1 j k ω)
      · rw [abs_mul, abs_of_nonneg (mul_nonneg hc.le (hΔ0 k))]
        exact mul_le_mul_of_nonneg_left ((hτω k).2.2.trans (by linarith))
          (mul_nonneg hc.le (hΔ0 k))
    have hsum : |φ j ω - ψ j ω| ≤
        ∑ k, |g j k - c * Δ k| + c * S * (2 * (K * δ) + 1 / T j) := by
      simp only [hφ, hψ]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have h1 : δ * (2 * c * S * K) ≤ δ * A := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    have h2 : c * S * (2 * (K * δ) + 1 / T j) = δ * (2 * c * S * K) + c * S / T j := by ring
    linarith
end Main

/-- [INC-P017, Lemma `lem:transfer`] Let `ν₀, D, s`, the constant `c > 0` and the laws `ν^{(T,y)}`
be as in Lemma `lem:local`, let `T_j → ∞` and let `π_j` be policies. There are `Q ∈ 𝒲` and a
subsequence along which, for all `u ∈ (0, 1]` and `h ∈ D^K`,
`R_{⌊u T_j⌋}(π_j, ν^{(T_j,h)}) / √T_j → c r_u(Q, h)`. -/
theorem transfer_regret
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {C : Set (MeasureTheory.Measure ℝ)} {ν₀ : MeasureTheory.Measure ℝ} {D : Set ℝ} {s : ℝ → ℝ}
    {c : ℝ} {p : ℕ → ℝ → ℝ → ℝ}
    (hloc : Incognita.StochasticBandits.IsLocalFamily C ν₀ D s c p)
    {T : ℕ → ℕ} (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (alg : ℕ → Learning.Algorithm Unit α ℝ) :
    ∃ (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)) (φ : ℕ → ℕ),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧ StrictMono φ ∧
      ∀ u : unitInterval, 0 < u → ∀ h : α → ℝ, (∀ k, h k ∈ D) →
        Filter.Tendsto (fun j ↦
          Incognita.StochasticBandits.worstCaseRegret (alg (φ j))
              {Incognita.StochasticBandits.localInstance ν₀ p (T (φ j)) h}
              ⌊(u : ℝ) * T (φ j)⌋₊ /
            ENNReal.ofReal (Real.sqrt (T (φ j))))
          Filter.atTop
          (nhds (ENNReal.ofReal c * Incognita.StochasticBandits.LimitGame.riskAt Q h u)) := by
  have hν₀ := hloc.isProbabilityMeasure
  obtain ⟨P, U, Y, hM⟩ := Incognita.P001.exists_isStrongModel α
  obtain ⟨V, hV⟩ := exists_simulated_coupling hM ν₀ hloc.measurable_score hloc.integral_score
    hloc.integral_score_sq hloc.integrable_score_pow
  -- the horizons are at least `1` after a change of finitely many terms
  set T' : ℕ → ℕ := fun j ↦ max (T j) 1 with hT'
  have hT'1 : ∀ j, 1 ≤ T' j := fun j ↦ le_max_right _ _
  have hTT' : ∀ᶠ j in atTop, T' j = T j :=
    (hT.eventually_ge_atTop 1).mono fun j hj ↦ max_eq_left hj
  have hT'lim : Tendsto T' atTop atTop := hT.congr' (hTT'.mono fun j hj ↦ hj.symm)
  choose Qs u₀ Z τ E W hQs hm hlaw hEm hWm hτm hE hW hsc hτ hrisk using
    fun j ↦ hV (T' j) (hT'1 j) (alg j)
  obtain ⟨φ, hφ, Q, hQ, hlim⟩ := exists_tendsto_riskAt_unit Qs hQs
  refine ⟨Q, φ, hQ, hφ, fun u hu h hh ↦ ?_⟩
  have hn : ∀ j, ⌊(u : ℝ) * T' j⌋₊ ≤ T' j := fun j ↦
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) u.property.2)
  obtain ⟨R, r, hR, hr, hsub⟩ := exists_tendsto_regret_sub hM hloc hh hT'1 hT'lim alg hn hm hlaw
    hEm hWm (fun j ↦ hτm j u) hE hW hsc (fun j ↦ (hτ j).mono fun ω hω ↦ hω u)
  have hr' : Tendsto (fun j ↦ ENNReal.ofReal (r (φ j))) atTop
      (𝓝 (ENNReal.ofReal c * riskAt Q h u)) := by
    simp_rw [hr, ← hrisk _ u hu h]
    exact ENNReal.Tendsto.const_mul (hlim u hu h) (Or.inr ENNReal.ofReal_ne_top)
  refine (tendsto_ofReal_of_sub (hsub.comp hφ.tendsto_atTop) hr').congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually hR, hφ.tendsto_atTop.eventually hTT'] with j hj hTj
  rw [hTj] at hj
  exact hj.symm

end Incognita.P017
