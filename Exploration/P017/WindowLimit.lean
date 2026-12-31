/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P017.WindowRisk
public import Incognita.StochasticBandits.TieWindows

/-! # From the priors `ρ^n` to their limit

Step 4 of the proof of [INC-P017, Lemma `lem:window`].

* `integral_scaledPrior_le`: an upper bound of `∫ G dρ^n_t`, for a continuous `G` with
  `|G(h)| ≤ C / (1 + |h|²)` on `S`, passes to the limit `ρ_t`;
* `continuous_integral_invariantLikelihood`, `integral_mul_integral_invariantLikelihood`: for a
  finite measure `ν` on the pairs of a path and a time whose states are close to `𝒦`,
  `h ↦ ∫ Λ_h dν` is continuous, and `∫ h_k ∫ Λ_h dν ρ_t(dh) = ∫ m_k(t, st) dν`.

Draft (not reviewed, namespace `Incognita.Exploration.P017`): a step of the proof of
[INC-P017, Lemma `lem:window`]. It waits for the proof pull request of `window`, which moves it to
`Incognita/P017/`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval

namespace Incognita.Exploration.P017

open Incognita.P017 Incognita.StochasticBandits.LimitGame

variable {α : Type*} [Fintype α] [Nontrivial α]

omit [Nontrivial α] in
lemma abs_le_one_add_sum_sq (g : α → ℝ) (k : α) : |g k| ≤ 1 + ∑ k, g k ^ 2 := by
  have h := Finset.single_le_sum (f := fun k ↦ g k ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  nlinarith [sq_abs (g k), sq_nonneg (|g k| - 1)]

/-- **The limit of the priors** (Step 4 of the proof of [INC-P017, Lemma `lem:window`]). The test
function on `ℝ^K` is `G(P g / √t) / (1 + (∑_k g_k)²)`, where `P` subtracts the average. -/
lemma integral_scaledPrior_le [DecidableEq α] {ρ : Measure (α → ℝ)}
    (hρ : IsLeastFavourableLimit α ρ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {G : (α → ℝ) → ℝ}
    (hG : Continuous G) {C E : ℝ} (hC : 0 ≤ C)
    (hb : ∀ h, ∑ k, h k = 0 → |G h| ≤ C / (1 + ∑ k, h k ^ 2))
    (h : ∀ (π : Measure (α → ℝ)) (n : ℕ), IsProbabilityMeasure π →
      (∃ F : Finset (α → ℝ), π (↑F)ᶜ = 0) → IsExchangeablePrior π →
      value α ≤ invariantBayesValue α π + ((n : ℝ≥0∞) + 1)⁻¹ →
        ∫ g, G g ∂scaledPrior t π ≤ 1 / ((n : ℝ) + 1) + E) :
    ∫ g, G g ∂scaledPrior t ρ ≤ E := by
  set K : ℝ := (Fintype.card α : ℝ)
  have hK : 1 ≤ K := Nat.one_le_cast.2 Fintype.card_pos
  let P : (α → ℝ) → α → ℝ := fun g k ↦ g k - K⁻¹ * ∑ j, g j
  have hPc : Continuous P := by fun_prop
  let f : (α → ℝ) → ℝ := fun g ↦ G ((√t)⁻¹ • P g) * (1 + (∑ k, g k) ^ 2)⁻¹
  have hPs' : Continuous fun g ↦ (√t)⁻¹ • P g := by fun_prop
  have hsc : Continuous fun g : α → ℝ ↦ 1 + (∑ k, g k) ^ 2 := by fun_prop
  have hfc : Continuous f :=
    Continuous.mul (f := fun g ↦ G ((√t)⁻¹ • P g)) (g := fun g ↦ (1 + (∑ k, g k) ^ 2)⁻¹)
      (hG.comp hPs') (hsc.inv₀ fun g ↦ by positivity)
  have hPs : ∀ g, ∑ k, P g k = 0 := fun g ↦ by
    simp only [P, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change _ - K * _ = 0
    field_simp
    ring
  have hPsq : ∀ g, ∑ k, g k ^ 2 ≤ ∑ k, P g k ^ 2 + (∑ k, g k) ^ 2 := fun g ↦ by
    have h1 : ∑ k, g k ^ 2 = ∑ k, P g k ^ 2 + K⁻¹ * (∑ k, g k) ^ 2 := by
      have h2 : ∀ k, g k ^ 2 = P g k ^ 2 + 2 * (K⁻¹ * ∑ j, g j) * P g k +
          (K⁻¹ * ∑ j, g j) ^ 2 := fun k ↦ by simp only [P]; ring
      rw [Finset.sum_congr rfl fun k _ ↦ h2 k, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hPs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change _ + K * _ = _
      field_simp
      ring
    rw [h1]
    gcongr
    exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ hK)
  have hfb : ∀ g, ‖f g‖ ≤ C * (1 + ∑ k, g k ^ 2)⁻¹ := fun g ↦ by
    have h1 : ∑ k, ((√t)⁻¹ • P g) k = 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hPs, mul_zero]
    have h2 : ∑ k, P g k ^ 2 ≤ ∑ k, ((√t)⁻¹ • P g) k ^ 2 := Finset.sum_le_sum fun k _ ↦ by
      rw [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt ht.le]
      exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_inv₀ ht).2 ht1)
    have h3 : 0 ≤ ∑ k, P g k ^ 2 := by positivity
    have h4 : 0 ≤ ∑ k, g k ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + (∑ k, g k) ^ 2)⁻¹)]
    refine (mul_le_mul_of_nonneg_right (hb _ h1) (by positivity)).trans ?_
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv]
    gcongr
    nlinarith [hPsq g, mul_nonneg (h3.trans h2) (sq_nonneg (∑ k, g k))]
  have hf0 : Tendsto f (cocompact (α → ℝ)) (𝓝 0) := by
    refine squeeze_zero_norm hfb ?_
    rw [← mul_zero C]
    refine (tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun g ↦ ?_)
      (tendsto_norm_cocompact_atTop (E := α → ℝ)))).const_mul C
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ abs_le_one_add_sum_sq g k
  have hint : ∀ π : Measure (α → ℝ), IsExchangeablePrior π →
      ∫ g, G g ∂scaledPrior t π = ∫ g, f g ∂π := fun π hπ ↦ by
    rw [scaledPrior, integral_map (by fun_prop) hG.aestronglyMeasurable]
    refine integral_congr_ae (hπ.ae_sum_eq_zero.mono fun g hg ↦ ?_)
    have h1 : P g = g := by funext k; simp [P, hg]
    simp [f, h1, hg]
  obtain ⟨ρs, hρs, hlim⟩ := hρ.exists_seq
  rw [hint ρ hρ.isExchangeablePrior]
  have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add_const E
  rw [zero_add] at h1
  refine le_of_tendsto_of_tendsto' (hlim f hfc hf0) h1 fun n ↦ ?_
  rw [← hint _ (hρs n).2.2.1]
  exact h (ρs n) n (hρs n).1 (hρs n).2.1 (hρs n).2.2.1 (hρs n).2.2.2

section Joint

variable {ν : Measure (Omega α × I)} [IsFiniteMeasure ν] {C : ℝ}

omit [Nontrivial α] in
lemma measurable_invariantLikelihood_joint :
    Measurable fun q : (α → ℝ) × (Omega α × I) ↦ invariantLikelihood q.1 q.2.2 q.2.1 := by
  have h1 : ∀ k, Measurable fun q : (α → ℝ) × (Omega α × I) ↦ q.2.1.1 q.2.2 k := fun k ↦
    Continuous.measurable (by fun_prop)
  have h2 : ∀ k, Measurable fun q : (α → ℝ) × (Omega α × I) ↦ q.2.1.2 q.2.2 k := fun k ↦
    Continuous.measurable (by fun_prop)
  unfold invariantLikelihood empiricalMean
  fun_prop

/-- The bound of `(1 + |g|²)² Λ_g` on `S` bounds `Λ_h` for every `h`: a constant added to all the
coordinates of `h` does not change `Λ_h`. -/
lemma invariantLikelihood_le_of_forall {ω : Omega α} {v : I} (hω : ω.2 ∈ allocations α)
    (hv : 0 < v) (hC : ∀ g : α → ℝ, ∑ k, g k = 0 →
      (1 + ∑ k, g k ^ 2) ^ 2 * invariantLikelihood g v ω ≤ C) (h : α → ℝ) :
    invariantLikelihood h v ω ≤ C := by
  set c : ℝ := -((Fintype.card α : ℝ)⁻¹ * ∑ j, h j)
  have h1 : ∑ k, (h + fun _ : α ↦ c) k = 0 := by
    have : (Fintype.card α : ℝ) ≠ 0 := by positivity
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, c]
    field_simp
    ring
  have h2 := hC _ h1
  rw [invariantLikelihood_add_const hv hω] at h2
  have h3 : 0 ≤ ∑ k, (h + fun _ : α ↦ c) k ^ 2 := by positivity
  have h4 : 0 ≤ invariantLikelihood h v ω := (Real.exp_pos _).le
  nlinarith [mul_nonneg h3 h4, mul_nonneg (mul_nonneg h3 h3) h4]

/-- `h ↦ ∫ Λ_h dν` is continuous. -/
lemma continuous_integral_invariantLikelihood
    (hν : ∀ᵐ p ∂ν, p.1.2 ∈ allocations α ∧ 0 < p.2 ∧ ∀ g : α → ℝ, ∑ k, g k = 0 →
      (1 + ∑ k, g k ^ 2) ^ 2 * invariantLikelihood g p.2 p.1 ≤ C) :
    Continuous fun h : α → ℝ ↦ ∫ p, invariantLikelihood h p.2 p.1 ∂ν := by
  refine continuous_of_dominated (bound := fun _ ↦ C) (fun h ↦
    (measurable_invariantLikelihood_joint.comp measurable_prodMk_left).aestronglyMeasurable)
    (fun h ↦ hν.mono fun p hp ↦ ?_) (integrable_const C) (ae_of_all _ fun p ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ invariantLikelihood h p.2 p.1 from
      (Real.exp_pos _).le)]
    exact invariantLikelihood_le_of_forall hp.1 hp.2.1 hp.2.2 h
  · unfold invariantLikelihood
    fun_prop

omit [Nontrivial α] in
/-- **The posterior means by Fubini's theorem**: `∫ h_k ∫ Λ_h dν ρ_t(dh) = ∫ m_k(t, st) dν`. -/
lemma integral_mul_integral_invariantLikelihood {ρ : Measure (α → ℝ)} [IsFiniteMeasure ρ]
    (hρ : IsExchangeablePrior ρ) (t : ℝ) (k : α)
    (hν : ∀ᵐ p ∂ν, p.1.2 ∈ allocations α ∧ 0 < p.2 ∧ ∀ g : α → ℝ, ∑ k, g k = 0 →
      (1 + ∑ k, g k ^ 2) ^ 2 * invariantLikelihood g p.2 p.1 ≤ C) :
    Integrable (fun p : Omega α × I ↦ postMean ρ t (pathState p.2 p.1) k) ν ∧
      Integrable (fun h : α → ℝ ↦ h k * ∫ p, invariantLikelihood h p.2 p.1 ∂ν)
        (scaledPrior t ρ) ∧
      ∫ h, h k * ∫ p, invariantLikelihood h p.2 p.1 ∂ν ∂scaledPrior t ρ =
        ∫ p, postMean ρ t (pathState p.2 p.1) k ∂ν := by
  have : IsFiniteMeasure (scaledPrior t ρ) := by unfold scaledPrior; infer_instance
  have hS := (hρ.scaledPrior t).ae_sum_eq_zero
  have hm : Measurable fun q : (α → ℝ) × (Omega α × I) ↦
      q.1 k * invariantLikelihood q.1 q.2.2 q.2.1 :=
    ((measurable_pi_apply k).comp measurable_fst).mul measurable_invariantLikelihood_joint
  have hq : Integrable (fun q : (α → ℝ) × (Omega α × I) ↦
      q.1 k * invariantLikelihood q.1 q.2.2 q.2.1) ((scaledPrior t ρ).prod ν) := by
    refine Integrable.of_bound hm.aestronglyMeasurable C ?_
    have h1 : ∀ᵐ q ∂(scaledPrior t ρ).prod ν, ∑ k, q.1 k = 0 :=
      Measure.quasiMeasurePreserving_fst.ae hS
    have h2 := Measure.quasiMeasurePreserving_snd (μ := scaledPrior t ρ) (ν := ν) |>.ae hν
    filter_upwards [h1, h2] with q hq1 hq2
    have h3 := hq2.2.2 q.1 hq1
    have h4 : 0 ≤ invariantLikelihood q.1 q.2.2 q.2.1 := (Real.exp_pos _).le
    have h5 := abs_le_one_add_sum_sq q.1 k
    have h6 : 0 ≤ ∑ k, q.1 k ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h4]
    refine (mul_le_mul_of_nonneg_right (h5.trans ?_) h4).trans h3
    nlinarith
  have hpost : (fun p : Omega α × I ↦ ∫ h, h k * invariantLikelihood h p.2 p.1 ∂scaledPrior t ρ)
      =ᵐ[ν] fun p ↦ postMean ρ t (pathState p.2 p.1) k := hν.mono fun p hp ↦ by
    simp only [postMean, stateLikelihood_pathState hp.2.1 hp.1]
  have h1 := hq.integral_prod_right
  have h2 := hq.integral_prod_left
  simp only [integral_const_mul] at h2
  refine ⟨h1.congr hpost, h2, ?_⟩
  simp only [← integral_const_mul]
  rw [integral_integral_swap hq]
  exact integral_congr_ae hpost

end Joint

end Incognita.Exploration.P017
