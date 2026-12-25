/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P014.ChangeOfMeasure
public import Mathlib.Data.EReal.BigOperators

/-! # P014, Lemma `lem:typical`: typical size of the likelihood ratio

Proof of the frozen statement `Incognita.Statements.P014.likelihood_ratio_typical`
[INC-P014, Lemma `lem:typical`], with exactly its type (up to the names of unused binders). The
route is the paper's: the exponentials of Hoeffding's lemma, one for each pull of `a`, have a
product of expectation at most `1` (`Incognita.P000.lintegral_prod_map_hist_le_one`), and Markov's
inequality concludes. The logarithm of the density may be `-∞`: `logLikelihoodRatio_le_coe_sum`
bounds the log-likelihood ratio by the sum of the real logarithms, where `log 0 = 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits
open Incognita.BatchedBandits

open scoped ENNReal NNReal

namespace Incognita.P014

/-- The log-likelihood ratio of the pulls of `a` is at most the sum of the real logarithms of the
densities, with the convention `log 0 = 0` of `Real.log`. -/
lemma logLikelihoodRatio_le_coe_sum {α Ω : Type*} [DecidableEq α] {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ}
    (a : α) (P ρ : Measure ℝ) (s : Finset ℕ) (ω : Ω) :
    logLikelihoodRatio A Y (Function.update (fun _ _ ↦ 1) a fun y ↦ (P.rnDeriv ρ y).toNNReal) s ω ≤
      ((∑ u ∈ s, if A u ω = a then llr P ρ (Y u ω) else 0 : ℝ) : EReal) := by
  rw [logLikelihoodRatio, EReal.coe_finsetSum]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hu : A u ω = a
  · rw [hu, Function.update_self]
    simp only [↓reduceIte, llr_def]
    by_cases h0 : (P.rnDeriv ρ (Y u ω)).toNNReal = 0
    · simp [h0]
    · rw [ENNReal.log_pos_real (by simpa using h0) ENNReal.coe_ne_top]
      rfl
  · simp [hu]

/-- [INC-P014, Lemma `lem:typical`] In the setting of Definition `def:Q`, for `ρ ∈ {ρ⁻, ρ⁺}`, `D`
bounding the lengths of the intervals in which the two log-densities take their values, `ε > 0` and
`z ≥ 0`, `𝐐(Λ^ρ ≥ Θ) ≤ e^{-8 ε z / D²}` for the threshold
`Θ = N_a(t_ℓ) (KL(ν_a, ρ) + ε) + (N_a(t_q) - N_a(t_ℓ)) (KL(G, ρ) + ε) + z`. The hypotheses that the
learner is batched, `ℓ ≥ 1` and `z ≥ 0` are not used. -/
@[nolint unusedArguments]
theorem likelihood_ratio_typical {α : Type*}
    [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (alg : Algorithm Unit α ℝ) (_hb : IsBatched alg g)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ν ∈ unitBandits α)
    {a : α} (ha : 0 < gap ν a) (G : Measure ℝ) (hG : G ∈ unitLaws)
    (hGmean : ∫ x, x ∂G = ⨆ b, ∫ y, id y ∂(ν b))
    (hGtilt : ∃ (f : ℝ → ENNReal) (cG : ENNReal) (C : ℝ), Measurable f ∧
      G = (ν a).withDensity f + cG • Measure.dirac 1 ∧
      ∀ᵐ y ∂(ν a), ENNReal.ofReal (Real.exp (-C)) ≤ f y ∧ f y ≤ ENNReal.ofReal (Real.exp C))
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) {ℓ q : ℕ} (_hℓ : 1 ≤ ℓ) (hq : ℓ < q)
    (νG : Kernel α ℝ) [IsMarkovKernel νG]
    (hνG : νG = Kernel.ofFunOfCountable (Function.update (fun c ↦ ν c) a G))
    (ρ : Measure ℝ)
    (hρ : ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 0 ∨
      ρ = ENNReal.ofReal (1 - s) • G + ENNReal.ofReal s • Measure.dirac 1)
    {Λ : (ℕ → Round Unit α ℝ) → EReal}
    (hΛ : Λ = fun ω ↦
      logLikelihoodRatio IT.action IT.feedback
        (Function.update (fun _ _ ↦ 1) a fun y ↦ ((ν a).rnDeriv ρ y).toNNReal)
        (Finset.range (g.t ℓ)) ω +
      logLikelihoodRatio IT.action IT.feedback
        (Function.update (fun _ _ ↦ 1) a fun y ↦ (G.rnDeriv ρ y).toNNReal)
        (Finset.Ico (g.t ℓ) (g.t q)) ω)
    {D : ℝ} (hD : 0 < D)
    (hDν : ∃ l : ℝ, ∀ᵐ y ∂(ν a), Real.log ((ν a).rnDeriv ρ y).toReal ∈ Set.Icc l (l + D))
    (hDG : ∃ l : ℝ, ∀ᵐ y ∂G, Real.log (G.rnDeriv ρ y).toReal ∈ Set.Icc l (l + D))
    {ε z : ℝ} (hε : 0 < ε) (_hz : 0 ≤ z) :
    tiltedMeasure alg g (ℓ + 1) ν νG
        {ω | (((pullCount IT.action a (g.t ℓ) ω : ℝ) *
              ((InformationTheory.klDiv (ν a) ρ).toReal + ε) +
            ((pullCount IT.action a (g.t q) ω : ℝ) - pullCount IT.action a (g.t ℓ) ω) *
              ((InformationTheory.klDiv G ρ).toReal + ε) + z : ℝ) : EReal) ≤ Λ ω} ≤
      ENNReal.ofReal (Real.exp (-(8 * ε * z) / D ^ 2)) := by
  have hνGa : νG a = G := by simp [hνG]
  have := hG.1
  have hρp : IsProbabilityMeasure ρ := by
    rcases hρ with rfl | rfl
    exacts [(mix_mem_unitLaws hG (dirac_mem_unitLaws ⟨le_rfl, zero_le_one⟩) hs.1.le hs.2.le).1.1,
      (mix_mem_unitLaws hG (dirac_mem_unitLaws ⟨zero_le_one, le_rfl⟩) hs.1.le hs.2.le).1.1]
  obtain ⟨-, ⟨_, hac⟩, -⟩ := P000.boundary_tilts_mix hK ν hν ha G hG hGmean hGtilt hs
  obtain ⟨hac1, hac2, -, -⟩ := hac ρ hρ
  set r₀ := g.t ℓ
  set r := g.t q
  have hr₀r : r₀ ≤ r := g.strictMono.monotone hq.le
  set θ := 8 * ε / D ^ 2 with hθ
  have hθ0 : 0 < θ := by positivity
  -- the law of the reward of `a` at the round `n`, and the exponential factor of this round
  let P : ℕ → Measure ℝ := fun n ↦ if n < r₀ then ν a else G
  let x : ℕ → ℝ → ℝ := fun n y ↦ llr (P n) ρ y - (klDiv (P n) ρ).toReal - ε
  let w : ℕ → α → ℝ → ℝ≥0∞ := fun n c y ↦
    ENNReal.ofReal (Real.exp (θ * if c = a then x n y else 0))
  have hw : ∀ n, Measurable fun p : α × ℝ ↦ w n p.1 p.2 := fun n ↦
    measurable_from_prod_countable_right fun c ↦ by
      by_cases hc : c = a
      · simp only [w, x, hc, ↓reduceIte]
        exact (((((measurable_llr _ _).sub_const _).sub_const _).const_mul θ).exp).ennreal_ofReal
      · simp [w, hc, measurable_const]
  have hone : ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q], Q ≪ ρ →
      (∃ l : ℝ, ∀ᵐ y ∂Q, Real.log (Q.rnDeriv ρ y).toReal ∈ Set.Icc l (l + D)) →
      ∫⁻ y, ENNReal.ofReal (Real.exp (θ * (llr Q ρ y - (klDiv Q ρ).toReal - ε))) ∂Q ≤ 1 := by
    rintro Q _ hQ ⟨l, hl⟩
    rw [toReal_klDiv_of_measure_eq hQ (by simp)]
    exact P000.lintegral_exp_sub_le_one_of_ae_mem_Icc (measurable_llr Q ρ) hD hl
  have hint : ∀ n z', ∫⁻ y, w n z'.2 y ∂((Environment.banditSeq
      fun n ↦ if n < r₀ then ν else νG).feedback n z') ≤ 1 := fun n z' ↦ by
    simp only [feedback_banditSeq, Kernel.prodMkLeft_apply]
    by_cases hc : z'.2 = a
    · by_cases hn : n < r₀
      · simpa only [w, x, P, hc, hn, ↓reduceIte] using hone (ν a) hac1 hDν
      · simpa only [w, x, P, hc, hn, ↓reduceIte, hνGa] using hone G hac2 hDG
    · simp [w, hc]
  have hwm : Measurable fun h : Hist Unit α ℝ r ↦ ∏ i : Fin r, w i (h i).action (h i).feedback :=
    Finset.measurable_prod _ fun i _ ↦
      (hw i).comp (LMLExplore.measurable_round_action_feedback i)
  have h1 : ∫⁻ ω, ∏ i : Fin r, w i (IT.hist r ω i).action (IT.hist r ω i).feedback
      ∂(tiltedMeasure alg g (ℓ + 1) ν νG) ≤ 1 := by
    rw [← lintegral_map hwm (IT.measurable_hist r)]
    exact P000.lintegral_prod_map_hist_le_one alg _ hw hint r
  -- on the event, the product is at least `e^{θ z}`
  have hge : ∀ ω : ℕ → Round Unit α ℝ,
      (((pullCount IT.action a r₀ ω : ℝ) * ((klDiv (ν a) ρ).toReal + ε) +
        ((pullCount IT.action a r ω : ℝ) - pullCount IT.action a r₀ ω) *
          ((klDiv G ρ).toReal + ε) + z : ℝ) : EReal) ≤ Λ ω →
      ENNReal.ofReal (Real.exp (θ * z)) ≤
        ∏ i : Fin r, w i (IT.hist r ω i).action (IT.hist r ω i).feedback := fun ω hω ↦ by
    rw [hΛ] at hω
    replace hω := hω.trans (add_le_add (logLikelihoodRatio_le_coe_sum a (ν a) ρ _ ω)
      (logLikelihoodRatio_le_coe_sum a G ρ _ ω))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hω
    change _ ≤ ∏ i : Fin r, w i (IT.action i ω) (IT.feedback i ω)
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ w i (IT.action i ω) (IT.feedback i ω)) r,
      ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
      ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hθ0.le))
    have hcount : ∀ t, (pullCount IT.action a t ω : ℝ) =
        ∑ u ∈ Finset.range t, if IT.action u ω = a then (1 : ℝ) else 0 := fun t ↦ by
      rw [pullCount_eq_sum]
      push_cast
      rfl
    have hN : (pullCount IT.action a r ω : ℝ) - pullCount IT.action a r₀ ω =
        ∑ u ∈ Finset.Ico r₀ r, if IT.action u ω = a then (1 : ℝ) else 0 := by
      rw [hcount, hcount, ← Finset.sum_range_add_sum_Ico _ hr₀r, add_sub_cancel_left]
    have hs1 : ∑ u ∈ Finset.range r₀, (if IT.action u ω = a then x u (IT.feedback u ω) else 0) =
        (∑ u ∈ Finset.range r₀, if IT.action u ω = a then llr (ν a) ρ (IT.feedback u ω) else 0) -
          (pullCount IT.action a r₀ ω : ℝ) * ((klDiv (ν a) ρ).toReal + ε) := by
      rw [hcount, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [x, P, Finset.mem_range.1 hu, ↓reduceIte]
      split_ifs <;> ring
    have hs2 : ∑ u ∈ Finset.Ico r₀ r, (if IT.action u ω = a then x u (IT.feedback u ω) else 0) =
        (∑ u ∈ Finset.Ico r₀ r, if IT.action u ω = a then llr G ρ (IT.feedback u ω) else 0) -
          ((pullCount IT.action a r ω : ℝ) - pullCount IT.action a r₀ ω) *
            ((klDiv G ρ).toReal + ε) := by
      rw [hN, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [x, P, (Finset.mem_Ico.1 hu).1.not_gt, ↓reduceIte]
      split_ifs <;> ring
    rw [← Finset.sum_range_add_sum_Ico _ hr₀r, hs1, hs2]
    linarith
  -- Markov's inequality
  have hmk := (mul_meas_ge_le_lintegral₀ (μ := tiltedMeasure alg g (ℓ + 1) ν νG)
    (hwm.comp (IT.measurable_hist r)).aemeasurable (ENNReal.ofReal (Real.exp (θ * z)))).trans h1
  have hexp : ENNReal.ofReal (Real.exp (-(8 * ε * z) / D ^ 2)) =
      (ENNReal.ofReal (Real.exp (θ * z)))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, hθ]
    congr 2
    ring
  rw [hexp, ENNReal.le_inv_iff_mul_le, mul_comm]
  exact (mul_le_mul_right (measure_mono fun ω hω ↦ hge ω hω) _).trans hmk

end Incognita.P014
