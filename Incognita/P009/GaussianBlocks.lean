/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForLML.Probability.SubGaussianMaximal
public import LMLExplore.Probability.Distributions.Gaussian.Real

/-! # P009, `lem:ma3-blocks`: blocks of a Gaussian index

[INC-P009, Lemma `lem:ma3-blocks`]: for `X_1, X_2, …` i.i.d. of law `𝒩(θ₀, 1)`, `x > 0`, `G`
non-negative and non-increasing on `[1, ∞)` and `1 ≤ m ≤ M`,
`P(∃ n ∈ [m, M] : μ̂_n + √(2 G(n) / n) < θ₀ - x) ≤ exp (-(m / M) G(M) - m x² / 2)`.

The proof is the paper's: with `d = x + √(2 G(M) / M)`, the event implies `μ̂_n < θ₀ - d` for some
`n ≥ m` (Step 1, `G(n) / n ≥ G(M) / M`), hence that the exponential supermartingale
`d ∑_{k < n} (θ₀ - X_k) - d² n / 2` exceeds `m d² / 2` (Step 2, the likelihood ratio of
`𝒩(θ₀ - d, 1)` to `𝒩(θ₀, 1)`), of probability at most `e^{-m d² / 2}` by Ville's inequality
(`Incognita.measure_exists_le_mul_sum_sub_le_of_iIndepFun`, Step 3); and `d² ≥ x² + 2 G(M) / M`.
-/

@[expose] public section

open MeasureTheory Real Finset

namespace Incognita.P009

/-- **[INC-P009, Lemma `lem:ma3-blocks`]**: for i.i.d. `𝒩(θ₀, 1)` samples, `x > 0`, `G`
non-negative and non-increasing on `[1, ∞)` and real `1 ≤ m ≤ M`,
`P(∃ n ∈ [m, M] ∩ ℕ : μ̂_n + √(2 G(n) / n) < θ₀ - x) ≤ exp (-(m / M) G(M) - m x² / 2)`. The
instance `IsProbabilityMeasure ℙ` of the frozen type is not used: it follows from the independence
of the samples. -/
@[nolint unusedArguments]
theorem gaussian_index_blocks {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {θ₀ : ℝ}
    {X : ℕ → Ω → ℝ}
    (hX : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.gaussianReal θ₀ 1) ℙ)
    (hXind : ProbabilityTheory.iIndepFun X ℙ) {x : ℝ} (hx : 0 < x) {G : ℝ → ℝ}
    (hG0 : ∀ t, 1 ≤ t → 0 ≤ G t) (hG : AntitoneOn G (Set.Ici 1)) {m M : ℝ} (hm : 1 ≤ m)
    (hmM : m ≤ M) :
    ℙ {ω | ∃ n : ℕ, m ≤ n ∧ (n : ℝ) ≤ M ∧
        (∑ i ∈ Finset.range n, X i ω) / n + √(2 * G n / n) < θ₀ - x} ≤
      ENNReal.ofReal (Real.exp (-(m / M * G M) - m * x ^ 2 / 2)) := by
  have hM1 : 1 ≤ M := hm.trans hmM
  have hM0 : 0 < M := by linarith
  have hGM : 0 ≤ G M := hG0 M hM1
  set r := √(2 * G M / M) with hr
  set d := x + r with hd
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hr2 : r ^ 2 = 2 * G M / M := sq_sqrt (by positivity)
  -- the centred steps `θ₀ - X_k` are independent and `1`-sub-Gaussian
  set Y : ℕ → Ω → ℝ := fun k ω ↦ -(X k ω - θ₀) with hYdef
  have hYind : ProbabilityTheory.iIndepFun Y ℙ :=
    hXind.comp (fun _ y ↦ -(y - θ₀)) fun _ ↦ by fun_prop
  have hYsub : ∀ k, ProbabilityTheory.HasSubgaussianMGF (Y k) 1 ℙ := fun k ↦ by
    exact (LMLExplore.hasSubgaussianMGF_sub_of_hasLaw_gaussianReal (hX k)).neg
  have hville := Incognita.measure_exists_le_mul_sum_sub_le_of_iIndepFun hYind hYsub d
    (m * d ^ 2 / 2)
  refine (measure_mono fun ω hω ↦ ?_).trans (hville.trans (ENNReal.ofReal_le_ofReal ?_))
  · -- Steps 1 and 2: the event implies the crossing of the supermartingale
    obtain ⟨n, hmn, hnM, hlt⟩ := hω
    have hn1 : (1 : ℝ) ≤ n := hm.trans hmn
    have hn0 : (0 : ℝ) < n := by linarith
    have hGn : G M ≤ G n := hG (Set.mem_Ici.2 hn1) (Set.mem_Ici.2 hM1) hnM
    have hrn : r ≤ √(2 * G n / n) := by
      refine sqrt_le_sqrt ?_
      calc 2 * G M / M ≤ 2 * G M / n := div_le_div_of_nonneg_left (by positivity) hn0 hnM
        _ ≤ 2 * G n / n := by gcongr
    have hS : ∑ i ∈ Finset.range n, X i ω < n * (θ₀ - d) := by
      have : (∑ i ∈ Finset.range n, X i ω) / n < θ₀ - d := by rw [hd]; linarith
      rwa [div_lt_iff₀ hn0, mul_comm] at this
    have hsumY : ∑ k ∈ Finset.range n, Y k ω = n * θ₀ - ∑ i ∈ Finset.range n, X i ω := by
      simp only [hYdef, neg_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    refine ⟨n, ?_⟩
    rw [hsumY]
    have hd0 : 0 ≤ d := by rw [hd]; linarith
    have h1 : d * (n * d) ≤ d * (n * θ₀ - ∑ i ∈ Finset.range n, X i ω) :=
      mul_le_mul_of_nonneg_left (by linarith) hd0
    have h2 : m * d ^ 2 ≤ n * d ^ 2 := mul_le_mul_of_nonneg_right hmn (sq_nonneg d)
    push_cast
    nlinarith
  · -- the exponent: `d² ≥ x² + 2 G(M) / M`
    rw [exp_le_exp]
    have hd2 : x ^ 2 + 2 * G M / M ≤ d ^ 2 := by
      rw [hd, ← hr2]; nlinarith [mul_nonneg hx.le hr0]
    have : m * (x ^ 2 + 2 * G M / M) ≤ m * d ^ 2 := mul_le_mul_of_nonneg_left hd2 (by linarith)
    have heq : m * (x ^ 2 + 2 * G M / M) = m * x ^ 2 + 2 * (m / M * G M) := by ring
    linarith

end Incognita.P009
