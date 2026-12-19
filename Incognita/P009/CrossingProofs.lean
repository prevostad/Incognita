/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.GaussianTails

/-! # P009, `lem:crossing`, `lem:3-pstar`, `lem:2b-gauss`: the frozen statements

The proofs of the frozen statements of [INC-P009, Lemma `lem:crossing`], [INC-P009, Lemma
`lem:3-pstar`] and [INC-P009, Lemma `lem:2b-gauss`], from the lemmas of `Incognita.P009.Crossing`,
`Incognita.P009.CrossingTail` and `Incognita.P009.GaussianTails`:

* `crossing_drift` (`lem:crossing`(i)), from `measureReal_exists_crossing_le_tsum` and
  `tsum_cdf_sub_mul_sqrt_le`; the event with `n ≤ m` is contained in the event for every `n ≥ 1`;
* `crossing_sqrt` (`lem:crossing`(ii)), from `measureReal_exists_le_neg_mul_sqrt_le_iInf`;
* `psi2_neg_le` (`lem:crossing`(iii)), which is `integral_max_sub_sq_le`;
* `sum_normal_tail` (`lem:crossing`(iv)), from `tsum_cdf_sub_mul_sqrt_le_sq_add_one`;
* `pstar_bound` (`lem:3-pstar`), which is `pstar_le`;
* `gauss_tail_shift`, `gauss_tail_sums`, `pstar_bound_sharp` (`lem:2b-gauss`(a), (b), (c)), from
  `cdf_neg_add_le`, `tsum_exp_neg_mul_sqrt_le`, `mul_tsum_cdf_neg_add_mul_sqrt_le` and
  `pstar_le_two_mul_sqrt_two_mul_exp`.

The probabilities of the frozen statements are measures in `ℝ≥0∞`, those of the lemmas `P.real`:
`ℙ s = ENNReal.ofReal (ℙ.real s)` for a finite measure.
-/

@[expose] public section

open MeasureTheory Real Set

namespace Incognita.P009

/-- **[INC-P009, Lemma `lem:crossing`(i)]**: for a random walk with `𝒩(0, 1)` steps, `b > 0`,
`γ > 0` and `m ≥ 1`, `P(∃ n ∈ [1, m], S_n ≤ -γ n - b √n) ≤ ∑_{n ≥ 1} Φ̄(b + γ √n) ≤ Ψ₂(-b) / γ²`,
and the series converges. -/
theorem crossing_drift {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) {b γ : ℝ} (_hb : 0 < b) (hγ : 0 < γ) {m : ℕ}
    (_hm : 1 ≤ m) :
    let Φbar : ℝ → ℝ := fun x ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-x)
    Summable (fun n : ℕ ↦ Φbar (b + γ * √((n : ℝ) + 1))) ∧
      ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧
          ∑ i ∈ Finset.range n, ξ i ω ≤ -γ * n - b * √(n : ℝ)} ≤
        ENNReal.ofReal (∑' n : ℕ, Φbar (b + γ * √((n : ℝ) + 1))) ∧
      ∑' n : ℕ, Φbar (b + γ * √((n : ℝ) + 1)) ≤
        (∫ z, max (z - b) 0 ^ 2 ∂ProbabilityTheory.gaussianReal 0 1) / γ ^ 2 := by
  intro Φbar
  have hf : (fun n : ℕ ↦ Φbar (b + γ * √((n : ℝ) + 1))) =
      fun n : ℕ ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        (-b - γ * √((n : ℝ) + 1)) := by
    funext n; simp only [Φbar, neg_add']
  obtain ⟨hs, hle⟩ := tsum_cdf_sub_mul_sqrt_le (-b) hγ
  refine ⟨hf ▸ hs, ?_, ?_⟩
  · have hsub : {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧
          ∑ i ∈ Finset.range n, ξ i ω ≤ -γ * n - b * √(n : ℝ)} ⊆
        {ω | ∃ n : ℕ, 1 ≤ n ∧ ∑ i ∈ Finset.range n, ξ i ω ≤ -γ * n - b * √(n : ℝ)} := by
      rintro ω ⟨n, hn, -, h⟩
      exact ⟨n, hn, h⟩
    refine (measure_mono hsub).trans ?_
    rw [← ofReal_measureReal (measure_ne_top _ _), hf]
    exact ENNReal.ofReal_le_ofReal (measureReal_exists_crossing_le_tsum hξind hξ b hγ)
  · rw [hf]
    simpa [sub_eq_add_neg] using hle

/-- **[INC-P009, Lemma `lem:crossing`(ii)]**: for a random walk with measurable `𝒩(0, 1)` steps,
`b > 0` and `m ≥ 1`, `P(∃ n ∈ [1, m], S_n ≤ -b √n) ≤ p*(b, m)`. -/
theorem crossing_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ}
    (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) {b : ℝ} (hb : 0 < b) {m : ℕ} (_hm : 1 ≤ m) :
    ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ ∑ i ∈ Finset.range n, ξ i ω ≤ -b * √(n : ℝ)} ≤
      ENNReal.ofReal (⨅ η : Set.Ioi (0 : ℝ),
        2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))) := by
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal
    (measureReal_exists_le_neg_mul_sqrt_le_iInf hξm hξind hξ hb.le m)

/-- **[INC-P009, Lemma `lem:crossing`(iii)]**: for `b > 0`, `Ψ₂(-b) ≤ φ(b) (2/b³ + 3/b⁵)`. -/
theorem psi2_neg_le {b : ℝ} (hb : 0 < b) :
    ∫ z, max (z - b) 0 ^ 2 ∂ProbabilityTheory.gaussianReal 0 1 ≤
      ProbabilityTheory.gaussianPDFReal 0 1 b * (2 / b ^ 3 + 3 / b ^ 5) :=
  integral_max_sub_sq_le hb

/-- **[INC-P009, Lemma `lem:crossing`(iv)]**: for `b > 0` and `Δ > 0`,
`∑_{s ≥ 1} Φ̄(√s Δ - b) ≤ (b² + 1) / Δ²`, and the series converges. -/
theorem sum_normal_tail {b Δ : ℝ} (_hb : 0 < b) (hΔ : 0 < Δ) :
    Summable (fun s : ℕ ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        (-(√((s : ℝ) + 1) * Δ - b))) ∧
      ∑' s : ℕ, ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (-(√((s : ℝ) + 1) * Δ - b)) ≤ (b ^ 2 + 1) / Δ ^ 2 := by
  have hf : (fun s : ℕ ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        (-(√((s : ℝ) + 1) * Δ - b))) =
      fun s : ℕ ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        (b - Δ * √((s : ℝ) + 1)) := by
    funext s; rw [neg_sub, mul_comm]
  rw [hf]
  exact tsum_cdf_sub_mul_sqrt_le_sq_add_one b hΔ

/-- **[INC-P009, Lemma `lem:3-pstar`]**: for `b ≥ 1` and `m ≥ 1`,
`p*(b, m) ≤ min {1, 4 √e ((b² + 1) log m + 1) φ(b) / b}`. -/
theorem pstar_bound {b : ℝ} (hb : 1 ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(b / √(1 + (η : ℝ)))) ≤
      min 1 (4 * Real.exp (1 / 2) * ((b ^ 2 + 1) * Real.log m + 1) *
        (ProbabilityTheory.gaussianPDFReal 0 1 b / b)) :=
  pstar_le hb hm

/-- **[INC-P009, Lemma `lem:2b-gauss`(a)]**: for `b > 0` and `u ≥ 0`,
`Φ̄(b + u) ≤ (φ(b) / b) e^{-bu}`. -/
theorem gauss_tail_shift {b : ℝ} (hb : 0 < b) {u : ℝ} (hu : 0 ≤ u) :
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(b + u)) ≤
      ProbabilityTheory.gaussianPDFReal 0 1 b / b * Real.exp (-(b * u)) :=
  cdf_neg_add_le hb hu

/-- **[INC-P009, Lemma `lem:2b-gauss`(b)]**: for `ξ > 0`,
`∑_{k ≥ 1} e^{-ξ √k} ≤ e^{-ξ} (1 + 2 (1 + ξ) / ξ²)`, and for `b > 0`, `x > 0` and `T ≥ 1`,
`T x² ∑_{k ≥ 1} Φ̄(b + x √k) ≤ (2 T φ(b) / b³) χ(bx)`; both series converge. -/
theorem gauss_tail_sums {b : ℝ} (hb : 0 < b) :
    (∀ ξ : ℝ, 0 < ξ →
      Summable (fun k : ℕ ↦ Real.exp (-(ξ * √((k : ℝ) + 1)))) ∧
        ∑' k : ℕ, Real.exp (-(ξ * √((k : ℝ) + 1))) ≤
          Real.exp (-ξ) * (1 + 2 * (1 + ξ) / ξ ^ 2)) ∧
    ∀ x : ℝ, 0 < x → ∀ T : ℕ, 1 ≤ T →
      Summable (fun k : ℕ ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (-(b + x * √((k : ℝ) + 1)))) ∧
        T * x ^ 2 * ∑' k : ℕ, ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
            (-(b + x * √((k : ℝ) + 1))) ≤
          2 * T * ProbabilityTheory.gaussianPDFReal 0 1 b / b ^ 3 *
            (((b * x) ^ 2 / 2 + b * x + 1) * Real.exp (-(b * x))) :=
  ⟨fun _ hξ ↦ tsum_exp_neg_mul_sqrt_le hξ,
    fun _ hx T _ ↦ mul_tsum_cdf_neg_add_mul_sqrt_le hb hx (Nat.cast_nonneg T)⟩

/-- **[INC-P009, Lemma `lem:2b-gauss`(c)]**: for `b ≥ 1` and `m ≥ 1`,
`p*(b, m) ≤ 2 √(2e) ((b² + 1) log m + 1) φ(b) / b`. -/
theorem pstar_bound_sharp {b : ℝ} (hb : 1 ≤ b) {m : ℕ} (hm : 1 ≤ m) :
    ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-(b / √(1 + (η : ℝ)))) ≤
      2 * √(2 * Real.exp 1) * ((b ^ 2 + 1) * Real.log m + 1) *
        (ProbabilityTheory.gaussianPDFReal 0 1 b / b) :=
  pstar_le_two_mul_sqrt_two_mul_exp hb hm

end Incognita.P009
