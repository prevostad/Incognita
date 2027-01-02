/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P019.GuardSize
public import Incognita.P019.PairBoxRate
public import Incognita.P019.TypicalSets

/-! # P019, `prop:pair`: the best sequential constant of one pair

The lower bound is that of every logarithmic box (`box_lower`). If there is a logarithmic box, the
boxes of Definition `def:pairbox` for the pair `(P, Q)` have rates at most `(1 + δ)² / ζ`
(`pair_box`), for all `δ ∈ (0, 1)` and `ζ < 𝒦(P, m(Q))`. They need typical sets for `P` and `Q`
(`exists_isTypical`) and phases that are long enough (`exists_forall_pairBox_phase_long`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits
  Incognita.StochasticBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P019

/-- "Each phase `k ≥ k₀` is long enough if `k₀` is large" [INC-P019, after Definition
`def:pairbox`]: the number of rounds of the points 1 to 3 is `O(j²)`, and a phase has more than
`e^j / 2 - 1` rounds. -/
lemma exists_forall_pairBox_phase_long {β₀ ζ δ : ℝ} (hβ₀ : 1 ≤ β₀) (hζ : 0 < ζ) (hδ : 0 < δ) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k, k₀ ≤ k →
      PairBox.phaseEnd δ k + (2 * ⌈√(PairBox.level δ (k + 1) : ℝ)⌉₊ +
        PairBox.confirmSize ζ δ (PairBox.level δ (k + 1)) + PairBox.level δ (k + 1) ^ 2 +
          Lift.maxSamples β₀ (PairBox.level δ (k + 1))) ≤ PairBox.phaseEnd δ (k + 1) := by
  set C : ℝ := 2 + ((1 + δ) / ζ + 1) + 1 + 32 * Real.exp β₀ with hC
  have hC0 : 0 < C := by positivity
  have hpow : Tendsto (fun k : ℕ ↦ (1 + δ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by linarith)
  have hlev : Tendsto (PairBox.level δ) atTop atTop := tendsto_nat_ceil_atTop.comp hpow
  have hexp := ((Real.isLittleO_pow_exp_atTop (n := 2)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (c := 1 / (2 * (C + 1))) (by positivity)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (((hlev.comp (tendsto_add_atTop_nat 1)).eventually
    hexp).and (hpow.eventually_ge_atTop (1 / δ)))
  refine ⟨max 1 k₁, le_max_left _ _, fun k hk ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hk₁ k ((le_max_right _ _).trans hk)
  have hstep : PairBox.level δ k + 1 ≤ PairBox.level δ (k + 1) := by
    unfold PairBox.level
    rw [← Nat.ceil_add_one (by positivity), pow_succ]
    rw [div_le_iff₀ hδ] at h2
    exact Nat.ceil_le_ceil (by linarith)
  unfold PairBox.phaseEnd
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, Nat.abs_cast, Real.abs_exp] at h1
  set i := PairBox.level δ k
  set j := PairBox.level δ (k + 1)
  have hj : 1 ≤ j := by omega
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  have h3 : (⌈√(j : ℝ)⌉₊ : ℝ) ≤ (j : ℝ) ^ 2 :=
    (Nat.cast_le.2 (Nat.ceil_le.2 (Real.sqrt_le_self_iff.2 (.inr hj')))).trans hjj
  have h4 : (PairBox.confirmSize ζ δ j : ℝ) ≤ ((1 + δ) / ζ + 1) * (j : ℝ) ^ 2 := by
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [mul_div_right_comm, add_mul, one_mul]
    gcongr
    exact hj'.trans hjj
  have h5 : (Lift.maxSamples β₀ j : ℝ) ≤ 32 * Real.exp β₀ * (j : ℝ) ^ 2 :=
    maxSamples_le_sq hβ₀ hj
  have h6 : Real.exp (i : ℝ) ≤ Real.exp j / 2 := by
    have h8 := Real.exp_le_exp.2 (show (i : ℝ) + 1 ≤ j by exact_mod_cast hstep)
    rw [Real.exp_add] at h8
    nlinarith [Real.exp_pos (i : ℝ), Real.add_one_le_exp (1 : ℝ)]
  have h7 : (C + 1) * (j : ℝ) ^ 2 ≤ Real.exp j / 2 := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    field_simp
  have h8 := Nat.ceil_lt_add_one (Real.exp_pos (i : ℝ)).le
  have h9 := Nat.le_ceil (Real.exp (j : ℝ))
  have h10 : (⌈Real.exp i⌉₊ : ℝ) + (2 * ⌈√(j : ℝ)⌉₊ + PairBox.confirmSize ζ δ j + (j : ℝ) ^ 2 +
      Lift.maxSamples β₀ j) ≤ ⌈Real.exp j⌉₊ := by
    rw [hC] at h7
    linarith
  exact_mod_cast h10

/-- **The boxes for one pair** [INC-P019, proof of Proposition `prop:pair`]: if there is a
logarithmic box on `F`, then `𝔠(P, Q) ≤ 1 / ζ` for every `0 < ζ < 𝒦(P, m(Q))`. -/
lemma sequentialConstant_le_inv {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F)
    (hPQ : P[id] < Q[id]) {ζ : ℝ} (hζ : 0 < ζ)
    (hζK : ENNReal.ofReal ζ < LMLExplore.Bandits.dInf F P Q[id]) :
    sequentialConstant F P Q ≤ (ENNReal.ofReal ζ)⁻¹ := by
  obtain ⟨LP, hLP⟩ := exists_isTypical P
  obtain ⟨LQ, hLQ⟩ := exists_isTypical Q
  have h (δ : ℝ) (hδ : δ ∈ Set.Ioo 0 1) :
      sequentialConstant F P Q ≤ ENNReal.ofReal ((1 + δ) ^ 2 / ζ) := by
    obtain ⟨k₀, hk₀, hlong⟩ := exists_forall_pairBox_phase_long le_rfl hζ hδ.1
    obtain ⟨h1, h2⟩ := pair_box hF hbox hP hQ hPQ hLP hLQ le_rfl hζ hζK hδ hk₀ hlong
    exact (iInf₂_le _ h1).trans h2
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal ((1 + δ) ^ 2 / ζ)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal ζ)⁻¹) := by
    have h1 : Continuous fun δ : ℝ ↦ ENNReal.ofReal ((1 + δ) ^ 2 / ζ) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [add_zero, one_pow, one_div, ENNReal.ofReal_inv_of_pos hζ] at h2
  exact ge_of_tendsto hlim
    (by filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ using h δ hδ)

/-- [INC-P019, Proposition `prop:pair`] Let `F` be a class and `P, Q ∈ F` with `m(P) < m(Q)`. Then
`𝔠(P, Q) ≥ 1 / 𝒦(P, m(Q))`, with equality if there is a logarithmic box on `F`. -/
theorem sequential_constant {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F)
    (hPQ : P[id] < Q[id]) :
    (LMLExplore.Bandits.dInf F P Q[id])⁻¹ ≤ sequentialConstant F P Q ∧
      ((∃ box : Algorithm Unit (Fin 2) ℝ, IsLogarithmicBox F box) →
        sequentialConstant F P Q = (LMLExplore.Bandits.dInf F P Q[id])⁻¹) := by
  have hlow : (LMLExplore.Bandits.dInf F P Q[id])⁻¹ ≤ sequentialConstant F P Q :=
    le_iInf₂ fun _ hbox ↦ (box_lower hF hbox hP hQ hPQ).1.trans liminf_le_limsup
  refine ⟨hlow, fun ⟨box, hbox⟩ ↦ le_antisymm ?_ hlow⟩
  rw [ENNReal.le_inv_iff_le_inv]
  refine ENNReal.le_of_forall_nnreal_lt fun ζ hζ ↦ ?_
  rcases eq_or_ne ζ 0 with rfl | h0
  · simp
  rw [ENNReal.le_inv_iff_le_inv, ← ENNReal.ofReal_coe_nnreal]
  exact sequentialConstant_le_inv hF hbox hP hQ hPQ (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0))
    (by rwa [ENNReal.ofReal_coe_nnreal])

end Incognita.P019
