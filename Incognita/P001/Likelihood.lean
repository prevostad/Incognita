/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGameChecks
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Martingale.OptionalSampling

/-! # P001, `lem:g-like`(a), (b) and `lem:g-compact`(ii): likelihoods and fourth moments

The proofs of the frozen statements:
* `Incognita.Statements.P001.likelihood_martingale` [INC-P001, Lemma `lem:g-like`(a)]: the
  likelihood process `ℓ_h(t) = exp(⟨h, X(t)⟩ - ½ ∑_k h_k² τ_k(t))` is a martingale of mean `1`.
* `Incognita.Statements.P001.likelihood_moment` [INC-P001, Lemma `lem:g-like`(b)]:
  `E_Q[ℓ_h^p] ≤ exp(p(p - 1)|h|² / 2)` for `p ≥ 1`.
* `Incognita.Statements.P001.limitPolicy_fourth_moment` [INC-P001, Lemma `lem:g-compact`(ii)]:
  there is a universal constant `C₄` with `E_Q[(X_k(t) - X_k(u))⁴] ≤ C₄ (t - u)²`.

Instead of Itô's formula, Novikov's criterion and Burkholder–Davis–Gundy (not in Mathlib), the
proofs work directly from the defining martingales `X_k` and `X_k X_j - 1{k = j} τ_k` of
`IsLimitPolicy`:
1. Continuous-time optional sampling on `[0, 1]` via dyadic upper rounding and uniform
   integrability of conditional expectations (`Integrable.uniformIntegrable_condExp`).
2. Iterated hitting times `τ_m` where `|M_s - M_{τ_m}|` reaches `δ` or `|A_s - A_{τ_m}|` reaches
   `δ²`, so every increment is deterministically bounded.
3. Pointwise Taylor bounds on `exp(x - ½(1 ± ε) a)` against `1 + x + ½(1 ± ε/2)(x² - a)` give
   a discrete-time supermartingale and an `L²`-bounded submartingale in `m`, yielding
   `E_Q[exp(M_t - M_u - ½(A_t - A_u)) | 𝓕_u] = 1` as `m → ∞` and `ε → 0`.
4. `likelihood_martingale`, `likelihood_moment` and `limitPolicy_fourth_moment` (via
   `x⁴ / 24 ≤ e^x + e^{-x}`) follow directly.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal unitInterval

namespace Incognita.P001

open Incognita.StochasticBandits.LimitGame

section OptionalSampling

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
  {ℱ : Filtration I mΩ}

/-- Dyadic upper rounding of a stopping time `ρ : Ω → I` gives a stopping time with countable range
converging pointwise to `ρ` from above, yielding continuous-time optional sampling for continuous
martingales on `[0, 1]`. -/
lemma integrable_and_setIntegral_stoppedValue_eq
    {N : I → Ω → ℝ} (hN : Martingale N ℱ Q) (hcont : ∀ ω, Continuous (N · ω))
    {ρ : Ω → I} (hρ : IsStoppingTime ℱ fun ω ↦ (ρ ω : WithTop I)) :
    Integrable (fun ω ↦ N (ρ ω) ω) Q ∧
      ∀ A : Set Ω, MeasurableSet[hρ.measurableSpace] A →
        ∫ ω in A, N (ρ ω) ω ∂Q = ∫ ω in A, N 1 ω ∂Q := by
  have hfl_lt : ∀ (n : ℕ) (x : I), (x : ℝ) < 1 → ⌊(2 : ℝ) ^ n * (x : ℝ)⌋₊ < 2 ^ n := fun n x hx ↦ by
    rw [Nat.floor_lt (mul_nonneg (by positivity) x.property.1)]
    push_cast; nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) n]
  let rUp : ℕ → I → I := fun n x ↦
    if hx : (x : ℝ) < 1 then
      ⟨((⌊(2 : ℝ) ^ n * (x : ℝ)⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by
        refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
        exact_mod_cast Nat.succ_le_of_lt (hfl_lt n x hx)⟩
    else 1
  have hrUp_ge : ∀ n x, x ≤ rUp n x := fun n x ↦ by
    change (x : ℝ) ≤ (rUp n x : ℝ); simp only [rUp]; split_ifs with hx
    · rw [le_div_iff₀ (by positivity), mul_comm]; push_cast; exact (Nat.lt_floor_add_one _).le
    · exact x.property.2
  have hrUp_tendsto : ∀ x : I, Tendsto (fun n ↦ rUp n x) atTop (𝓝 x) := fun x ↦ by
    rw [tendsto_subtype_rng, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (show (2 : ℝ)⁻¹ < 1 by norm_num)
    refine ⟨M, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (show (x : ℝ) ≤ (rUp n x : ℝ) from hrUp_ge n x))]
    have hsub : (rUp n x : ℝ) - (x : ℝ) ≤ (2 : ℝ)⁻¹ ^ n := by
      simp only [rUp]; split_ifs with hx
      · rw [inv_pow, ← one_div, sub_le_iff_le_add', div_le_iff₀ (by positivity)]
        push_cast
        have hfl := Nat.floor_le (mul_nonneg (show 0 ≤ (2 : ℝ) ^ n by positivity) x.property.1)
        have hmul : (1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n = 1 := one_div_mul_cancel (by positivity)
        nlinarith
      · rw [le_antisymm x.property.2 (not_lt.1 hx)]; simp [inv_nonneg]
    exact hsub.trans_lt ((pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans_lt hM)
  have hρn_stop : ∀ n, IsStoppingTime ℱ fun ω ↦ (rUp n (ρ ω) : WithTop I) := fun n r ↦ by
    change MeasurableSet[ℱ r] {ω | (rUp n (ρ ω) : WithTop I) ≤ (r : WithTop I)}
    simp only [WithTop.coe_le_coe]
    by_cases hr1 : (r : ℝ) < 1
    · set k := ⌊(2 : ℝ) ^ n * (r : ℝ)⌋₊
      have hk_le : k ≤ 2 ^ n := (hfl_lt n r hr1).le
      let q : I := ⟨(k : ℝ) / (2 : ℝ) ^ n, ⟨by positivity,
        (div_le_one (by positivity)).2 (by exact_mod_cast hk_le)⟩⟩
      have hqr : q ≤ r := by
        change (k : ℝ) / (2 : ℝ) ^ n ≤ (r : ℝ)
        rw [div_le_iff₀ (by positivity), mul_comm]
        exact Nat.floor_le (mul_nonneg (by positivity) r.property.1)
      have heq : {ω | rUp n (ρ ω) ≤ r} = {ω | (ρ ω : WithTop I) < (q : WithTop I)} := by
        ext ω; simp only [Set.mem_ofPred_eq, WithTop.coe_lt_coe]
        change (rUp n (ρ ω) : ℝ) ≤ (r : ℝ) ↔ (ρ ω : ℝ) < (k : ℝ) / (2 : ℝ) ^ n
        simp only [rUp]; split_ifs with h1
        · rw [div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity), mul_comm (ρ ω : ℝ),
            mul_comm (r : ℝ)]
          refine ⟨fun hle ↦ (Nat.floor_lt (mul_nonneg (by positivity) (ρ ω).property.1)).1
              (Nat.lt_of_succ_le (Nat.le_floor hle)), fun hlt ↦ ?_⟩
          have h1' : ((⌊(2 : ℝ) ^ n * (ρ ω : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ k := by
            exact_mod_cast Nat.succ_le_of_lt
              ((Nat.floor_lt (mul_nonneg (by positivity) (ρ ω).property.1)).2 hlt)
          exact h1'.trans (Nat.floor_le (mul_nonneg (by positivity) r.property.1))
        · rw [le_antisymm (ρ ω).property.2 (not_lt.1 h1)]
          exact ⟨fun hle ↦ absurd hle (not_le.2 hr1), fun hlt ↦ by linarith [q.property.2]⟩
      rw [heq]; exact hρ.measurableSet_lt_le hqr
    · have huniv : {ω | rUp n (ρ ω) ≤ r} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (rUp n (ρ ω)).property.2.trans_eq (le_antisymm r.property.2 (not_lt.1 hr1)).symm
      rw [huniv]; exact @MeasurableSet.univ _ (ℱ r)
  have hcnt : ∀ n, (Set.range fun ω ↦ (rUp n (ρ ω) : WithTop I)).Countable := fun n ↦ by
    refine (Set.countable_range fun k : Fin (2 ^ n + 1) ↦
        ((⟨(k : ℝ) / (2 : ℝ) ^ n, ⟨by positivity, (div_le_one (by positivity)).2
          (by exact_mod_cast Nat.le_of_lt_succ k.isLt)⟩⟩ : I) : WithTop I)).mono ?_
    rintro _ ⟨ω, rfl⟩; simp only [rUp]; split_ifs with h1
    · exact ⟨⟨⌊(2 : ℝ) ^ n * (ρ ω : ℝ)⌋₊ + 1, Nat.succ_lt_succ (hfl_lt n (ρ ω) h1)⟩, rfl⟩
    · exact ⟨⟨2 ^ n, Nat.lt_succ_self _⟩, congrArg WithTop.some (Subtype.ext (by simp))⟩
  have hae : ∀ n, (fun ω ↦ N (rUp n (ρ ω)) ω) =ᵐ[Q]
      Q[N 1 | (hρn_stop n).measurableSpace] := fun n ↦
    hN.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hρn_stop n)
      (fun ω ↦ WithTop.coe_le_coe.2 (rUp n (ρ ω)).property.2) (hcnt n)
  have hui : UniformIntegrable (fun n ω ↦ N (rUp n (ρ ω)) ω) 1 Q :=
    ((hN.integrable 1).uniformIntegrable_condExp fun n ↦
      (hρn_stop n).measurableSpace_le).ae_eq fun n ↦ (hae n).symm
  have htend : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ N (rUp n (ρ ω)) ω) atTop (𝓝 (N (ρ ω) ω)) :=
    Eventually.of_forall fun ω ↦ (hcont ω).continuousAt.tendsto.comp (hrUp_tendsto (ρ ω))
  have hint : Integrable (fun ω ↦ N (ρ ω) ω) Q := hui.integrable_of_ae_tendsto htend
  refine ⟨hint, fun A hA ↦ ?_⟩
  have hL1 : Tendsto (fun n ↦ eLpNorm ((fun ω ↦ N (rUp n (ρ ω)) ω) - (fun ω ↦ N (ρ ω) ω)) 1 Q)
      atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n ↦ hui.aestronglyMeasurable n) (memLp_one_iff_integrable.2 hint) hui.unifIntegrable
      htend
  have hint_tend : Tendsto (fun n ↦ ∫ ω in A, N (rUp n (ρ ω)) ω ∂Q) atTop
      (𝓝 (∫ ω in A, N (ρ ω) ω ∂Q)) :=
    tendsto_integral_of_L1 (fun ω ↦ N (ρ ω) ω) hint.integrableOn.aestronglyMeasurable
      (Eventually.of_forall fun n ↦ (memLp_one_iff_integrable.1 (hui.memLp n)).integrableOn)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1 (fun _ ↦ bot_le) fun n ↦
        lintegral_eNorm_le_eLpNorm_one.trans (eLpNorm_mono_measure _ Measure.restrict_le_self))
  have hconst : ∀ n, ∫ ω in A, N (rUp n (ρ ω)) ω ∂Q = ∫ ω in A, N 1 ω ∂Q := fun n ↦ by
    have hAn := hρ.measurableSpace_mono (hρn_stop n)
      (fun ω ↦ WithTop.coe_le_coe.2 (hrUp_ge n (ρ ω))) A hA
    rw [setIntegral_congr_ae (hρ.measurableSpace_le A hA) ((hae n).mono fun ω hω _ ↦ hω),
      setIntegral_condExp (hρn_stop n).measurableSpace_le (hN.integrable 1) hAn]
  simp_rw [hconst] at hint_tend
  exact tendsto_nhds_unique hint_tend tendsto_const_nhds

/-- Continuous-time optional sampling against a bounded `𝓕_{τ₁}`-measurable test variable for a
continuous martingale on `[0, 1]`. -/
lemma integral_stoppedValue_sub_mul_eq_zero
    {N : I → Ω → ℝ} (hN : Martingale N ℱ Q) (hcont : ∀ ω, Continuous (N · ω))
    {τ₁ τ₂ : Ω → I}
    (hτ₁ : IsStoppingTime ℱ fun ω ↦ (τ₁ ω : WithTop I))
    (hτ₂ : IsStoppingTime ℱ fun ω ↦ (τ₂ ω : WithTop I))
    (hτ₁₂ : ∀ ω, τ₁ ω ≤ τ₂ ω)
    {Z : Ω → ℝ} (hZ : StronglyMeasurable[hτ₁.measurableSpace] Z)
    {C : ℝ} (hC : ∀ ω, |Z ω| ≤ C) :
    ∫ ω, (N (τ₂ ω) ω - N (τ₁ ω) ω) * Z ω ∂Q = 0 := by
  obtain ⟨h₁_int, h₁_eq⟩ := integrable_and_setIntegral_stoppedValue_eq hN hcont hτ₁
  obtain ⟨h₂_int, h₂_eq⟩ := integrable_and_setIntegral_stoppedValue_eq hN hcont hτ₂
  have hdiff_int : Integrable (fun ω ↦ N (τ₂ ω) ω - N (τ₁ ω) ω) Q := h₂_int.sub h₁_int
  have hce0 : Q[(fun ω ↦ N (τ₂ ω) ω - N (τ₁ ω) ω) | hτ₁.measurableSpace] =ᵐ[Q] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hτ₁.measurableSpace_le hdiff_int
      (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_)
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    rw [integral_zero, integral_sub h₂_int.integrableOn h₁_int.integrableOn,
      h₂_eq A (hτ₁.measurableSpace_mono hτ₂ (fun ω ↦ WithTop.coe_le_coe.2 (hτ₁₂ ω)) A hA),
      h₁_eq A hA, sub_self]
  have hzero : Q[Z * (fun ω ↦ N (τ₂ ω) ω - N (τ₁ ω) ω) | hτ₁.measurableSpace] =ᵐ[Q] 0 :=
    (condExp_stronglyMeasurable_mul_of_bound hτ₁.measurableSpace_le hZ hdiff_int C
      (Eventually.of_forall hC)).trans (hce0.mono fun ω hω ↦ by simp [Pi.mul_apply, hω])
  calc ∫ ω, (N (τ₂ ω) ω - N (τ₁ ω) ω) * Z ω ∂Q
      = ∫ ω, (Q[Z * (fun ω ↦ N (τ₂ ω) ω - N (τ₁ ω) ω) | hτ₁.measurableSpace]) ω ∂Q := by
        rw [integral_condExp hτ₁.measurableSpace_le]; simp only [Pi.mul_apply, mul_comm]
    _ = 0 := by rw [integral_congr_ae hzero]; simp

end OptionalSampling

section ExpBounds

/-- Unified second-order Taylor error bound for `exp(x - t a / 2)` when `0 ≤ t ≤ 2`, `|x| ≤ δ`,
`0 ≤ a ≤ δ²` and `δ ≤ 1 / 28`. -/
private lemma abs_exp_sub_quad_approx {t δ x a : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2)
    (hδ1 : δ ≤ 1 / 28) (hx : |x| ≤ δ) (ha0 : 0 ≤ a) (ha : a ≤ δ ^ 2) :
    |Real.exp (x - t * a / 2) - (1 + x + x ^ 2 / 2 - t * a / 2)| ≤ 4 * δ * x ^ 2 + 6 * δ * a := by
  set u := x - t * a / 2
  have hδ0 : 0 ≤ δ := (abs_nonneg x).trans hx
  have hu_abs : |u| ≤ |x| + a := by
    calc |u| ≤ |x| + |t * a / 2| := abs_sub _ _
      _ = |x| + t * a / 2 := by rw [abs_of_nonneg (show 0 ≤ t * a / 2 by positivity)]
      _ ≤ |x| + a := by nlinarith
  have hu1 : |u| ≤ 1 := hu_abs.trans (by nlinarith)
  have htab : |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 := by
    have h := Real.exp_bound hu1 (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) (by norm_num [Nat.factorial]))
  have ha_le_δ : a ≤ δ := by nlinarith
  have ha2_le : a ^ 2 ≤ δ * a := by nlinarith
  have hu3 : |u| ^ 3 ≤ 4 * δ * x ^ 2 + 4 * δ * a := by
    have h1 : |u| ^ 3 ≤ (|x| + a) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hu_abs 3
    have h2 : (|x| + a) ^ 3 ≤ 4 * (|x| ^ 3 + a ^ 3) := by
      have : 0 ≤ (|x| - a) ^ 2 * (|x| + a) := by positivity
      linarith [sq_nonneg (|x| - a)]
    have hx3 : |x| ^ 3 ≤ δ * x ^ 2 := by
      rw [show |x| ^ 3 = |x| * |x| ^ 2 by ring, sq_abs]
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    have ha3 : a ^ 3 ≤ δ * a := by nlinarith
    linarith
  have hrem : |(1 + u + u ^ 2 / 2) - (1 + x + x ^ 2 / 2 - t * a / 2)| ≤ 2 * δ * a := by
    have heq : (1 + u + u ^ 2 / 2) - (1 + x + x ^ 2 / 2 - t * a / 2) =
        -(t * x * a / 2) + t ^ 2 * a ^ 2 / 8 := by simp only [u]; ring
    rw [heq]
    have h1 : |-(t * x * a / 2)| ≤ δ * a := by
      rw [abs_neg, abs_div, abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg ha0,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have : t * |x| ≤ 2 * δ := by nlinarith
      nlinarith
    have h2 : |t ^ 2 * a ^ 2 / 8| ≤ δ * a := by
      rw [abs_of_nonneg (by positivity)]
      have : t ^ 2 ≤ 4 := by nlinarith
      nlinarith
    exact (abs_add_le _ _).trans (by linarith)
  calc |Real.exp u - (1 + x + x ^ 2 / 2 - t * a / 2)|
      ≤ |Real.exp u - (1 + u + u ^ 2 / 2)| +
          |(1 + u + u ^ 2 / 2) - (1 + x + x ^ 2 / 2 - t * a / 2)| := abs_sub_le _ _ _
    _ ≤ 4 * δ * x ^ 2 + 6 * δ * a := by linarith

/-- Pointwise supermartingale bound for the tilted increment: when `|x| ≤ δ`, `0 ≤ a ≤ δ²` and
`28 δ ≤ ε` with `0 < ε < 1`, `exp(x - ½(1 + ε) a) ≤ 1 + x + ½(1 + ε/2)(x² - a)`. -/
lemma exp_sub_le_quad {ε δ x a : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hδε : 28 * δ ≤ ε) (hx : |x| ≤ δ) (ha0 : 0 ≤ a) (ha : a ≤ δ ^ 2) :
    Real.exp (x - (1 + ε) * a / 2) ≤ 1 + x + (1 + ε / 2) * (x ^ 2 - a) / 2 := by
  have h := (abs_le.1 (abs_exp_sub_quad_approx (t := 1 + ε) (by linarith) (by linarith)
    (by linarith) hx ha0 ha)).2
  nlinarith [sq_nonneg x]

/-- Pointwise submartingale bound for the tilted increment: when `|x| ≤ δ`, `0 ≤ a ≤ δ²` and
`28 δ ≤ ε` with `0 < ε < 1`, `1 + x + ½(1 - ε/2)(x² - a) ≤ exp(x - ½(1 - ε) a)`. -/
lemma quad_le_exp_sub {ε δ x a : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hδε : 28 * δ ≤ ε) (hx : |x| ≤ δ) (ha0 : 0 ≤ a) (ha : a ≤ δ ^ 2) :
    1 + x + (1 - ε / 2) * (x ^ 2 - a) / 2 ≤ Real.exp (x - (1 - ε) * a / 2) := by
  have h := (abs_le.1 (abs_exp_sub_quad_approx (t := 1 - ε) (by linarith) (by linarith)
    (by linarith) hx ha0 ha)).1
  nlinarith [sq_nonneg x]

end ExpBounds

section HittingTimes

variable {α : Type*} [Fintype α]

/-- The canonical coordinate process `(t, ω) ↦ (X(t), τ(t))` is strongly progressive for
`filtration α`. -/
private lemma isStronglyProgressive_coord :
    IsStronglyProgressive (filtration α) (fun t (ω : Omega α) ↦ (ω.1 t, ω.2 t)) :=
  (Filtration.stronglyAdapted_natural
    (fun t ↦ (measurable_coord α t).stronglyMeasurable)).isStronglyProgressive_of_continuous
    fun ω ↦ ω.1.continuous.prodMk ω.2.continuous

/-- One step of the iterated `δ`-hitting-time construction: from a stopping time `τ ≤ t`, advance
to the first time `τ' ∈ [τ, t]` where either `|M_s - M_τ| ≥ δ` or `|A_s - A_τ| ≥ δ²` (or `t`). -/
lemma exists_next_stoppingTime (h : α → ℝ) (t : I) {δ : ℝ} (hδ : 0 < δ)
    {τ : Omega α → I} (hτ : IsStoppingTime (filtration α) fun ω ↦ (τ ω : WithTop I))
    (hτt : ∀ ω, τ ω ≤ t) :
    ∃ τ' : Omega α → I,
      IsStoppingTime (filtration α) (fun ω ↦ (τ' ω : WithTop I)) ∧
      (∀ ω, τ ω ≤ τ' ω ∧ τ' ω ≤ t) ∧
      (∀ ω : Omega α, |∑ k, h k * (ω.1 (τ' ω) k - ω.1 (τ ω) k)| ≤ δ ∧
        |∑ k, h k ^ 2 * (ω.2 (τ' ω) k - ω.2 (τ ω) k)| ≤ δ ^ 2) ∧
      (∀ ω : Omega α, τ' ω < t →
        δ ≤ |∑ k, h k * (ω.1 (τ' ω) k - ω.1 (τ ω) k)| ∨
        δ ^ 2 ≤ |∑ k, h k ^ 2 * (ω.2 (τ' ω) k - ω.2 (τ ω) k)|) := by
  let dM : I → I → Omega α → ℝ := fun s₁ s₂ ω ↦ |∑ k, h k * (ω.1 s₂ k - ω.1 s₁ k)|
  let dA : I → I → Omega α → ℝ := fun s₁ s₂ ω ↦ |∑ k, h k ^ 2 * (ω.2 s₂ k - ω.2 s₁ k)|
  have hcM : ∀ s₁ ω, Continuous (fun s : I ↦ dM s₁ s ω) := fun s₁ ω ↦ by unfold dM; fun_prop
  have hcA : ∀ s₁ ω, Continuous (fun s : I ↦ dA s₁ s ω) := fun s₁ ω ↦ by unfold dA; fun_prop
  let S : Omega α → Set I := fun ω ↦
    {s : I | τ ω ≤ s ∧ s ≤ t ∧ (s = t ∨ δ ≤ dM (τ ω) s ω ∨ δ ^ 2 ≤ dA (τ ω) s ω)}
  have hS_closed : ∀ ω, IsClosed (S ω) := fun ω ↦ by
    have : S ω = {s : I | τ ω ≤ s} ∩ ({s : I | s ≤ t} ∩
        ({s : I | s = t} ∪ ({s : I | δ ≤ dM (τ ω) s ω} ∪ {s : I | δ ^ 2 ≤ dA (τ ω) s ω}))) := by
      ext s; simp [S]
    rw [this]
    exact isClosed_Ici.inter (isClosed_Iic.inter (isClosed_singleton.union
      ((isClosed_le continuous_const (hcM (τ ω) ω)).union
        (isClosed_le continuous_const (hcA (τ ω) ω)))))
  have hS_ne : ∀ ω, (S ω).Nonempty := fun ω ↦ ⟨t, hτt ω, le_rfl, Or.inl rfl⟩
  have hS_img_closed : ∀ ω, IsClosed ((Subtype.val : I → ℝ) '' S ω) := fun ω ↦
    ((hS_closed ω).isCompact.image continuous_subtypeVal).isClosed
  have hS_img_bdd : ∀ ω, BddBelow ((Subtype.val : I → ℝ) '' S ω) := fun ω ↦
    ⟨0, by rintro _ ⟨s, _, rfl⟩; exact s.property.1⟩
  let τ' : Omega α → I := fun ω ↦
    ⟨sInf ((Subtype.val : I → ℝ) '' S ω), by
      rcases (hS_img_closed ω).csInf_mem ((hS_ne ω).image _) (hS_img_bdd ω) with ⟨s, _, hs⟩
      rw [← hs]; exact s.property⟩
  have hτ'_mem : ∀ ω, τ' ω ∈ S ω := fun ω ↦ by
    rcases (hS_img_closed ω).csInf_mem ((hS_ne ω).image _) (hS_img_bdd ω) with ⟨s, hs, hval⟩
    rwa [show τ' ω = s from Subtype.ext hval.symm]
  have hτ'_le : ∀ ω s, s ∈ S ω → τ' ω ≤ s := fun ω s hs ↦ csInf_le (hS_img_bdd ω) ⟨s, hs, rfl⟩
  have hbounds : ∀ ω, τ ω ≤ τ' ω ∧ τ' ω ≤ t := fun ω ↦ ⟨(hτ'_mem ω).1, (hτ'_mem ω).2.1⟩
  have hhit : ∀ ω, τ' ω < t → δ ≤ dM (τ ω) (τ' ω) ω ∨ δ ^ 2 ≤ dA (τ ω) (τ' ω) ω := fun ω hlt ↦
    (hτ'_mem ω).2.2.elim (fun heq ↦ absurd heq hlt.ne) id
  have hinc : ∀ ω, dM (τ ω) (τ' ω) ω ≤ δ ∧ dA (τ ω) (τ' ω) ω ≤ δ ^ 2 := fun ω ↦ by
    by_cases heq : τ ω = τ' ω
    · rw [heq]; simp [dM, dA, hδ.le]
    · have hlt : (τ ω : ℝ) < (τ' ω : ℝ) :=
        lt_of_le_of_ne (hbounds ω).1 (fun h ↦ heq (Subtype.ext h))
      have hle_of_open : ∀ {f : I → ℝ} {c : ℝ}, Continuous f →
          (∀ s, τ ω ≤ s → s < τ' ω → f s < c) → f (τ' ω) ≤ c := fun {f c} hf hlt_s ↦ by
        by_contra hgt; push Not at hgt
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hf) (τ' ω) hgt
        set η := min (ε / 2) (((τ' ω : ℝ) - τ ω) / 2)
        have hη0 : 0 < η := lt_min (by positivity) (by linarith)
        have hηr : η ≤ ((τ' ω : ℝ) - τ ω) / 2 := min_le_right _ _
        let s : I :=
          ⟨(τ' ω : ℝ) - η, ⟨by linarith [(τ ω).property.1], by linarith [(τ' ω).property.2]⟩⟩
        have hs_dist : dist s (τ' ω) < ε := by
          rw [Subtype.dist_eq, Real.dist_eq, show (s : ℝ) - (τ' ω : ℝ) = -η by simp [s],
            abs_neg, abs_of_pos hη0]
          linarith [min_le_left (ε / 2) (((τ' ω : ℝ) - τ ω) / 2)]
        exact (hlt_s s (by change (τ ω : ℝ) ≤ (s : ℝ); simp [s]; linarith)
          (by change (s : ℝ) < (τ' ω : ℝ); simp [s]; linarith)).not_ge (hball hs_dist).le
      have hnot : ∀ s, τ ω ≤ s → s < τ' ω →
          dM (τ ω) s ω < δ ∧ dA (τ ω) s ω < δ ^ 2 := fun s hs1 hs2 ↦ by
        have hns : s ∉ S ω := fun hm ↦ hs2.not_ge (hτ'_le ω s hm)
        simp only [S, Set.mem_ofPred_eq, hs1, hs2.le.trans (hbounds ω).2,
          (hs2.trans_le (hbounds ω).2).ne, false_or, true_and, not_or, not_le] at hns
        exact hns
      exact ⟨hle_of_open (hcM (τ ω) ω) fun s h1 h2 ↦ (hnot s h1 h2).1,
        hle_of_open (hcA (τ ω) ω) fun s h1 h2 ↦ (hnot s h1 h2).2⟩
  have hstop : IsStoppingTime (filtration α) fun ω ↦ (τ' ω : WithTop I) := fun r ↦ by
    change MeasurableSet[filtration α r] {ω | (τ' ω : WithTop I) ≤ (r : WithTop I)}
    simp only [WithTop.coe_le_coe]
    by_cases htr : t ≤ r
    · have : {ω | τ' ω ≤ r} = Set.univ := by ext ω; simp [(hbounds ω).2.trans htr]
      rw [this]; exact @MeasurableSet.univ _ (filtration α r)
    · have hrt : r < t := not_le.1 htr
      let D : ℕ → I := TopologicalSpace.denseSeq I
      let g : I → Omega α → ℝ := fun s ω ↦
        max (dM (min (τ ω) r) s ω / δ) (dA (min (τ ω) r) s ω / δ ^ 2)
      have heq : {ω | τ' ω ≤ r} = {ω | (τ ω : WithTop I) ≤ (r : WithTop I)} ∩
          ⋂ m : ℕ, ⋃ n : ℕ,
            {ω | 1 - 1 / ((m : ℝ) + 1) < g (max (min (τ ω) r) (min (D n) r)) ω} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, WithTop.coe_le_coe, Set.mem_iInter,
          Set.mem_iUnion]
        constructor
        · intro hle
          have hτr : τ ω ≤ r := (hbounds ω).1.trans hle
          refine ⟨hτr, fun m ↦ ?_⟩
          have h1 : 1 ≤ g (τ' ω) ω := by
            simp only [g, min_eq_left hτr, le_max_iff, one_le_div hδ, one_le_div (sq_pos_of_pos hδ)]
            exact hhit ω (hle.trans_lt hrt)
          have hlt : 1 - 1 / ((m : ℝ) + 1) < g (max (min (τ ω) r) (min (τ' ω) r)) ω := by
            rw [min_eq_left hτr, min_eq_left hle, max_eq_right (hbounds ω).1]
            have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
            linarith
          have hcont_g : Continuous fun s : I ↦ g (max (min (τ ω) r) (min s r)) ω := by
            have h1 : Continuous fun s : I ↦ max (min (τ ω) r) (min s r) :=
              continuous_const.max (continuous_id.min continuous_const)
            exact (((hcM (min (τ ω) r) ω).comp h1).div_const _).max
              (((hcA (min (τ ω) r) ω).comp h1).div_const _)
          exact (TopologicalSpace.denseRange_denseSeq I).exists_mem_open
            (isOpen_lt continuous_const hcont_g) ⟨τ' ω, hlt⟩
        · rintro ⟨hτr, hmn⟩
          have hcont_g : Continuous fun s : I ↦ g s ω :=
            ((hcM (min (τ ω) r) ω).div_const _).max ((hcA (min (τ ω) r) ω).div_const _)
          obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨τ ω, le_rfl, hτr⟩
            hcont_g.continuousOn
          have hge1 : 1 ≤ g s₀ ω := by
            refine le_of_tendsto
              (show Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 1)) atTop (𝓝 1) by
                simpa using tendsto_const_nhds.sub
                  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
              (Eventually.of_forall fun m ↦ ?_)
            obtain ⟨n, hn⟩ := hmn m
            exact hn.le.trans (hmax (by
              rw [min_eq_left hτr]; exact ⟨le_max_left _ _, max_le hτr (min_le_right _ _)⟩))
          simp only [g, min_eq_left hτr, le_max_iff, one_le_div hδ,
            one_le_div (sq_pos_of_pos hδ)] at hge1
          exact (hτ'_le ω s₀ ⟨hs₀.1, hs₀.2.trans hrt.le, Or.inr hge1⟩).trans hs₀.2
      rw [heq]
      refine (hτ r).inter (MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun n ↦ ?_)
      have hmin_meas : Measurable[filtration α r] fun ω ↦ min (τ ω) r := by
        convert ((hτ.min_const r).measurable_of_le (fun _ ↦ min_le_right _ _)).untopA using 1
        ext ω; rw [← WithTop.coe_min]; rfl
      have heval : ∀ {S' : Omega α → I}, Measurable[filtration α r] S' → (∀ ω, S' ω ≤ r) →
          Measurable[filtration α r] fun ω : Omega α ↦ (ω.1 (S' ω), ω.2 (S' ω)) := fun hS' hle ↦
        (isStronglyProgressive_coord r).measurable.comp
          ((hS'.subtype_mk (p := (· ≤ r)) (h := hle)).prodMk measurable_id)
      have hev1 := heval hmin_meas fun _ ↦ min_le_right _ _
      have hev2 := heval (S' := fun ω ↦ max (min (τ ω) r) (min (D n) r))
        (hmin_meas.max measurable_const) fun _ ↦ max_le (min_le_right _ _) (min_le_right _ _)
      have hM_meas : Measurable[filtration α r] fun ω ↦
          |∑ k, h k * (ω.1 (max (min (τ ω) r) (min (D n) r)) k - ω.1 (min (τ ω) r) k)| / δ :=
        (continuous_abs.measurable.comp (Finset.measurable_sum _ fun k _ ↦
          measurable_const.mul (((measurable_pi_apply k).comp hev2.fst).sub
            ((measurable_pi_apply k).comp hev1.fst)))).div_const _
      have hA_meas : Measurable[filtration α r] fun ω ↦
          |∑ k, h k ^ 2 * (ω.2 (max (min (τ ω) r) (min (D n) r)) k - ω.2 (min (τ ω) r) k)| /
            δ ^ 2 :=
        (continuous_abs.measurable.comp (Finset.measurable_sum _ fun k _ ↦
          measurable_const.mul (((measurable_pi_apply k).comp hev2.snd).sub
            ((measurable_pi_apply k).comp hev1.snd)))).div_const _
      exact (hM_meas.max hA_meas) measurableSet_Ioi
  exact ⟨τ', hstop, hbounds, hinc, hhit⟩

end HittingTimes

section ExponentialMartingale

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For a limit policy `Q` and `h : α → ℝ`, `M_t = ∑_k h_k X_k(t)` and
`M_t² - A_t = (∑_k h_k X_k(t))² - ∑_k h_k² τ_k(t)` are martingales for `filtration α`. -/
lemma martingale_linear_and_sq_sub {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q) (h : α → ℝ) :
    Martingale (fun t (ω : Omega α) ↦ ∑ k, h k * ω.1 t k) (filtration α) Q ∧
    Martingale (fun t (ω : Omega α) ↦
      (∑ k, h k * ω.1 t k) ^ 2 - ∑ k, h k ^ 2 * ω.2 t k) (filtration α) Q := by
  have hsum : ∀ (s : Finset α) (f : α → I → Omega α → ℝ),
      (∀ i ∈ s, Martingale (f i) (filtration α) Q) →
      Martingale (fun t ω ↦ ∑ i ∈ s, f i t ω) (filtration α) Q := fun s f hf ↦ by
    induction s using Finset.induction_on with
    | empty =>
      convert martingale_zero ℝ (filtration α) Q using 1
      ext t ω; simp
    | insert a s ha ih =>
      convert (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) using 1
      ext t ω; simp [Finset.sum_insert ha]
  constructor
  · exact hsum Finset.univ (fun k t ω ↦ h k * ω.1 t k) fun k _ ↦ by
      convert (hQ.martingale k).smul (h k) using 1
  · have heq : (fun t (ω : Omega α) ↦ (∑ k, h k * ω.1 t k) ^ 2 - ∑ k, h k ^ 2 * ω.2 t k) =
        fun t ω ↦ ∑ k, ∑ j, (h k * h j) *
          (ω.1 t k * ω.1 t j - if k = j then ω.2 t k else 0) := by
      ext t ω
      simp only [sq, Finset.sum_mul, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      · exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_ite, Finset.sum_ite_eq]
    rw [heq]
    exact hsum Finset.univ _ fun k _ ↦ hsum Finset.univ _ fun j _ ↦ by
      convert (hQ.martingale_mul k j).smul (h k * h j) using 1

omit [DecidableEq α] in
/-- Iterating `exists_next_stoppingTime` produces a nondecreasing sequence of stopping times from
`u` to `t` with increments of `M` bounded by `δ`, increments of `A` bounded by `δ²`, and reaching
`t` in finitely many steps for every path `ω`. -/
lemma exists_hittingTime_seq (h : α → ℝ) {u t : I} (hut : u ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ τ : ℕ → Omega α → I,
      τ 0 = (fun _ ↦ u) ∧
      (∀ m, IsStoppingTime (filtration α) fun ω ↦ (τ m ω : WithTop I)) ∧
      (∀ m ω, u ≤ τ m ω ∧ τ m ω ≤ τ (m + 1) ω ∧ τ (m + 1) ω ≤ t) ∧
      (∀ m (ω : Omega α),
        |∑ k, h k * (ω.1 (τ (m + 1) ω) k - ω.1 (τ m ω) k)| ≤ δ ∧
        |∑ k, h k ^ 2 * (ω.2 (τ (m + 1) ω) k - ω.2 (τ m ω) k)| ≤ δ ^ 2) ∧
      (∀ ω, ∃ m, τ m ω = t) := by
  let P : (Omega α → I) → Prop := fun ρ ↦
    IsStoppingTime (filtration α) (fun ω ↦ (ρ ω : WithTop I)) ∧ ∀ ω, u ≤ ρ ω ∧ ρ ω ≤ t
  have hstep : ∀ ρ : Subtype P, ∃ ρ' : Subtype P,
      (∀ ω, ρ.val ω ≤ ρ'.val ω) ∧
      (∀ ω : Omega α, |∑ k, h k * (ω.1 (ρ'.val ω) k - ω.1 (ρ.val ω) k)| ≤ δ ∧
        |∑ k, h k ^ 2 * (ω.2 (ρ'.val ω) k - ω.2 (ρ.val ω) k)| ≤ δ ^ 2) ∧
      (∀ ω : Omega α, ρ'.val ω < t →
        δ ≤ |∑ k, h k * (ω.1 (ρ'.val ω) k - ω.1 (ρ.val ω) k)| ∨
        δ ^ 2 ≤ |∑ k, h k ^ 2 * (ω.2 (ρ'.val ω) k - ω.2 (ρ.val ω) k)|) := fun ρ ↦ by
    obtain ⟨τ', hstop', hbd', hinc', hhit'⟩ :=
      exists_next_stoppingTime h t hδ ρ.property.1 (fun ω ↦ (ρ.property.2 ω).2)
    exact ⟨⟨τ', hstop', fun ω ↦ ⟨(ρ.property.2 ω).1.trans (hbd' ω).1, (hbd' ω).2⟩⟩,
      fun ω ↦ (hbd' ω).1, hinc', hhit'⟩
  choose next hnext_le hnext_inc hnext_hit using hstep
  let seq : ℕ → Subtype P := fun m ↦
    Nat.rec ⟨fun _ ↦ u, isStoppingTime_const _ _, fun _ ↦ ⟨le_rfl, hut⟩⟩ (fun _ cur ↦ next cur) m
  refine ⟨fun m ↦ (seq m).val, rfl, fun m ↦ (seq m).property.1,
    fun m ω ↦ ⟨((seq m).property.2 ω).1, hnext_le (seq m) ω, ((seq (m + 1)).property.2 ω).2⟩,
    fun m ω ↦ hnext_inc (seq m) ω, fun ω ↦ ?_⟩
  by_contra hlt_all; push Not at hlt_all
  have hlt : ∀ m, (seq m).val ω < t := fun m ↦ lt_of_le_of_ne ((seq m).property.2 ω).2 (hlt_all m)
  have hbdd : BddAbove (Set.range fun m ↦ ((seq m).val ω : ℝ)) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact ((seq m).val ω).property.2⟩
  let L : I := ⟨⨆ m, ((seq m).val ω : ℝ),
    ⟨((seq 0).val ω).property.1.trans (le_ciSup hbdd 0),
      ciSup_le fun m ↦ ((seq m).val ω).property.2⟩⟩
  have htend : Tendsto (fun m ↦ (seq m).val ω) atTop (𝓝 L) :=
    tendsto_subtype_rng.2 (tendsto_atTop_ciSup
      (monotone_nat_of_le_succ fun m ↦ hnext_le (seq m) ω) hbdd)
  have hdiff_tend : ∀ {f : I → ℝ}, Continuous f →
      Tendsto (fun m ↦ |f ((seq (m + 1)).val ω) - f ((seq m).val ω)|) atTop (𝓝 0) := fun hf ↦ by
    have hsub := ((hf.continuousAt.tendsto.comp (htend.comp (tendsto_add_atTop_nat 1))).sub
      (hf.continuousAt.tendsto.comp htend)).abs
    simp only [sub_self, abs_zero] at hsub
    exact hsub
  obtain ⟨m₁, hm₁⟩ := Metric.tendsto_atTop.1
    (hdiff_tend (f := fun s : I ↦ ∑ k, h k * ω.1 s k) (by fun_prop)) δ hδ
  obtain ⟨m₂, hm₂⟩ := Metric.tendsto_atTop.1
    (hdiff_tend (f := fun s : I ↦ ∑ k, h k ^ 2 * ω.2 s k) (by fun_prop)) (δ ^ 2) (sq_pos_of_pos hδ)
  let m := max m₁ m₂
  have h1 := hm₁ m (le_max_left _ _); have h2 := hm₂ m (le_max_right _ _)
  simp only [Real.dist_eq, sub_zero, abs_abs, ← Finset.sum_sub_distrib, ← mul_sub] at h1 h2
  rcases hnext_hit (seq m) ω (hlt (m + 1)) with hM_ge | hA_ge
  · exact (not_le.2 h1) hM_ge
  · exact (not_le.2 h2) hA_ge

/-- For a limit policy `Q`, `h : α → ℝ`, `u ≤ t`, truncated `𝓕_u`-event `B = E ∩ {|M_u| ≤ R}`,
and `ε ∈ (0, 1)`, the supermartingale upper bound and `L²`-bounded submartingale lower bound at
tolerance `ε`. -/
lemma lintegral_exp_increment_eps_bounds {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) {u t : I} (hut : u ≤ t) {E : Set (Omega α)}
    (hE : MeasurableSet[filtration α u] E) (R : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let M : I → Omega α → ℝ := fun s ω ↦ ∑ k, h k * ω.1 s k
    let A : I → Omega α → ℝ := fun s ω ↦ ∑ k, h k ^ 2 * ω.2 s k
    let B : Set (Omega α) := E ∩ {ω | |M u ω| ≤ R}
    (∫⁻ ω in B, ENNReal.ofReal
        (Real.exp ((M t ω - M u ω) - (1 + ε) * (A t ω - A u ω) / 2)) ∂Q ≤ Q B) ∧
    (Q B ≤ ENNReal.ofReal (Real.exp (ε * (∑ k, h k ^ 2) / 2)) *
      ∫⁻ ω in B, ENNReal.ofReal
        (Real.exp ((M t ω - M u ω) - (A t ω - A u ω) / 2)) ∂Q) := by
  intro M A B
  have := hQ.isProbabilityMeasure
  obtain ⟨hM_mart, hMA_mart⟩ := martingale_linear_and_sq_sub hQ h
  have hM_cont : ∀ ω, Continuous (M · ω) := fun ω ↦ by unfold M; fun_prop
  have hA_cont : ∀ ω, Continuous (A · ω) := fun ω ↦ by unfold A; fun_prop
  have hMA_cont : ∀ ω, Continuous (fun s ↦ M s ω ^ 2 - A s ω) := fun ω ↦
    ((hM_cont ω).pow 2).sub (hA_cont ω)
  have hMu_meas : Measurable[filtration α u] (M u) :=
    (stronglyMeasurable_comp_coord (g := fun p : (α → ℝ) × (α → ℝ) ↦ ∑ k, h k * p.1 k)
      (by fun_prop) u).measurable
  have hAu_meas : Measurable[filtration α u] (A u) :=
    (stronglyMeasurable_comp_coord (g := fun p : (α → ℝ) × (α → ℝ) ↦ ∑ k, h k ^ 2 * p.2 k)
      (by fun_prop) u).measurable
  have hB_u : MeasurableSet[filtration α u] B :=
    hE.inter ((continuous_abs.measurable.comp hMu_meas) measurableSet_Iic)
  have hB_meas : MeasurableSet B := (filtration α).le u B hB_u
  set H₂ : ℝ := ∑ k, h k ^ 2
  have hA_mono : ∀ᵐ ω ∂Q, ∀ s₁ s₂ : I, s₁ ≤ s₂ → 0 ≤ A s₂ ω - A s₁ ω ∧ A s₂ ω - A s₁ ω ≤ H₂ := by
    filter_upwards [hQ.ae_mem] with ω hω s₁ s₂ hs
    have hdiff : A s₂ ω - A s₁ ω = ∑ k, h k ^ 2 * (ω.2 s₂ k - ω.2 s₁ k) := by
      simp [A, mul_sub, Finset.sum_sub_distrib]
    rw [hdiff]
    refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hω.2.1 k hs)), ?_⟩
    calc ∑ k, h k ^ 2 * (ω.2 s₂ k - ω.2 s₁ k) ≤ ∑ k, h k ^ 2 * 1 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (by
            linarith [(mem_Icc_of_mem_allocations α hω.2 s₁ k).1,
              (mem_Icc_of_mem_allocations α hω.2 s₂ k).2]) (sq_nonneg _)
      _ = H₂ := by simp [H₂]
  set δ : ℝ := min (ε / 28) (1 / 112)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : 28 * δ ≤ ε := by linarith [min_le_left (ε / 28) (1 / 112)]
  have hδ2 : 28 * (2 * δ) ≤ 1 / 2 := by linarith [min_le_right (ε / 28) (1 / 112)]
  obtain ⟨τ, hτ0, hτ_stop, hτ_bd, hτ_inc, hτ_hit⟩ := exists_hittingTime_seq h hut hδ0
  have hinc_MA : ∀ m ω, |M (τ (m + 1) ω) ω - M (τ m ω) ω| ≤ δ ∧
      |A (τ (m + 1) ω) ω - A (τ m ω) ω| ≤ δ ^ 2 := fun m ω ↦
    ⟨by simpa [M, mul_sub, Finset.sum_sub_distrib] using (hτ_inc m ω).1,
      by simpa [A, mul_sub, Finset.sum_sub_distrib] using (hτ_inc m ω).2⟩
  have hτ_le_sum : ∀ m ω, |M (τ m ω) ω - M u ω| ≤ (m : ℝ) * δ ∧
      |A (τ m ω) ω - A u ω| ≤ (m : ℝ) * δ ^ 2 := fun m ω ↦ by
    induction m with
    | zero => simp [hτ0]
    | succ m ih =>
      push_cast
      exact ⟨(abs_sub_le (M (τ (m + 1) ω) ω) (M (τ m ω) ω) (M u ω)).trans
          (by linarith [(hinc_MA m ω).1, ih.1]),
        (abs_sub_le (A (τ (m + 1) ω) ω) (A (τ m ω) ω) (A u ω)).trans
          (by linarith [(hinc_MA m ω).2, ih.2])⟩
  have hcoord_m : ∀ m, Measurable[(hτ_stop m).measurableSpace]
      fun ω : Omega α ↦ (ω.1 (τ m ω), ω.2 (τ m ω)) := fun m ↦
    measurable_stoppedValue isStronglyProgressive_coord (hτ_stop m)
  have hMm_meas : ∀ m, Measurable[(hτ_stop m).measurableSpace] fun ω ↦ M (τ m ω) ω := fun m ↦
    (Continuous.measurable (by fun_prop : Continuous fun p : (α → ℝ) × (α → ℝ) ↦
      ∑ k, h k * p.1 k)).comp (hcoord_m m)
  have hAm_meas : ∀ m, Measurable[(hτ_stop m).measurableSpace] fun ω ↦ A (τ m ω) ω := fun m ↦
    (Continuous.measurable (by fun_prop : Continuous fun p : (α → ℝ) × (α → ℝ) ↦
      ∑ k, h k ^ 2 * p.2 k)).comp (hcoord_m m)
  let Zf : ℝ → ℝ → ℕ → Omega α → ℝ := fun c₁ c₂ m ω ↦
    Real.exp (c₁ * (M (τ m ω) ω - M u ω) - c₂ * (A (τ m ω) ω - A u ω))
  have hZ_props : ∀ (m : ℕ) (c₁ c₂ : ℝ),
      StronglyMeasurable[(hτ_stop m).measurableSpace] (B.indicator (Zf c₁ c₂ m)) ∧
      (∃ C, ∀ ω, |B.indicator (Zf c₁ c₂ m) ω| ≤ C) ∧ IntegrableOn (Zf c₁ c₂ m) B Q := by
    intro m c₁ c₂
    have hle_u := (hτ_stop m).le_measurableSpace_of_const_le
      fun ω ↦ WithTop.coe_le_coe.2 (hτ_bd m ω).1
    have hf_m : Measurable[(hτ_stop m).measurableSpace] (Zf c₁ c₂ m) :=
      Real.continuous_exp.measurable.comp
        ((measurable_const.mul ((hMm_meas m).sub (hMu_meas.mono hle_u le_rfl))).sub
          (measurable_const.mul ((hAm_meas m).sub (hAu_meas.mono hle_u le_rfl))))
    have hCf : ∀ ω, |Zf c₁ c₂ m ω| ≤ Real.exp (|c₁| * ((m : ℝ) * δ) + |c₂| * ((m : ℝ) * δ ^ 2)) :=
      fun ω ↦ by
        rw [abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.2 ?_
        calc c₁ * (M (τ m ω) ω - M u ω) - c₂ * (A (τ m ω) ω - A u ω)
            ≤ |c₁| * |M (τ m ω) ω - M u ω| + |c₂| * |A (τ m ω) ω - A u ω| := by
              rw [← abs_mul, ← abs_mul]
              linarith [le_abs_self (c₁ * (M (τ m ω) ω - M u ω)),
                neg_le_abs (c₂ * (A (τ m ω) ω - A u ω))]
          _ ≤ |c₁| * ((m : ℝ) * δ) + |c₂| * ((m : ℝ) * δ ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left (hτ_le_sum m ω).1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (hτ_le_sum m ω).2 (abs_nonneg _))
    exact ⟨hf_m.stronglyMeasurable.indicator (hle_u B hB_u),
      ⟨Real.exp (|c₁| * ((m : ℝ) * δ) + |c₂| * ((m : ℝ) * δ ^ 2)), fun ω ↦ by
        by_cases hω : ω ∈ B <;> simp [hω, hCf ω, (Real.exp_pos _).le]⟩,
      Integrable.of_bound
        ((hf_m.mono (hτ_stop m).measurableSpace_le le_rfl).aestronglyMeasurable.restrict)
        (Real.exp (|c₁| * ((m : ℝ) * δ) + |c₂| * ((m : ℝ) * δ ^ 2)))
        (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hCf ω)⟩
  have hquad_eq : ∀ (m : ℕ) (c₁ c₂ a₁ a₂ : ℝ),
      let g : Omega α → ℝ := fun ω ↦ B.indicator (Zf c₁ c₂ m) ω +
        a₁ * ((M (τ (m + 1) ω) ω - M (τ m ω) ω) * B.indicator (Zf c₁ c₂ m) ω) +
        a₂ * (((M (τ (m + 1) ω) ω - M (τ m ω) ω) ^ 2 -
          (A (τ (m + 1) ω) ω - A (τ m ω) ω)) * B.indicator (Zf c₁ c₂ m) ω)
      Integrable g Q ∧ ∫ ω, g ω ∂Q = ∫ ω in B, Zf c₁ c₂ m ω ∂Q := by
    intro m c₁ c₂ a₁ a₂ g
    obtain ⟨hZ, ⟨CZ, hCZ⟩, hfi⟩ := hZ_props m c₁ c₂
    have h1 := integral_stoppedValue_sub_mul_eq_zero hM_mart hM_cont (hτ_stop m) (hτ_stop (m + 1))
      (fun ω ↦ (hτ_bd m ω).2.1) hZ hCZ
    have h2 := integral_stoppedValue_sub_mul_eq_zero hMA_mart hMA_cont (hτ_stop m) (hτ_stop (m + 1))
      (fun ω ↦ (hτ_bd m ω).2.1) hZ hCZ
    have hZM_bdd : ∀ ω, |2 * M (τ m ω) ω * B.indicator (Zf c₁ c₂ m) ω| ≤
        2 * (max R 0 + (m : ℝ) * δ) * max CZ 0 := fun ω ↦ by
      by_cases hω : ω ∈ B
      · have hMm : |M (τ m ω) ω| ≤ max R 0 + (m : ℝ) * δ := by
          have := abs_sub_le (M (τ m ω) ω) (M u ω) 0; simp only [sub_zero] at this
          linarith [hω.2.trans (le_max_left R 0), (hτ_le_sum m ω).1]
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul (by linarith) ((hCZ ω).trans (le_max_left _ _))
          (abs_nonneg _) (by positivity)
      · simp only [Set.indicator_of_notMem hω, mul_zero, abs_zero]; positivity
    have h3 := integral_stoppedValue_sub_mul_eq_zero hM_mart hM_cont (hτ_stop m) (hτ_stop (m + 1))
      (fun ω ↦ (hτ_bd m ω).2.1)
      ((stronglyMeasurable_const.mul (hMm_meas m).stronglyMeasurable).mul hZ) hZM_bdd
    simp only [Pi.mul_apply] at h3
    have hmul_int : ∀ {F G : Omega α → ℝ} {C : ℝ}, Integrable F Q →
        StronglyMeasurable[(hτ_stop m).measurableSpace] G → (∀ ω, |G ω| ≤ C) →
        Integrable (fun ω ↦ F ω * G ω) Q := fun hF hG hCG ↦ by
      have h' := hF.bdd_mul (hG.mono (hτ_stop m).measurableSpace_le).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hCG ω)
      convert h' using 1; ext ω; ring
    have hMA_diff :=
      (integrable_and_setIntegral_stoppedValue_eq hMA_mart hMA_cont (hτ_stop (m + 1))).1.sub
        (integrable_and_setIntegral_stoppedValue_eq hMA_mart hMA_cont (hτ_stop m)).1
    have hM_diff :=
      (integrable_and_setIntegral_stoppedValue_eq hM_mart hM_cont (hτ_stop (m + 1))).1.sub
        (integrable_and_setIntegral_stoppedValue_eq hM_mart hM_cont (hτ_stop m)).1
    have hint_d := hmul_int hMA_diff hZ hCZ
    have hint_m := hmul_int hM_diff
      ((stronglyMeasurable_const.mul (hMm_meas m).stronglyMeasurable).mul hZ) hZM_bdd
    have hint_2 := hmul_int hM_diff hZ hCZ
    simp only [Pi.sub_apply, Pi.mul_apply] at hint_d hint_m hint_2
    have hident : (fun ω ↦ ((M (τ (m + 1) ω) ω - M (τ m ω) ω) ^ 2 -
          (A (τ (m + 1) ω) ω - A (τ m ω) ω)) * B.indicator (Zf c₁ c₂ m) ω) =
        fun ω ↦ ((M (τ (m + 1) ω) ω ^ 2 - A (τ (m + 1) ω) ω) -
            (M (τ m ω) ω ^ 2 - A (τ m ω) ω)) * B.indicator (Zf c₁ c₂ m) ω -
          (M (τ (m + 1) ω) ω - M (τ m ω) ω) * (2 * M (τ m ω) ω * B.indicator (Zf c₁ c₂ m) ω) := by
      ext ω; ring
    have ho2 : ∫ ω, ((M (τ (m + 1) ω) ω - M (τ m ω) ω) ^ 2 -
        (A (τ (m + 1) ω) ω - A (τ m ω) ω)) * B.indicator (Zf c₁ c₂ m) ω ∂Q = 0 := by
      rw [hident, integral_sub hint_d hint_m, h2, h3, sub_self]
    have hint_1 : Integrable (B.indicator (Zf c₁ c₂ m)) Q :=
      (integrable_indicator_iff hB_meas).2 hfi
    have hint_3 : Integrable (fun ω ↦ ((M (τ (m + 1) ω) ω - M (τ m ω) ω) ^ 2 -
        (A (τ (m + 1) ω) ω - A (τ m ω) ω)) * B.indicator (Zf c₁ c₂ m) ω) Q :=
      hident ▸ hint_d.sub hint_m
    have hint_12 : Integrable (fun ω ↦ B.indicator (Zf c₁ c₂ m) ω +
        a₁ * ((M (τ (m + 1) ω) ω - M (τ m ω) ω) * B.indicator (Zf c₁ c₂ m) ω)) Q :=
      hint_1.add (hint_2.const_mul a₁)
    refine ⟨hint_12.add (hint_3.const_mul a₂), ?_⟩
    change ∫ ω, (B.indicator (Zf c₁ c₂ m) ω +
      a₁ * ((M (τ (m + 1) ω) ω - M (τ m ω) ω) * B.indicator (Zf c₁ c₂ m) ω) +
      a₂ * (((M (τ (m + 1) ω) ω - M (τ m ω) ω) ^ 2 -
        (A (τ (m + 1) ω) ω - A (τ m ω) ω)) * B.indicator (Zf c₁ c₂ m) ω)) ∂Q =
      ∫ ω in B, Zf c₁ c₂ m ω ∂Q
    rw [integral_add hint_12 (hint_3.const_mul a₂), integral_add hint_1 (hint_2.const_mul a₁),
      integral_indicator hB_meas, integral_const_mul, integral_const_mul, h1, ho2]; ring
  have hsuper_ind : ∀ (c₁ c₂ a₁ a₂ : ℝ),
      (∀ (x a : ℝ), |x| ≤ δ → 0 ≤ a → a ≤ δ ^ 2 →
        Real.exp (c₁ * x - c₂ * a) ≤ 1 + a₁ * x + a₂ * (x ^ 2 - a)) →
      ∀ m, ∫ ω in B, Zf c₁ c₂ m ω ∂Q ≤ (Q B).toReal := fun c₁ c₂ a₁ a₂ hpt m ↦ by
    induction m with
    | zero => simp [Zf, hτ0, integral_const, Measure.real]
    | succ m ih =>
      obtain ⟨hg_int, hg_eq⟩ := hquad_eq m c₁ c₂ a₁ a₂
      have hle := integral_mono_ae
        ((integrable_indicator_iff hB_meas).2 (hZ_props (m + 1) c₁ c₂).2.2)
        hg_int (hA_mono.mono fun ω hAm ↦ by
          by_cases hω : ω ∈ B
          · simp only [Set.indicator_of_mem hω]
            have hA0 := (hAm (τ m ω) (τ (m + 1) ω) (hτ_bd m ω).2.1).1
            have hbd := hpt _ _ (hinc_MA m ω).1 hA0
              ((abs_of_nonneg hA0).symm.trans_le (hinc_MA m ω).2)
            have hfac : Zf c₁ c₂ (m + 1) ω = Zf c₁ c₂ m ω *
                Real.exp (c₁ * (M (τ (m + 1) ω) ω - M (τ m ω) ω) -
                  c₂ * (A (τ (m + 1) ω) ω - A (τ m ω) ω)) := by
              simp only [Zf, ← Real.exp_add]; congr 1; ring
            change Zf c₁ c₂ (m + 1) ω ≤ Zf c₁ c₂ m ω +
              a₁ * ((M (τ (m + 1) ω) ω - M (τ m ω) ω) * Zf c₁ c₂ m ω) +
              a₂ * (((M (τ (m + 1) ω) ω - M (τ m ω) ω) ^ 2 -
                (A (τ (m + 1) ω) ω - A (τ m ω) ω)) * Zf c₁ c₂ m ω)
            rw [hfac]; nlinarith [Real.exp_pos (c₁ * (M (τ m ω) ω - M u ω) -
              c₂ * (A (τ m ω) ω - A u ω))]
          · simp [Set.indicator_of_notMem hω])
      rw [integral_indicator hB_meas, hg_eq] at hle
      exact hle.trans ih
  have hYp_le : ∀ m, ∫ ω in B, Zf 1 ((1 + ε) / 2) m ω ∂Q ≤ (Q B).toReal :=
    hsuper_ind 1 ((1 + ε) / 2) 1 ((1 + ε / 2) / 2) fun x a hx ha0 ha ↦ by
      convert exp_sub_le_quad hε0 hε1 hδ0 hδε hx ha0 ha using 1
      · congr 1; ring
      · ring
  have hWm_le : ∀ m, ∫ ω in B, Zf 2 3 m ω ∂Q ≤ 1 := fun m ↦
    (hsuper_ind 2 3 2 (5 / 2) (fun x a hx ha0 ha ↦ by
      have hx2 : |2 * x| ≤ 2 * δ := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      have hbd := exp_sub_le_quad (ε := 1 / 2) (δ := 2 * δ) (by norm_num) (by norm_num)
        (by positivity) hδ2 hx2 (by linarith) (by nlinarith : 4 * a ≤ (2 * δ) ^ 2)
      have h1 : 2 * x - 3 * a = 2 * x - (1 + 1 / 2) * (4 * a) / 2 := by ring
      have h2 : 1 + 2 * x + 5 / 2 * (x ^ 2 - a) =
          1 + 2 * x + (1 + 1 / 2 / 2) * ((2 * x) ^ 2 - 4 * a) / 2 := by ring
      rw [h1, h2]; exact hbd) m).trans
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (s := B)))
  have hYm_ge : ∀ m, (Q B).toReal ≤ ∫ ω in B, Zf 1 ((1 - ε) / 2) m ω ∂Q := fun m ↦ by
    induction m with
    | zero => simp [Zf, hτ0, integral_const, Measure.real]
    | succ m ih =>
      obtain ⟨hg_int, hg_eq⟩ := hquad_eq m 1 ((1 - ε) / 2) 1 ((1 - ε / 2) / 2)
      have hle := integral_mono_ae hg_int
        ((integrable_indicator_iff hB_meas).2 (hZ_props (m + 1) 1 ((1 - ε) / 2)).2.2)
        (hA_mono.mono fun ω hAm ↦ by
          by_cases hω : ω ∈ B
          · simp only [Set.indicator_of_mem hω]
            have hA0 := (hAm (τ m ω) (τ (m + 1) ω) (hτ_bd m ω).2.1).1
            have hbd := quad_le_exp_sub hε0 hε1 hδ0 hδε (hinc_MA m ω).1 hA0
              ((abs_of_nonneg hA0).symm.trans_le (hinc_MA m ω).2)
            have hfac : Zf 1 ((1 - ε) / 2) (m + 1) ω = Zf 1 ((1 - ε) / 2) m ω *
                Real.exp ((M (τ (m + 1) ω) ω - M (τ m ω) ω) -
                  (1 - ε) * (A (τ (m + 1) ω) ω - A (τ m ω) ω) / 2) := by
              simp only [Zf, ← Real.exp_add]; congr 1; ring
            change Zf 1 ((1 - ε) / 2) m ω +
              1 * ((M (τ (m + 1) ω) ω - M (τ m ω) ω) * Zf 1 ((1 - ε) / 2) m ω) +
              (1 - ε / 2) / 2 * (((M (τ (m + 1) ω) ω - M (τ m ω) ω) ^ 2 -
                (A (τ (m + 1) ω) ω - A (τ m ω) ω)) * Zf 1 ((1 - ε) / 2) m ω) ≤
              Zf 1 ((1 - ε) / 2) (m + 1) ω
            rw [hfac]; nlinarith [Real.exp_pos (1 * (M (τ m ω) ω - M u ω) -
              (1 - ε) / 2 * (A (τ m ω) ω - A u ω))]
          · simp [Set.indicator_of_notMem hω])
      rw [integral_indicator hB_meas, hg_eq] at hle
      exact ih.trans hle
  have hτ_ev : ∀ ω, ∀ᶠ m in atTop, τ m ω = t := fun ω ↦ by
    obtain ⟨m₀, hm₀⟩ := hτ_hit ω
    refine eventually_atTop.2 ⟨m₀, fun m hm ↦ ?_⟩
    induction hm with
    | refl => exact hm₀
    | step _ ih => exact le_antisymm (hτ_bd _ ω).2.2 (ih ▸ (hτ_bd _ ω).2.1)
  have hYp_fat : ∫⁻ ω in B, ENNReal.ofReal
      (Real.exp ((M t ω - M u ω) - (1 + ε) * (A t ω - A u ω) / 2)) ∂Q ≤ Q B := by
    have hfat : ∫⁻ ω in B, liminf (fun m : ℕ ↦ ENNReal.ofReal (Zf 1 ((1 + ε) / 2) m ω)) atTop ∂Q ≤
        liminf (fun m : ℕ ↦ ∫⁻ ω in B, ENNReal.ofReal (Zf 1 ((1 + ε) / 2) m ω) ∂Q) atTop :=
      lintegral_liminf_le fun m ↦
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (((hMm_meas m).mono (hτ_stop m).measurableSpace_le le_rfl).sub
          (hMu_meas.mono ((filtration α).le u) le_rfl))).sub
          (measurable_const.mul (((hAm_meas m).mono (hτ_stop m).measurableSpace_le le_rfl).sub
            (hAu_meas.mono ((filtration α).le u) le_rfl)))))
    have hlim_eq : (fun ω ↦ liminf (fun m ↦ ENNReal.ofReal (Zf 1 ((1 + ε) / 2) m ω)) atTop) =
        fun ω ↦ ENNReal.ofReal (Real.exp ((M t ω - M u ω) - (1 + ε) * (A t ω - A u ω) / 2)) := by
      ext ω
      exact (tendsto_const_nhds.congr' ((hτ_ev ω).mono fun m hm ↦ by
        simp only [Zf, hm]; congr 2; ring)).liminf_eq
    rw [hlim_eq] at hfat
    refine hfat.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun m ↦ ?_))
    rw [← ofReal_integral_eq_lintegral_ofReal (hZ_props m 1 ((1 + ε) / 2)).2.2
      (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)]
    exact (ENNReal.ofReal_le_ofReal (hYp_le m)).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top Q B))
  refine ⟨hYp_fat, ?_⟩
  let Ylim : Omega α → ℝ := fun ω ↦
    Real.exp ((M t ω - M u ω) - (1 - ε) * (A t ω - A u ω) / 2)
  have hmin_int_of : ∀ {f : Omega α → ℝ} {L : ℝ}, 0 < L → (∀ ω, 0 ≤ f ω) →
      AEStronglyMeasurable f (Q.restrict B) → IntegrableOn (fun ω ↦ min (f ω) L) B Q :=
    fun {f L} hL hf0 hfm ↦ Integrable.of_bound
      ((continuous_id.min continuous_const).comp_aestronglyMeasurable hfm) L
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf0 ω) hL.le)]; exact min_le_right _ _)
  have hYlim_ne_top : ∫⁻ ω in B, ENNReal.ofReal (Ylim ω) ∂Q ≠ ⊤ := by
    have hYp_lim : ∫⁻ ω in B, ENNReal.ofReal (Ylim ω) ∂Q ≤
        ENNReal.ofReal (Real.exp (ε * H₂)) *
          ∫⁻ ω in B, ENNReal.ofReal
            (Real.exp ((M t ω - M u ω) - (1 + ε) * (A t ω - A u ω) / 2)) ∂Q := by
      have hm : Measurable fun ω : Omega α ↦ ENNReal.ofReal
          (Real.exp ((M t ω - M u ω) - (1 + ε) * (A t ω - A u ω) / 2)) :=
        ENNReal.measurable_ofReal.comp (Continuous.measurable (by unfold M A; fun_prop))
      rw [← lintegral_const_mul _ hm]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae hA_mono] with ω hAm
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [(hAm u t hut).2]))
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q B))
      (hYp_lim.trans (mul_le_mul_right hYp_fat _))
  have hQB_le_Ylim : Q B ≤ ∫⁻ ω in B, ENNReal.ofReal (Ylim ω) ∂Q := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top Q B), ← ENNReal.ofReal_toReal hYlim_ne_top]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun η hη ↦ ?_)
    set L : ℝ := Real.exp (3 * H₂) / η
    have hL : 0 < L := by positivity
    have htrunc_le : ∀ m, ∫ ω in B, Zf 1 ((1 - ε) / 2) m ω ∂Q ≤
        (∫ ω in B, min (Zf 1 ((1 - ε) / 2) m ω) L ∂Q) + η := fun m ↦ by
      have hYm_i := (hZ_props m 1 ((1 - ε) / 2)).2.2
      have hmin_i := hmin_int_of hL (fun ω ↦ (Real.exp_pos _).le) hYm_i.aestronglyMeasurable
      have hWm_i := (hZ_props m 2 3).2.2
      have hpt : ∀ᵐ ω ∂(Q.restrict B), Zf 1 ((1 - ε) / 2) m ω ≤
          min (Zf 1 ((1 - ε) / 2) m ω) L + η * Zf 2 3 m ω := by
        filter_upwards [ae_restrict_of_ae hA_mono] with ω hAm
        have hsq : Zf 1 ((1 - ε) / 2) m ω ^ 2 ≤ Real.exp (3 * H₂) * Zf 2 3 m ω := by
          have hA_bd := hAm u (τ m ω) (hτ_bd m ω).1
          have hfac : Zf 1 ((1 - ε) / 2) m ω ^ 2 =
              Zf 2 3 m ω * Real.exp ((2 + ε) * (A (τ m ω) ω - A u ω)) := by
            simp only [Zf, sq, ← Real.exp_add]; congr 1; ring
          rw [hfac, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.2 (by nlinarith [hA_bd.1, hA_bd.2])) (Real.exp_pos _).le
        have hrem : Zf 1 ((1 - ε) / 2) m ω - min (Zf 1 ((1 - ε) / 2) m ω) L ≤
            Zf 1 ((1 - ε) / 2) m ω ^ 2 / L := by
          rcases le_total (Zf 1 ((1 - ε) / 2) m ω) L with h1 | h1
          · rw [min_eq_left h1, sub_self]; positivity
          · rw [min_eq_right h1, le_div_iff₀ hL]; nlinarith
        have hdiv : Zf 1 ((1 - ε) / 2) m ω ^ 2 / L ≤ η * Zf 2 3 m ω := by
          rw [div_le_iff₀ hL, show η * Zf 2 3 m ω * L = Real.exp (3 * H₂) * Zf 2 3 m ω by
            simp only [L]; field_simp [hη.ne']]
          exact hsq
        linarith
      have hle := integral_mono_ae hYm_i (hmin_i.add (hWm_i.const_mul η)) hpt
      simp only [Pi.add_apply] at hle
      have hadd : ∫ ω in B, (min (Zf 1 ((1 - ε) / 2) m ω) L + η * Zf 2 3 m ω) ∂Q =
          (∫ ω in B, min (Zf 1 ((1 - ε) / 2) m ω) L ∂Q) + η * ∫ ω in B, Zf 2 3 m ω ∂Q := by
        rw [integral_add hmin_i (hWm_i.const_mul η), integral_const_mul]
      rw [hadd] at hle
      nlinarith [hWm_le m]
    have hdct : Tendsto (fun m ↦ ∫ ω in B, min (Zf 1 ((1 - ε) / 2) m ω) L ∂Q) atTop
        (𝓝 (∫ ω in B, min (Ylim ω) L ∂Q)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ L)
        (fun m ↦ (continuous_id.min continuous_const).comp_aestronglyMeasurable
          (hZ_props m 1 ((1 - ε) / 2)).2.2.aestronglyMeasurable)
        (integrable_const L)
        (fun m ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.exp_pos _).le hL.le)]
          exact min_le_right _ _)
        (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr'
          ((hτ_ev ω).mono fun m hm ↦ by simp only [Zf, Ylim, hm]; congr 2; ring))
    have hlim_ge : (Q B).toReal ≤ (∫ ω in B, min (Ylim ω) L ∂Q) + η :=
      ge_of_tendsto (hdct.add tendsto_const_nhds)
        (Eventually.of_forall fun m ↦ (hYm_ge m).trans (htrunc_le m))
    have hYlim_meas : Measurable Ylim := Continuous.measurable (by unfold Ylim M A; fun_prop)
    have hmin_int := hmin_int_of hL (fun ω ↦ (Real.exp_pos _).le) hYlim_meas.aestronglyMeasurable
    have hle_lin : ∫⁻ ω in B, ENNReal.ofReal (min (Ylim ω) L) ∂Q ≤
        ∫⁻ ω in B, ENNReal.ofReal (Ylim ω) ∂Q :=
      lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hmin_int
      (Eventually.of_forall fun ω ↦ le_min (Real.exp_pos _).le hL.le)] at hle_lin
    have hmin_le := (ENNReal.toReal_ofReal (integral_nonneg fun ω ↦
      le_min (Real.exp_pos _).le hL.le)).symm.trans_le (ENNReal.toReal_mono hYlim_ne_top hle_lin)
    linarith
  refine hQB_le_Ylim.trans ?_
  have hm : Measurable fun ω : Omega α ↦ ENNReal.ofReal
      (Real.exp ((M t ω - M u ω) - (A t ω - A u ω) / 2)) :=
    ENNReal.measurable_ofReal.comp (Continuous.measurable (by unfold M A; fun_prop))
  rw [← lintegral_const_mul _ hm]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae hA_mono] with ω hAm
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [(hAm u t hut).2]))

/-- Core exponential martingale identity on a truncated `𝓕_u`-event `B = E ∩ {|M_u| ≤ R}`:
`∫⁻_{ω ∈ B} exp((M_t - M_u) - ½(A_t - A_u)) dQ = Q(B)`. -/
lemma lintegral_exp_increment_eq_of_bdd {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) {u t : I} (hut : u ≤ t) {E : Set (Omega α)}
    (hE : MeasurableSet[filtration α u] E) (R : ℝ) :
    let M : I → Omega α → ℝ := fun s ω ↦ ∑ k, h k * ω.1 s k
    let A : I → Omega α → ℝ := fun s ω ↦ ∑ k, h k ^ 2 * ω.2 s k
    let B : Set (Omega α) := E ∩ {ω | |M u ω| ≤ R}
    ∫⁻ ω in B, ENNReal.ofReal (Real.exp ((M t ω - M u ω) - (A t ω - A u ω) / 2)) ∂Q = Q B := by
  intro M A B
  set H₂ : ℝ := ∑ k, h k ^ 2
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1) using 1
    ext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  refine le_antisymm ?_ ?_
  · have hfat : ∫⁻ ω in B, liminf (fun n : ℕ ↦ ENNReal.ofReal (Real.exp ((M t ω - M u ω) -
        (1 + 1 / ((n : ℝ) + 2)) * (A t ω - A u ω) / 2))) atTop ∂Q ≤
        liminf (fun n : ℕ ↦ ∫⁻ ω in B, ENNReal.ofReal (Real.exp ((M t ω - M u ω) -
          (1 + 1 / ((n : ℝ) + 2)) * (A t ω - A u ω) / 2)) ∂Q) atTop :=
      lintegral_liminf_le fun _ ↦
        ENNReal.measurable_ofReal.comp (Continuous.measurable (by unfold M A; fun_prop))
    have hlim : (fun ω ↦ liminf (fun n : ℕ ↦ ENNReal.ofReal (Real.exp ((M t ω - M u ω) -
        (1 + 1 / ((n : ℝ) + 2)) * (A t ω - A u ω) / 2))) atTop) =
        fun ω ↦ ENNReal.ofReal (Real.exp ((M t ω - M u ω) - (A t ω - A u ω) / 2)) := by
      ext ω
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add h0
      have h2 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp ((M t ω - M u ω) -
          (1 + 1 / ((n : ℝ) + 2)) * (A t ω - A u ω) / 2))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp ((M t ω - M u ω) - (A t ω - A u ω) / 2)))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (Real.continuous_exp.continuousAt.tendsto.comp ?_)
        simpa using tendsto_const_nhds.sub ((h1.mul tendsto_const_nhds).div_const 2)
      exact h2.liminf_eq
    rw [hlim] at hfat
    exact hfat.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦
      (lintegral_exp_increment_eps_bounds hQ h hut hE R (ε := 1 / ((n : ℝ) + 2))
        (by positivity) (by rw [div_lt_one (by positivity)]; linarith)).1))
  · have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (1 / ((n : ℝ) + 2) * H₂ / 2)))
        atTop (𝓝 1) := by
      have hc : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (1 / ((n : ℝ) + 2) * H₂ / 2)))
          atTop (𝓝 (ENNReal.ofReal (Real.exp (0 * H₂ / 2)))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (Real.continuous_exp.continuousAt.tendsto.comp ((h0.mul tendsto_const_nhds).div_const 2))
      simpa using hc
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (1 / ((n : ℝ) + 2) * H₂ / 2)) *
        ∫⁻ ω in B, ENNReal.ofReal (Real.exp ((M t ω - M u ω) - (A t ω - A u ω) / 2)) ∂Q)
        atTop (𝓝 (1 * ∫⁻ ω in B, ENNReal.ofReal
          (Real.exp ((M t ω - M u ω) - (A t ω - A u ω) / 2)) ∂Q)) :=
      ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)
    rw [one_mul] at htend
    exact ge_of_tendsto htend (Eventually.of_forall fun n ↦
      (lintegral_exp_increment_eps_bounds hQ h hut hE R (ε := 1 / ((n : ℝ) + 2))
        (by positivity) (by rw [div_lt_one (by positivity)]; linarith)).2)

/-- For a limit policy `Q` and `h : α → ℝ`, the likelihood ratio `exp((M_t - M_u) - ½(A_t - A_u))`
has conditional expectation `1` given `𝓕_u`. -/
lemma lintegral_exp_increment_eq_measure {Q : Measure (Omega α)} (hQ : IsLimitPolicy α Q)
    (h : α → ℝ) {u t : I} (hut : u ≤ t) {E : Set (Omega α)}
    (hE : MeasurableSet[filtration α u] E) :
    ∫⁻ ω in E, ENNReal.ofReal (Real.exp ((∑ k, h k * ω.1 t k - ∑ k, h k * ω.1 u k) -
      (∑ k, h k ^ 2 * ω.2 t k - ∑ k, h k ^ 2 * ω.2 u k) / 2)) ∂Q = Q E := by
  let f : Omega α → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp
    ((∑ k, h k * ω.1 t k - ∑ k, h k * ω.1 u k) -
      (∑ k, h k ^ 2 * ω.2 t k - ∑ k, h k ^ 2 * ω.2 u k) / 2))
  let B : ℕ → Set (Omega α) := fun n ↦ E ∩ {ω | |∑ k, h k * ω.1 u k| ≤ (n : ℝ)}
  have hB_mono : Monotone B := fun _ _ hmn _ hω ↦ ⟨hω.1, hω.2.trans ((Nat.cast_le (α := ℝ)).2 hmn)⟩
  have hB_union : (⋃ n, B n) = E := by
    ext ω; simp only [Set.mem_iUnion, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h1, _⟩ ↦ h1, fun h1 ↦ ⟨⌈|∑ k, h k * ω.1 u k|⌉₊, h1, Nat.le_ceil _⟩⟩
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    ((filtration α).le u _ hE).inter
      (((continuous_abs.measurable.comp
        (stronglyMeasurable_comp_coord (g := fun p : (α → ℝ) × (α → ℝ) ↦ ∑ k, h k * p.1 k)
          (by fun_prop) u).measurable).mono ((filtration α).le u) le_rfl) measurableSet_Iic)
  have h1 : Tendsto (fun n ↦ ∫⁻ ω in B n, f ω ∂Q) atTop (𝓝 (∫⁻ ω in E, f ω ∂Q)) := by
    rw [← hB_union, ← withDensity_apply f (MeasurableSet.iUnion hB_meas)]
    simp_rw [show ∀ n, ∫⁻ ω in B n, f ω ∂Q = (Q.withDensity f) (B n) from
      fun n ↦ (withDensity_apply f (hB_meas n)).symm]
    exact tendsto_measure_iUnion_atTop hB_mono
  have h2 : Tendsto (fun n ↦ Q (B n)) atTop (𝓝 (Q E)) :=
    hB_union ▸ tendsto_measure_iUnion_atTop hB_mono
  have heq : ∀ n, ∫⁻ ω in B n, f ω ∂Q = Q (B n) := fun n ↦
    lintegral_exp_increment_eq_of_bdd hQ h hut hE n
  simp_rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

end ExponentialMartingale

/-- [INC-P001, Lemma `lem:g-like`(a)] For a limit policy `Q` and `h ∈ ℝ^K`, the likelihood process
`ℓ_h(t) = exp(⟨h, X(t)⟩ - ½ ∑_k h_k² τ_k(t))` is a martingale for `filtration α` under `Q`, and
`∫ ℓ_h dQ = 1`. The hypothesis `[Nontrivial α]` of the frozen statement (`K ≥ 2`) is not used
(`nolint unusedArguments`: the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem likelihood_martingale
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q) (h : α → ℝ) :
    MeasureTheory.Martingale
        (fun t ω ↦ Real.exp (∑ k, h k * ω.1 t k - (∑ k, h k ^ 2 * ω.2 t k) / 2))
        (Incognita.StochasticBandits.LimitGame.filtration α) Q ∧
      ∫ ω, Incognita.StochasticBandits.LimitGame.likelihood α h ω ∂Q = 1 := by
  have := hQ.isProbabilityMeasure
  let L : I → Omega α → ℝ := fun t ω ↦
    Real.exp (∑ k, h k * ω.1 t k - (∑ k, h k ^ 2 * ω.2 t k) / 2)
  have hL_adapt : StronglyAdapted (filtration α) L := fun t ↦
    stronglyMeasurable_comp_coord
      (g := fun p : (α → ℝ) × (α → ℝ) ↦ Real.exp (∑ k, h k * p.1 k - (∑ k, h k ^ 2 * p.2 k) / 2))
      (by fun_prop) t
  have hlin_eq : ∀ u t : I, u ≤ t → ∀ E, MeasurableSet[filtration α u] E →
      ∫⁻ ω in E, ENNReal.ofReal (L t ω) ∂Q = ∫⁻ ω in E, ENNReal.ofReal (L u ω) ∂Q := by
    intro u t hut E hE
    let g : Omega α → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp
      ((∑ k, h k * ω.1 t k - ∑ k, h k * ω.1 u k) -
        (∑ k, h k ^ 2 * ω.2 t k - ∑ k, h k ^ 2 * ω.2 u k) / 2))
    have hg_meas : Measurable g :=
      ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
    have htrim : (Q.withDensity g).trim ((filtration α).le u) = Q.trim ((filtration α).le u) := by
      refine @Measure.ext _ (filtration α u) _ _ fun A hA ↦ ?_
      rw [trim_measurableSet_eq ((filtration α).le u) hA,
        trim_measurableSet_eq ((filtration α).le u) hA,
        withDensity_apply g ((filtration α).le u A hA)]
      exact lintegral_exp_increment_eq_measure hQ h hut hA
    have hf_meas : Measurable[filtration α u] (E.indicator fun ω ↦ ENNReal.ofReal (L u ω)) :=
      (ENNReal.measurable_ofReal.comp (hL_adapt u).measurable).indicator hE
    have hprod : ∀ ω, E.indicator (fun ω ↦ ENNReal.ofReal (L t ω)) ω =
        g ω * E.indicator (fun ω ↦ ENNReal.ofReal (L u ω)) ω := fun ω ↦ by
      by_cases hω : ω ∈ E
      · simp only [Set.indicator_of_mem hω, g, L, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add]
        congr 2; ring
      · simp [hω]
    calc ∫⁻ ω in E, ENNReal.ofReal (L t ω) ∂Q
        = ∫⁻ ω, g ω * E.indicator (fun ω ↦ ENNReal.ofReal (L u ω)) ω ∂Q := by
          rw [← lintegral_indicator ((filtration α).le u E hE)]; simp_rw [hprod]
      _ = ∫⁻ ω, E.indicator (fun ω ↦ ENNReal.ofReal (L u ω)) ω ∂(Q.withDensity g) :=
          (lintegral_withDensity_eq_lintegral_mul Q hg_meas
            (hf_meas.mono ((filtration α).le u) le_rfl)).symm
      _ = ∫⁻ ω, E.indicator (fun ω ↦ ENNReal.ofReal (L u ω)) ω ∂Q := by
          rw [← lintegral_trim ((filtration α).le u) hf_meas, htrim,
            lintegral_trim ((filtration α).le u) hf_meas]
      _ = ∫⁻ ω in E, ENNReal.ofReal (L u ω) ∂Q := lintegral_indicator ((filtration α).le u E hE) _
  have hL0 : ∫⁻ ω, ENNReal.ofReal (L 0 ω) ∂Q = 1 := by
    have hae : (fun ω ↦ ENNReal.ofReal (L 0 ω)) =ᵐ[Q] fun _ ↦ 1 :=
      hQ.ae_mem.mono fun ω hω ↦ by simp [L, hω.1, hω.2.2.1]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, one_mul]
  have hlin_one : ∀ t : I, ∫⁻ ω, ENNReal.ofReal (L t ω) ∂Q = 1 := fun t ↦ by
    simpa [hL0] using hlin_eq 0 t (unitInterval.nonneg' (t := t)) Set.univ
      (@MeasurableSet.univ _ (filtration α 0))
  have hL_int : ∀ t : I, Integrable (L t) Q := fun t ↦ by
    refine ⟨((hL_adapt t).mono ((filtration α).le t)).aestronglyMeasurable, ?_⟩
    have heq : (fun ω ↦ ‖L t ω‖ₑ) = fun ω ↦ ENNReal.ofReal (L t ω) := by
      ext ω; rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [HasFiniteIntegral, heq, hlin_one t]; exact ENNReal.one_lt_top
  have hmart : Martingale L (filtration α) Q := by
    have hM := martingale_map (P := Q) measurable_id hL_adapt hL_int fun u t hut E hE ↦ ?_
    · rwa [Measure.map_id] at hM
    have h1 := hlin_eq u t hut E hE
    rw [← ofReal_integral_eq_lintegral_ofReal (hL_int t).integrableOn
        (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le),
      ← ofReal_integral_eq_lintegral_ofReal (hL_int u).integrableOn
        (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun ω ↦ (Real.exp_pos _).le)
      (integral_nonneg fun ω ↦ (Real.exp_pos _).le)).1 h1
  refine ⟨hmart, ?_⟩
  have h1 := hlin_one 1
  rw [← ofReal_integral_eq_lintegral_ofReal (hL_int 1)
    (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)] at h1
  exact ENNReal.ofReal_eq_one.1 h1

/-- [INC-P001, Lemma `lem:g-like`(b)] For a limit policy `Q`, `h ∈ ℝ^K` and `p ≥ 1`, `ℓ_h^p` is
integrable and `E_Q[ℓ_h^p] ≤ exp(p(p - 1)|h|² / 2)`. The hypothesis `[Nontrivial α]` of the frozen
statement (`K ≥ 2`) is not used (`nolint unusedArguments`: the signature is fixed by the frozen
statement). -/
@[nolint unusedArguments]
theorem likelihood_moment
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hQ : Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q) (h : α → ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    MeasureTheory.Integrable
        (fun ω ↦ Incognita.StochasticBandits.LimitGame.likelihood α h ω ^ p) Q ∧
      ∫ ω, Incognita.StochasticBandits.LimitGame.likelihood α h ω ^ p ∂Q ≤
        Real.exp (p * (p - 1) * (∑ k, h k ^ 2) / 2) := by
  have := hQ.isProbabilityMeasure
  obtain ⟨hmart, hint_one⟩ := likelihood_martingale hQ (fun k ↦ p * h k)
  have hpt : ∀ᵐ ω ∂Q, likelihood α h ω ^ p ≤
      Real.exp (p * (p - 1) * (∑ k, h k ^ 2) / 2) * likelihood α (fun k ↦ p * h k) ω := by
    filter_upwards [hQ.ae_mem] with ω hω
    have hsum_le : ∑ k, h k ^ 2 * ω.2 1 k ≤ ∑ k, h k ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ by
        nlinarith [sq_nonneg (h k), (mem_Icc_of_mem_allocations α hω.2 1 k).2]
    have hexp_eq : likelihood α h ω ^ p =
        Real.exp (p * (p - 1) * (∑ k, h k ^ 2 * ω.2 1 k) / 2) *
          likelihood α (fun k ↦ p * h k) ω := by
      simp only [likelihood, ← Real.exp_mul, ← Real.exp_add]; congr 1
      simp only [mul_pow, Finset.mul_sum]
      have h1 : ∀ k, (p * h k) * ω.1 1 k = p * (h k * ω.1 1 k) := fun k ↦ by ring
      have h2 : ∀ k, p ^ 2 * h k ^ 2 * ω.2 1 k = p ^ 2 * (h k ^ 2 * ω.2 1 k) := fun k ↦ by ring
      simp_rw [h1, h2, ← Finset.mul_sum]; ring
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (by nlinarith [mul_nonneg (show 0 ≤ p by linarith) (sub_nonneg.2 hp)]))
      (Real.exp_pos _).le
  have hph_int : Integrable (likelihood α fun k ↦ p * h k) Q := hmart.integrable 1
  have hdom_int := hph_int.const_mul (Real.exp (p * (p - 1) * (∑ k, h k ^ 2) / 2))
  have hp_int : Integrable (fun ω ↦ likelihood α h ω ^ p) Q :=
    hdom_int.mono' (Continuous.measurable (by unfold likelihood; fun_prop)).aestronglyMeasurable
      (hpt.mono fun ω hω ↦ by
        have hnn : 0 ≤ likelihood α h ω ^ p :=
          Real.rpow_nonneg (by unfold likelihood; exact (Real.exp_pos _).le) _
        rw [Real.norm_of_nonneg hnn]
        exact hω)
  refine ⟨hp_int, (integral_mono_ae hp_int hdom_int hpt).trans_eq ?_⟩
  rw [integral_const_mul, hint_one, mul_one]

/-- [INC-P001, Lemma `lem:g-compact`(ii)] There is a universal constant `C₄` (here `48 * exp(1/2)`)
such that `E_Q[(X_k(t) - X_k(u))⁴] ≤ C₄ (t - u)²` for every limit policy `Q`, arm `k` and
`u ≤ t`. Derived from the exponential martingale identity on `[u, t]` with `h = ±(t - u)^{-1/2} e_k`
and the elementary bound `x⁴ / 24 ≤ e^x + e^{-x}`. -/
theorem limitPolicy_fourth_moment.{w} :
    ∃ C₄ : ℝ, ∀ (α : Type w) [Fintype α] [Nontrivial α] [DecidableEq α]
      (Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)),
      Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q →
      ∀ (k : α) (u t : unitInterval), u ≤ t →
        MeasureTheory.Integrable (fun ω ↦ (ω.1 t k - ω.1 u k) ^ 4) Q ∧
          ∫ ω, (ω.1 t k - ω.1 u k) ^ 4 ∂Q ≤ C₄ * ((t : ℝ) - u) ^ 2 := by
  refine ⟨48 * Real.exp (1 / 2), fun α _ _ _ Q hQ k u t hut ↦ ?_⟩
  have := hQ.isProbabilityMeasure
  by_cases heq : u = t
  · subst heq; simp
  · set d : ℝ := (t : ℝ) - u
    have hd : 0 < d := sub_pos.2 (lt_of_le_of_ne hut fun h ↦ heq (Subtype.ext h))
    set θ : ℝ := (Real.sqrt d)⁻¹
    have hθ : 0 < θ := by positivity
    have hθ2 : θ ^ 2 * d = 1 := by
      simp only [θ, inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']
    have hexp_bd : ∀ s : ℝ, |s| = θ →
        Integrable (fun ω : Omega α ↦ Real.exp (s * (ω.1 t k - ω.1 u k))) Q ∧
        ∫ ω : Omega α, Real.exp (s * (ω.1 t k - ω.1 u k)) ∂Q ≤ Real.exp (1 / 2) := by
      intro s hs
      let h : α → ℝ := Pi.single k s
      have hlin := lintegral_exp_increment_eq_measure hQ h hut
        (@MeasurableSet.univ _ (filtration α u))
      rw [Measure.restrict_univ, measure_univ] at hlin
      have hA_le : ∀ᵐ ω ∂Q, ∑ j, h j ^ 2 * ω.2 t j - ∑ j, h j ^ 2 * ω.2 u j ≤ 1 := by
        filter_upwards [hQ.ae_mem] with ω hω
        rw [show ∑ j, h j ^ 2 * ω.2 t j - ∑ j, h j ^ 2 * ω.2 u j = s ^ 2 * (ω.2 t k - ω.2 u k) by
          simp [h, Pi.single_apply, Finset.sum_ite_eq', mul_sub], ← sq_abs, hs]
        have hτd : ω.2 t k - ω.2 u k ≤ d := calc
          ω.2 t k - ω.2 u k ≤ ∑ j, (ω.2 t j - ω.2 u j) :=
            Finset.single_le_sum (fun j _ ↦ sub_nonneg.2 (hω.2.1 j hut)) (Finset.mem_univ k)
          _ = d := by rw [Finset.sum_sub_distrib, hω.2.2.2 t, hω.2.2.2 u]
        nlinarith [sq_nonneg θ]
      have hm_inc : Measurable fun ω : Omega α ↦ ENNReal.ofReal (Real.exp
          ((∑ j, h j * ω.1 t j - ∑ j, h j * ω.1 u j) -
            (∑ j, h j ^ 2 * ω.2 t j - ∑ j, h j ^ 2 * ω.2 u j) / 2)) :=
        ENNReal.measurable_ofReal.comp (Continuous.measurable (by fun_prop))
      have hlin_s : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * (ω.1 t k - ω.1 u k))) ∂Q ≤
          ENNReal.ofReal (Real.exp (1 / 2)) := by
        calc ∫⁻ ω, ENNReal.ofReal (Real.exp (s * (ω.1 t k - ω.1 u k))) ∂Q
            ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (1 / 2)) * ENNReal.ofReal (Real.exp
                ((∑ j, h j * ω.1 t j - ∑ j, h j * ω.1 u j) -
                  (∑ j, h j ^ 2 * ω.2 t j - ∑ j, h j ^ 2 * ω.2 u j) / 2)) ∂Q := by
              refine lintegral_mono_ae (hA_le.mono fun ω hω ↦ ?_)
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
              rw [show ∑ j, h j * ω.1 t j - ∑ j, h j * ω.1 u j = s * (ω.1 t k - ω.1 u k) by
                simp [h, Pi.single_apply, Finset.sum_ite_eq', mul_sub]]
              linarith
          _ = ENNReal.ofReal (Real.exp (1 / 2)) := by
              rw [lintegral_const_mul _ hm_inc, hlin, mul_one]
      have hint : Integrable (fun ω : Omega α ↦ Real.exp (s * (ω.1 t k - ω.1 u k))) Q := by
        refine ⟨(Continuous.measurable (by fun_prop)).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral, show (fun ω : Omega α ↦ ‖Real.exp (s * (ω.1 t k - ω.1 u k))‖ₑ) =
            fun ω ↦ ENNReal.ofReal (Real.exp (s * (ω.1 t k - ω.1 u k))) by
          ext ω; rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le]]
        exact hlin_s.trans_lt ENNReal.ofReal_lt_top
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)] at hlin_s
      exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 hlin_s⟩
    obtain ⟨hp_int, hp_le⟩ := hexp_bd θ (abs_of_pos hθ)
    obtain ⟨hm_int, hm_le⟩ := hexp_bd (-θ) (by rw [abs_neg, abs_of_pos hθ])
    have h4_le : ∀ ω : Omega α, (ω.1 t k - ω.1 u k) ^ 4 ≤ 24 * d ^ 2 *
        (Real.exp (θ * (ω.1 t k - ω.1 u k)) + Real.exp (-θ * (ω.1 t k - ω.1 u k))) := fun ω ↦ by
      set y := θ * (ω.1 t k - ω.1 u k)
      have hpow4 : |y| ^ 4 / 24 ≤ Real.exp |y| := by
        simpa [Nat.factorial] using Real.pow_div_factorial_le_exp |y| (abs_nonneg y) 4
      have hexp_abs : Real.exp |y| ≤ Real.exp y + Real.exp (-y) := by
        rcases le_total 0 y with hy | hy
        · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-y)]
        · rw [abs_of_nonpos hy]; linarith [Real.exp_pos y]
      have hy_val : (ω.1 t k - ω.1 u k) ^ 4 = d ^ 2 * |y| ^ 4 := by
        have h1 : y ^ 4 = (θ ^ 2) ^ 2 * (ω.1 t k - ω.1 u k) ^ 4 := by simp only [y]; ring
        have h2 : y ^ 4 = |y| ^ 4 := by
          rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, ← sq_abs y]; ring
        rw [← h2, h1, ← mul_assoc, ← mul_pow, mul_comm d (θ ^ 2), hθ2, one_pow, one_mul]
      rw [hy_val]
      rw [show Real.exp (-y) = Real.exp (-θ * (ω.1 t k - ω.1 u k)) by simp [y]] at hexp_abs
      nlinarith
    have hdom := (hp_int.add hm_int).const_mul (24 * d ^ 2)
    have h4_int : Integrable (fun ω : Omega α ↦ (ω.1 t k - ω.1 u k) ^ 4) Q :=
      hdom.mono' (Continuous.measurable (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact h4_le ω)
    refine ⟨h4_int, ?_⟩
    calc ∫ ω, (ω.1 t k - ω.1 u k) ^ 4 ∂Q
        ≤ ∫ ω, 24 * d ^ 2 * (Real.exp (θ * (ω.1 t k - ω.1 u k)) +
            Real.exp (-θ * (ω.1 t k - ω.1 u k))) ∂Q := integral_mono h4_int hdom h4_le
      _ = 24 * d ^ 2 * ((∫ ω, Real.exp (θ * (ω.1 t k - ω.1 u k)) ∂Q) +
            ∫ ω, Real.exp (-θ * (ω.1 t k - ω.1 u k)) ∂Q) := by
          rw [integral_const_mul, integral_add hp_int hm_int]
      _ ≤ 24 * d ^ 2 * (Real.exp (1 / 2) + Real.exp (1 / 2)) := by gcongr
      _ = 48 * Real.exp (1 / 2) * d ^ 2 := by ring

end Incognita.P001
