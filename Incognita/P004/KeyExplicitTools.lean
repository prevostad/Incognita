/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.KeyExpect
public import Incognita.P004.MomentsDual

/-! # P004, Proposition `prop:key`: tools for the explicit bound (`eq:gammabound`)

Tools of Steps 3–6 of the proof of [INC-P004, Proposition `prop:key`] with the paper's constants,
under the law `P^ℕ` of an i.i.d. sequence of law `P ∈ 𝒮`, for an exponent `γ > 1` with
`φ(γ) = E_P((1 - X)/(1 - μ))^γ ≤ 1` and `θ = 1 - 1/γ`. Write `Y = (μ - X)⁺`, `w = E Y²` and
`A_s = s e ∑_{k ≤ 2s} ∏_{l<s} (1 - λ_k (X_l - μ))` (the grid bound of `w_s`).

* `lintegral_indicator_gridSum_le`: `E[A_s 1_E] ≤ s e (2s + 1) ℙ(E)^θ` (Hölder, as in
  [INC-P004, Lemma `lem:moments`(b)]; the factor `2s + 1` instead of `(2s + 1)^{1/γ}` is enough).
* `lintegral_indicator_gridSum_le_bound`: if `ℙ(E) ≤ (m/s)^{k₀}` for `s ≥ m` and `k₀ θ ≥ 4`, then
  `E[A_s 1_E] ≤ e s (2s + 1)` for `s < m` and `≤ 3e m⁴/s²` for `s ≥ m`;
  `tsum_bound_le` sums these over `s ≥ 1` (Steps 5 and 6).
* `measure_card_bigJumps_le`: `ℙ(at least k of the first s values have Y > t) ≤ (s w/t²)^k`
  (Step 5, Chebyshev).
* `lintegral_bigJumps_Ico_eq`, `sum_choose_mul_pow_le_C₂`: the expectation of the terms with
  `2 ≤ k < k₀` big jumps and its bound `C₂ s e_s²` (Step 4).
* `tsum_ofReal_ite_le_max`: `∑_{l ≥ 0} y 1{β(l+1) < y} ≤ (y⁺)²/β` (Step 3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset

open scoped ENNReal

namespace Incognita.P004

open Incognita.StochasticBandits

variable {P : Measure ℝ} {μ : ℝ}

/-- **Hölder's inequality for one grid point** [INC-P004, proof of Lemma `lem:moments`(b),
Step 3]: for `P ∈ 𝒮`, `μ < 1`, `γ > 1` with `φ(γ) ≤ 1`, `λ ∈ [0, 1/(1-μ)]` and a measurable
event `E` of the canonical space, `E[∏_{l<s} (1 - λ(X_l - μ)) 1_E] ≤ ℙ(E)^{1 - 1/γ}`
(`lintegral_indicator_prod_le_of_lintegral`), since
`f(λ) = E_P (1 - λ(X - μ))^γ ≤ max {1, φ(γ)} = 1` (`lintegral_ofReal_one_sub_mul_rpow_le`). -/
lemma lintegral_indicator_prod_le_rpow (hP : P ∈ semiBoundedLaws) (hμ : μ < 1) {γ : ℝ}
    (hγ : 1 < γ) (hφ : ∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P ≤ 1)
    {E : Set (ℕ → ℝ)} (hE : MeasurableSet E) {lam : ℝ} (hlam : lam ∈ Icc 0 (1 / (1 - μ)))
    (s : ℕ) :
    ∫⁻ x, E.indicator (fun x ↦ ∏ l ∈ range s, ENNReal.ofReal (1 - lam * (x l - μ))) x
        ∂(Measure.infinitePi fun _ : ℕ ↦ P) ≤
      (Measure.infinitePi (fun _ : ℕ ↦ P) E) ^ (1 - 1 / γ) := by
  have := hP.1
  have hγ0 : 0 < γ := by linarith
  have hθ0 : 0 < 1 - 1 / γ := by rw [sub_pos, div_lt_one hγ0]; exact hγ
  have hθ1 : 1 - 1 / γ < 1 := by
    have : 0 < 1 / γ := by positivity
    linarith
  refine lintegral_indicator_prod_le_of_lintegral hθ0 hθ1 ?_ hE s
  rw [sub_sub_cancel, one_div, inv_inv]
  exact (lintegral_ofReal_one_sub_mul_rpow_le hP hμ hγ.le hlam).trans (max_le le_rfl hφ)

/-- **The grid bound on an event** [INC-P004, proof of Proposition `prop:key`, Steps 5–6]: with
`A_s = s e ∑_{k ≤ 2s} ∏_{l<s} (1 - λ_k (X_l - μ))`, `E[A_s 1_E] ≤ s e (2s + 1) ℙ(E)^{1 - 1/γ}`
(`lintegral_indicator_prod_le_rpow` at each grid point). -/
lemma lintegral_indicator_gridSum_le (hP : P ∈ semiBoundedLaws) (hμ : μ < 1) {γ : ℝ}
    (hγ : 1 < γ) (hφ : ∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P ≤ 1)
    {E : Set (ℕ → ℝ)} (hE : MeasurableSet E) (s : ℕ) :
    ∫⁻ x, E.indicator (fun x ↦ ENNReal.ofReal (s * Real.exp 1) * ∑ k ∈ range (2 * s + 1),
        ∏ l ∈ range s, ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (x l - μ))) x
        ∂(Measure.infinitePi fun _ : ℕ ↦ P) ≤
      ENNReal.ofReal (s * Real.exp 1 * (2 * s + 1)) *
        (Measure.infinitePi (fun _ : ℕ ↦ P) E) ^ (1 - 1 / γ) := by
  have hc : 0 < 1 - μ := by linarith
  set f : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun k x ↦
    ∏ l ∈ range s, ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (x l - μ)) with hf
  have hfm : ∀ k, Measurable (f k) := fun k ↦
    Finset.measurable_prod _ fun l _ ↦ (by fun_prop : Measurable fun y : ℝ ↦
      ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (y - μ))).comp (measurable_pi_apply l)
  have heq : (fun x ↦ E.indicator (fun x ↦ ENNReal.ofReal (s * Real.exp 1) *
      ∑ k ∈ range (2 * s + 1), f k x) x) =
      fun x ↦ ENNReal.ofReal (s * Real.exp 1) * ∑ k ∈ range (2 * s + 1), E.indicator (f k) x := by
    ext x
    by_cases hx : x ∈ E <;> simp [hx]
  rw [heq, lintegral_const_mul _ (Finset.measurable_sum _ fun k _ ↦ (hfm k).indicator hE),
    lintegral_finsetSum _ fun k _ ↦ (hfm k).indicator hE]
  calc ENNReal.ofReal (s * Real.exp 1) * ∑ k ∈ range (2 * s + 1),
        ∫⁻ x, E.indicator (f k) x ∂(Measure.infinitePi fun _ : ℕ ↦ P)
      ≤ ENNReal.ofReal (s * Real.exp 1) * ∑ _k ∈ range (2 * s + 1),
          (Measure.infinitePi (fun _ : ℕ ↦ P) E) ^ (1 - 1 / γ) := by
        gcongr with k hk
        exact lintegral_indicator_prod_le_rpow hP hμ hγ hφ hE
          (grid_mem_Icc hc (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) s
    _ = _ := by
        rw [Finset.sum_const, card_range, nsmul_eq_mul, ← mul_assoc, natCast_two_mul_add_one,
          ← ENNReal.ofReal_mul (by positivity)]

/-- **The two regimes of `s`** [INC-P004, proof of Proposition `prop:key`, Steps 5–6]: if
`ℙ(E) ≤ (m/s)^{k₀}` whenever `s ≥ m`, and `k₀ (1 - 1/γ) ≥ 4`, then `E[A_s 1_E]` is at most
`e s (2s + 1)` for `s < m` and `3e m⁴/s²` for `s ≥ m`, since `(m/s)^{k₀ θ} ≤ (m/s)^4` and
`2s + 1 ≤ 3s`. -/
lemma lintegral_indicator_gridSum_le_bound (hP : P ∈ semiBoundedLaws) (hμ : μ < 1) {γ : ℝ}
    (hγ : 1 < γ) (hφ : ∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P ≤ 1)
    {k₀ : ℕ} (hk₀ : 4 ≤ k₀ * (1 - 1 / γ)) {m : ℝ} (hm : 0 ≤ m) {s : ℕ} (hs : 1 ≤ s)
    {E : Set (ℕ → ℝ)} (hE : MeasurableSet E)
    (hPE : m ≤ s → Measure.infinitePi (fun _ : ℕ ↦ P) E ≤ ENNReal.ofReal ((m / s) ^ k₀)) :
    ∫⁻ x, E.indicator (fun x ↦ ENNReal.ofReal (s * Real.exp 1) * ∑ k ∈ range (2 * s + 1),
        ∏ l ∈ range s, ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (x l - μ))) x
        ∂(Measure.infinitePi fun _ : ℕ ↦ P) ≤
      ENNReal.ofReal (if (s : ℝ) < m then Real.exp 1 * s * (2 * s + 1)
        else 3 * Real.exp 1 * m ^ 4 / s ^ 2) := by
  have := hP.1
  have hγ0 : 0 < γ := by linarith
  have hθ0 : 0 ≤ 1 - 1 / γ := by
    rw [sub_nonneg, div_le_one hγ0]; exact hγ.le
  have hθ1 : 1 - 1 / γ ≤ 1 := by
    have : 0 ≤ 1 / γ := by positivity
    linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  refine (lintegral_indicator_gridSum_le hP hμ hγ hφ hE s).trans ?_
  split_ifs with hsm
  · calc ENNReal.ofReal (s * Real.exp 1 * (2 * s + 1)) *
          (Measure.infinitePi (fun _ : ℕ ↦ P) E) ^ (1 - 1 / γ)
        ≤ ENNReal.ofReal (s * Real.exp 1 * (2 * s + 1)) * 1 := by
          gcongr
          exact ENNReal.rpow_le_one prob_le_one hθ0
      _ = _ := by rw [mul_one]; ring_nf
  · push Not at hsm
    set r := m / s with hr
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := (div_le_one hs0).2 hsm
    have hPr : (Measure.infinitePi (fun _ : ℕ ↦ P) E) ^ (1 - 1 / γ) ≤ ENNReal.ofReal (r ^ 4) := by
      calc (Measure.infinitePi (fun _ : ℕ ↦ P) E) ^ (1 - 1 / γ)
          ≤ ENNReal.ofReal (r ^ k₀) ^ (1 - 1 / γ) := ENNReal.rpow_le_rpow (hPE hsm) hθ0
        _ = ENNReal.ofReal (r ^ ((k₀ : ℝ) * (1 - 1 / γ))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0, ← Real.rpow_natCast,
              ← Real.rpow_mul hr0]
        _ ≤ ENNReal.ofReal (r ^ 4) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [show (r ^ 4 : ℝ) = r ^ ((4 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
            exact Real.rpow_le_rpow_of_exponent_ge' hr0 hr1 (by norm_num) (by exact_mod_cast hk₀)
    calc ENNReal.ofReal (s * Real.exp 1 * (2 * s + 1)) *
          (Measure.infinitePi (fun _ : ℕ ↦ P) E) ^ (1 - 1 / γ)
        ≤ ENNReal.ofReal (s * Real.exp 1 * (2 * s + 1)) * ENNReal.ofReal (r ^ 4) := by gcongr
      _ = ENNReal.ofReal (s * Real.exp 1 * (2 * s + 1) * r ^ 4) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
          rw [hr, div_pow, le_div_iff₀ (by positivity)]
          have : s * Real.exp 1 * (2 * s + 1) * (m ^ 4 / s ^ 4) * s ^ 2 =
              Real.exp 1 * m ^ 4 * ((2 * s + 1) / s) := by
            field_simp
          rw [this]
          have h3 : (2 * s + 1) / (s : ℝ) ≤ 3 := by
            rw [div_le_iff₀ hs0]; linarith
          have : 0 ≤ Real.exp 1 * m ^ 4 := by positivity
          nlinarith

/-- **The sum over `s`** [INC-P004, proof of Proposition `prop:key`, Steps 5–6]:
`∑_{s ≥ 1} b_s ≤ e ∑_{1 ≤ s < m} s(2s + 1) + 6e m³`, where `b_s = e s (2s + 1)` for `s < m` and
`b_s = 3e m⁴/s²` for `s ≥ m`, since `∑_{s ≥ N} 1/s² ≤ 2/N` for `N = max {1, ⌈m⌉}` and
`m⁴/N ≤ m³`. -/
lemma tsum_bound_le {m : ℝ} (hm : 0 ≤ m) :
    ∑' s : ℕ, ENNReal.ofReal (if ((s + 1 : ℕ) : ℝ) < m then
        Real.exp 1 * ((s + 1 : ℕ) : ℝ) * (2 * ((s + 1 : ℕ) : ℝ) + 1)
        else 3 * Real.exp 1 * m ^ 4 / ((s + 1 : ℕ) : ℝ) ^ 2) ≤
      ENNReal.ofReal (Real.exp 1 * ∑ s ∈ Finset.Ico 1 ⌈m⌉₊, (s : ℝ) * (2 * s + 1) +
        6 * Real.exp 1 * m ^ 3) := by
  set b : ℕ → ℝ := fun s ↦ if (s : ℝ) < m then Real.exp 1 * s * (2 * s + 1)
    else 3 * Real.exp 1 * m ^ 4 / s ^ 2 with hb
  have hb0 : ∀ s, 0 ≤ b s := fun s ↦ by simp only [hb]; split_ifs <;> positivity
  set N := max 1 ⌈m⌉₊ with hN
  have hN1 : 1 ≤ N := le_max_left _ _
  refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ hb0 (s + 1)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hshift : ∑ s ∈ range n, b (s + 1) = ∑ s ∈ Finset.Ico 1 (n + 1), b s := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (f := b) (c := 1)]
  rw [hshift]
  -- split at `N`
  have hsplit : ∑ s ∈ Finset.Ico 1 (n + 1), b s ≤
      ∑ s ∈ Finset.Ico 1 ⌈m⌉₊, b s + ∑ s ∈ Finset.Ico N (n + 1), b s := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (n + 1)) (fun s ↦ s < ⌈m⌉₊)]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) fun s _ _ ↦ hb0 s)
      (Finset.sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) fun s _ _ ↦ hb0 s)
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hs ⊢; omega
    · simp only [Finset.mem_filter, Finset.mem_Ico, hN] at hs ⊢; omega
  refine hsplit.trans (add_le_add ?_ ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs' : (s : ℝ) < m := Nat.lt_ceil.1 (Finset.mem_Ico.1 hs).2
    simp only [hb, hs', ↓reduceIte]
    ring_nf
    exact le_rfl
  · have hle : ∀ s ∈ Finset.Ico N (n + 1), b s = 3 * Real.exp 1 * m ^ 4 * ((s : ℝ) ^ 2)⁻¹ := by
      intro s hs
      have hNs : ⌈m⌉₊ ≤ s := (le_max_right 1 ⌈m⌉₊).trans (Finset.mem_Ico.1 hs).1
      have hs' : ¬ (s : ℝ) < m := by
        rw [not_lt]
        exact (Nat.le_ceil m).trans (by exact_mod_cast hNs)
      simp only [hb, hs', ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl hle, ← Finset.mul_sum]
    have hIoo : Finset.Ico N (n + 1) = Finset.Ioo (N - 1) (n + 1) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_Ioo]; omega
    have htail : ∑ s ∈ Finset.Ico N (n + 1), ((s : ℝ) ^ 2)⁻¹ ≤ 2 / N := by
      rw [hIoo]
      refine (sum_Ioo_inv_sq_le (N - 1) (n + 1)).trans (le_of_eq ?_)
      rw [Nat.cast_sub hN1, Nat.cast_one, sub_add_cancel]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hmN : m ≤ N := (Nat.le_ceil m).trans (by exact_mod_cast le_max_right 1 ⌈m⌉₊)
    calc 3 * Real.exp 1 * m ^ 4 * ∑ s ∈ Finset.Ico N (n + 1), ((s : ℝ) ^ 2)⁻¹
        ≤ 3 * Real.exp 1 * m ^ 4 * (2 / N) := by gcongr
      _ ≤ 6 * Real.exp 1 * m ^ 3 := by
          rw [show 3 * Real.exp 1 * m ^ 4 * (2 / N) = 6 * Real.exp 1 * m ^ 3 * (m / N) by ring]
          have : m / N ≤ 1 := (div_le_one hN0).2 hmN
          have : 0 ≤ 6 * Real.exp 1 * m ^ 3 := by positivity
          nlinarith [div_nonneg hm hN0.le]

/-- **Many big jumps** [INC-P004, proof of Proposition `prop:key`, Step 5]: for `t > 0`, the
probability that at least `k` of `X_0, …, X_{s-1}` have `μ - X_l > t` is at most `(s w/t²)^k`,
with `w = E((μ - X)⁺)²`: by a union bound over the `C(s, k) ≤ s^k` sets of `k` indices,
independence, and Chebyshev's inequality `ℙ(μ - X > t) ≤ w/t²`. -/
lemma measure_card_bigJumps_le [IsProbabilityMeasure P]
    (h2 : Integrable (fun y ↦ max (μ - y) 0 ^ 2) P) {t : ℝ} (ht : 0 < t) (s k : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ P) {x | k ≤ ((range s).filter fun l ↦ t < μ - x l).card} ≤
      ENNReal.ofReal ((s * (∫ y, max (μ - y) 0 ^ 2 ∂P) / t ^ 2) ^ k) := by
  set w := ∫ y, max (μ - y) 0 ^ 2 ∂P with hw
  have hw0 : 0 ≤ w := integral_nonneg fun y ↦ sq_nonneg _
  set A : Set ℝ := {y | t < μ - y} with hA
  have hAm : MeasurableSet A :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_id)
  set h : ℝ → ℝ≥0∞ := A.indicator 1 with hh
  have hhm : Measurable h := measurable_one.indicator hAm
  -- Chebyshev
  have hPA : P A ≤ ENNReal.ofReal (w / t ^ 2) := by
    have hm : Measurable fun y : ℝ ↦ ENNReal.ofReal (max (μ - y) 0 ^ 2) := by fun_prop
    have hmk := mul_meas_ge_le_lintegral₀ (μ := P) hm.aemeasurable (ENNReal.ofReal (t ^ 2))
    rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun y ↦ sq_nonneg _), ← hw] at hmk
    have hsub : A ⊆ {y | ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal (max (μ - y) 0 ^ 2)} := by
      intro y hy
      simp only [hA, Set.mem_ofPred_eq] at hy ⊢
      refine ENNReal.ofReal_le_ofReal ?_
      have : t ≤ max (μ - y) 0 := hy.le.trans (le_max_left _ _)
      nlinarith
    have ht2 : 0 < ENNReal.ofReal (t ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
    calc P A ≤ P {y | ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal (max (μ - y) 0 ^ 2)} :=
          measure_mono hsub
      _ ≤ ENNReal.ofReal w / ENNReal.ofReal (t ^ 2) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl ht2.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          exact hmk
      _ = ENNReal.ofReal (w / t ^ 2) := (ENNReal.ofReal_div_of_pos (by positivity)).symm
  -- the union bound
  set F : (ℕ → ℝ) → ℝ≥0∞ := fun x ↦ ∑ B ∈ powersetCard k (range s), ∏ l ∈ B, h (x l) with hF
  have hFm : Measurable F := Finset.measurable_sum _ fun B _ ↦
    Finset.measurable_prod _ fun l _ ↦ hhm.comp (measurable_pi_apply l)
  have hsub : {x : ℕ → ℝ | k ≤ ((range s).filter fun l ↦ t < μ - x l).card} ⊆ {x | 1 ≤ F x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hx
    have hB1 : ∏ l ∈ B, h (x l) = 1 := by
      refine Finset.prod_eq_one fun l hl ↦ ?_
      have : t < μ - x l := (Finset.mem_filter.1 (hBsub hl)).2
      simp [hh, hA, this]
    rw [← hB1]
    exact Finset.single_le_sum (f := fun B : Finset ℕ ↦ ∏ l ∈ B, h (x l)) (fun _ _ ↦ zero_le)
      (Finset.mem_powersetCard.2 ⟨hBsub.trans (Finset.filter_subset _ _), hBcard⟩)
  have hFint : ∫⁻ x, F x ∂(Measure.infinitePi fun _ : ℕ ↦ P) = (s.choose k : ℝ≥0∞) * P A ^ k := by
    rw [hF]
    dsimp only
    rw [lintegral_finsetSum (powersetCard k (range s)) fun B _ ↦
      (Finset.measurable_prod B fun l _ ↦ hhm.comp (measurable_pi_apply l) :
        Measurable fun x : ℕ → ℝ ↦ ∏ l ∈ B, h (x l))]
    have hB : ∀ B ∈ powersetCard k (range s),
        ∫⁻ x, ∏ l ∈ B, h (x l) ∂(Measure.infinitePi fun _ : ℕ ↦ P) = P A ^ k := by
      intro B hB
      rw [lintegral_prod_infinitePi hhm, (Finset.mem_powersetCard.1 hB).2, hh,
        lintegral_indicator_one hAm]
    rw [Finset.sum_congr rfl hB, Finset.sum_const, Finset.card_powersetCard, Finset.card_range,
      nsmul_eq_mul]
  calc Measure.infinitePi (fun _ : ℕ ↦ P) {x | k ≤ ((range s).filter fun l ↦ t < μ - x l).card}
      ≤ Measure.infinitePi (fun _ : ℕ ↦ P) {x | 1 ≤ F x} := measure_mono hsub
    _ ≤ ∫⁻ x, F x ∂(Measure.infinitePi fun _ : ℕ ↦ P) := by
        simpa using mul_meas_ge_le_lintegral₀ hFm.aemeasurable 1
    _ ≤ (s.choose k : ℝ≥0∞) * ENNReal.ofReal (w / t ^ 2) ^ k := by rw [hFint]; gcongr
    _ ≤ ENNReal.ofReal ((s : ℝ) ^ k) * ENNReal.ofReal (w / t ^ 2) ^ k := by
        gcongr
        rw [← ENNReal.ofReal_natCast, ← Nat.cast_pow]
        exact ENNReal.ofReal_le_ofReal (by exact_mod_cast Nat.choose_le_pow s k)
    _ = ENNReal.ofReal ((s * w / t ^ 2) ^ k) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
          mul_div_assoc]

/-- **The expectation of the terms with `2 ≤ k < k₀` big jumps** [INC-P004, proof of Proposition
`prop:key`, Step 4]: by independence, `E ∏_{l ∈ B} (C/s) a(X_l) = ((C/s) E a)^{|B|}`, and there are
`C(s, k)` sets `B ⊆ [0, s)` of size `k`. Here `a` is any measurable function with `E a⁺ = ε`. -/
lemma lintegral_bigJumps_Ico_eq [IsProbabilityMeasure P] {s k₀ : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {a : ℝ → ℝ} (ha : Measurable a) {ε : ℝ} (hε : 0 ≤ ε)
    (haε : ∫⁻ y, ENNReal.ofReal (a y) ∂P = ENNReal.ofReal ε) :
    ∫⁻ x, ∑ k ∈ Finset.Ico 2 k₀, ∑ B ∈ powersetCard k (range s), ENNReal.ofReal s *
        ∏ l ∈ B, ENNReal.ofReal (C / s * a (x l)) ∂(Measure.infinitePi fun _ : ℕ ↦ P) =
      ENNReal.ofReal (s * ∑ k ∈ Finset.Ico 2 k₀, (s.choose k : ℝ) * (C / s * ε) ^ k) := by
  have hm : Measurable fun y ↦ ENNReal.ofReal (C / s * a y) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul ha)
  have hmP : ∀ B : Finset ℕ, Measurable fun x : ℕ → ℝ ↦ ∏ l ∈ B, ENNReal.ofReal (C / s * a (x l)) :=
    fun B ↦ Finset.measurable_prod B fun l _ ↦ hm.comp (measurable_pi_apply l)
  have hmB : ∀ B : Finset ℕ, Measurable fun x : ℕ → ℝ ↦
      ENNReal.ofReal s * ∏ l ∈ B, ENNReal.ofReal (C / s * a (x l)) := fun B ↦ (hmP B).const_mul _
  have hfac : ∫⁻ y, ENNReal.ofReal (C / s * a y) ∂P = ENNReal.ofReal (C / s * ε) := by
    simp_rw [ENNReal.ofReal_mul (show 0 ≤ C / s by positivity)]
    rw [lintegral_const_mul _
      (show Measurable fun y ↦ ENNReal.ofReal (a y) from ENNReal.measurable_ofReal.comp ha), haε,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_finsetSum _ fun k _ ↦ Finset.measurable_sum _ fun B _ ↦ hmB B,
    ENNReal.ofReal_mul (Nat.cast_nonneg s), ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lintegral_finsetSum _ fun B _ ↦ hmB B]
  have hB : ∀ B ∈ powersetCard k (range s),
      ∫⁻ x, ENNReal.ofReal s * ∏ l ∈ B, ENNReal.ofReal (C / s * a (x l))
        ∂(Measure.infinitePi fun _ : ℕ ↦ P) =
      ENNReal.ofReal s * ENNReal.ofReal ((C / s * ε) ^ k) := by
    intro B hB
    rw [lintegral_const_mul _ (hmP B), lintegral_prod_infinitePi hm,
      (mem_powersetCard.1 hB).2, hfac, ENNReal.ofReal_pow (by positivity)]
  rw [Finset.sum_congr rfl hB, Finset.sum_const, card_powersetCard, card_range, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity)]
  simp only [ENNReal.ofReal_natCast]
  ring

/-- **The combinatorial bound of Step 4** [INC-P004, proof of Proposition `prop:key`]: for
`0 ≤ ε ≤ y₁`, `C₁ ≥ 0` and `k₀ ≥ 3`,
`s ∑_{2 ≤ k < k₀} C(s, k) (C₁ ε/s)^k ≤ C₂ s ε²` with
`C₂ = C₁²/2 + ∑_{3 ≤ k < k₀} C₁^k y₁^{k-2}/k!`, since `C(s, k) ≤ s^k/k!` and
`ε^k ≤ ε² y₁^{k-2}`. -/
lemma sum_choose_mul_pow_le_C₂ {s k₀ : ℕ} (hs : 1 ≤ s) (hk₀ : 3 ≤ k₀) {C₁ ε y₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hε : 0 ≤ ε) (hεy : ε ≤ y₁) :
    (s : ℝ) * ∑ k ∈ Finset.Ico 2 k₀, (s.choose k : ℝ) * (C₁ / s * ε) ^ k ≤
      (C₁ ^ 2 / 2 + ∑ k ∈ Finset.Ico 3 k₀, C₁ ^ k * y₁ ^ (k - 2) / k.factorial) * s * ε ^ 2 := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hterm : ∀ k : ℕ, (s.choose k : ℝ) * (C₁ / s * ε) ^ k ≤ C₁ ^ k * ε ^ k / k.factorial := by
    intro k
    have hch : (s.choose k : ℝ) ≤ (s : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k s
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    calc (s.choose k : ℝ) * (C₁ / s * ε) ^ k ≤ (s : ℝ) ^ k / k.factorial * (C₁ / s * ε) ^ k := by
          gcongr
      _ = C₁ ^ k * ε ^ k / k.factorial := by
          rw [mul_pow, div_pow]
          field_simp
  have hsplit : Finset.Ico 2 k₀ = insert 2 (Finset.Ico 3 k₀) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have h2 : (2 : ℕ) ∉ Finset.Ico 3 k₀ := by simp
  have hpow : ∀ k ∈ Finset.Ico 3 k₀, C₁ ^ k * ε ^ k / k.factorial ≤
      C₁ ^ k * y₁ ^ (k - 2) / k.factorial * ε ^ 2 := by
    intro k hk
    have hk3 : 2 ≤ k := by have := (Finset.mem_Ico.1 hk).1; omega
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have hεk : ε ^ k = ε ^ (k - 2) * ε ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hk3]
    rw [hεk, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hfac]
    have : ε ^ (k - 2) ≤ y₁ ^ (k - 2) := pow_le_pow_left₀ hε hεy _
    have : 0 ≤ C₁ ^ k := pow_nonneg hC₁ k
    have : 0 ≤ ε ^ 2 := sq_nonneg ε
    calc C₁ ^ k * (ε ^ (k - 2) * ε ^ 2) = C₁ ^ k * ε ^ (k - 2) * ε ^ 2 := by ring
      _ ≤ C₁ ^ k * y₁ ^ (k - 2) * ε ^ 2 := by gcongr
  calc (s : ℝ) * ∑ k ∈ Finset.Ico 2 k₀, (s.choose k : ℝ) * (C₁ / s * ε) ^ k
      ≤ s * ∑ k ∈ Finset.Ico 2 k₀, C₁ ^ k * ε ^ k / k.factorial := by
        gcongr with k hk; exact hterm k
    _ = s * (C₁ ^ 2 * ε ^ 2 / 2 + ∑ k ∈ Finset.Ico 3 k₀, C₁ ^ k * ε ^ k / k.factorial) := by
        rw [hsplit, Finset.sum_insert h2]
        norm_num
    _ ≤ s * (C₁ ^ 2 * ε ^ 2 / 2 +
          ∑ k ∈ Finset.Ico 3 k₀, C₁ ^ k * y₁ ^ (k - 2) / k.factorial * ε ^ 2) := by
        gcongr with k hk; exact hpow k hk
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- **The count of Step 3** [INC-P004, proof of Proposition `prop:key`], with the positive part:
`∑_{l ≥ 0} y 1{β(l+1) < y} ≤ (y⁺)²/β` (`tsum_ofReal_ite_le`; both sides vanish for `y ≤ 0`). -/
lemma tsum_ofReal_ite_le_max {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    ∑' l : ℕ, ENNReal.ofReal (if β * (l + 1) < y then y else 0) ≤
      ENNReal.ofReal (max y 0 ^ 2 / β) := by
  rcases le_or_gt y 0 with hy | hy
  · have : ∀ l : ℕ, ENNReal.ofReal (if β * (l + 1) < y then y else 0) = 0 := fun l ↦ by
      split_ifs <;> simp [hy]
    simp [this]
  · rw [max_eq_left hy.le]
    exact tsum_ofReal_ite_le hβ y

end Incognita.P004
