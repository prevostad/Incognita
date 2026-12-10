/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.HighBatches
public import LMLExplore.Probability.Moments.Bernstein

/-! # P004: the tools of the proof of `prop:key` that use no run

Three lemmas of [INC-P004, Appendix `sec:proof-key`]:

* `Incognita.P004.bennett` ([INC-P004, Lemma `lem:bennett`]): Bennett's inequality in the form
  `ℙ(∑ ξ_l ≥ x) ≤ (e V / (b x))^{x/b}`, from LMLExplore's Bennett inequality
  `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_neg_mul_log_of_ae_le`;
* `Incognita.P004.grid_max_le` ([INC-P004, Lemma `lem:grid`]): the grid `λ_k = k/(2cs)`,
  `k ≤ 2s`, loses at most a factor `e` on the maximum of `∏ (1 - λ z_l)` over `[0, 1/c]`;
* `Incognita.P004.goodpart_prod_le` ([INC-P004, Lemma `lem:goodpart`]): the product is at most
  `∏_{l ∈ B} max {1, |B| |z_l| / h}` when the part outside `B` sums to at least `h`.

The paper proves Lemma `lem:grid` through the concavity of `λ ↦ log ∏ (1 - λ z_l)` and its tangents
at the grid points; the proof here compares each factor with its value at a neighbouring grid point
(`one_sub_mul_le_of_le_half`, `one_sub_mul_le_of_half_le`): `1 - λ z ≤ (1 + 1/s)(1 - λ' z)`, and
`(1 + 1/s)^s ≤ e` (`Incognita.BatchedBandits.one_add_pow_le_exp`).

The paper proves Lemma `lem:goodpart` for `λ < 1/c` and extends it to `1/c` by continuity; the
factor bound `1 - λ z ≤ exp (-λ z)` holds on the closed interval, so no limit is needed here.
-/

@[expose] public section

open MeasureTheory

namespace Incognita.P004

/-! ### Bennett's inequality -/

/-- [INC-P004, Lemma `lem:bennett`] Let `ξ_1, …, ξ_s` be independent centred random variables with
`ξ_l ≤ b` almost surely for some `b > 0`, and `∑_l E ξ_l² ≤ V` for some `V > 0`. Then, for every
`x > 0`, `ℙ(∑_l ξ_l ≥ x) ≤ (e V / (b x))^{x/b}`. From LMLExplore's Bennett inequality
`ℙ(∑ ξ_l ≥ x) ≤ exp (-(V/b²) ((1 + u) log (1 + u) - u))`, `u = b x / V`, and
`log (1 + u) ≥ log u`, `log (1 + u) ≥ 0`, as in the paper. -/
theorem bennett {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ℙ] {s : ℕ}
    {ξ : Fin s → Ω → ℝ} (hmeas : ∀ l, Measurable (ξ l)) (hind : ProbabilityTheory.iIndepFun ξ ℙ)
    (hcent : ∀ l, ∫ ω, ξ l ω ∂ℙ = 0) {b : ℝ} (hb : 0 < b) (hξb : ∀ l, ∀ᵐ ω ∂ℙ, ξ l ω ≤ b)
    {V : ℝ} (hV : 0 < V) (hVar : ∑ l, ∫⁻ ω, ENNReal.ofReal (ξ l ω ^ 2) ∂ℙ ≤ ENNReal.ofReal V)
    {x : ℝ} (hx : 0 < x) :
    ℙ {ω | x ≤ ∑ l, ξ l ω} ≤ ENNReal.ofReal ((Real.exp 1 * V / (b * x)) ^ (x / b)) := by
  -- the second moments, from the lower integrals
  have hfin : ∀ l, ∫⁻ ω, ENNReal.ofReal (ξ l ω ^ 2) ∂ℙ ≠ ⊤ := fun l ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (fun i _ ↦ zero_le) (Finset.mem_univ l)).trans hVar)
  have hsq : ∀ l, Integrable (fun ω ↦ ξ l ω ^ 2) ℙ := fun l ↦
    ⟨((hmeas l).pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ sq_nonneg _)).2
        (lt_top_iff_ne_top.2 (hfin l))⟩
  have hL2 : ∀ l ∈ Finset.univ, MemLp (ξ l) 2 ℙ := fun l _ ↦
    (memLp_two_iff_integrable_sq (hmeas l).aestronglyMeasurable).2 (hsq l)
  have hv : ∑ l ∈ Finset.univ, ∫ ω, ξ l ω ^ 2 ∂ℙ ≤ V := by
    have h : ∀ l, ∫ ω, ξ l ω ^ 2 ∂ℙ = (∫⁻ ω, ENNReal.ofReal (ξ l ω ^ 2) ∂ℙ).toReal := fun l ↦
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ sq_nonneg _)
        ((hmeas l).pow_const 2).aestronglyMeasurable
    simp_rw [h]
    rw [← ENNReal.toReal_sum fun l _ ↦ hfin l]
    exact ENNReal.toReal_le_of_le_ofReal hV.le hVar
  have hB := hind.measureReal_sum_ge_le_exp_neg_mul_log_of_ae_le hL2 (fun l _ ↦ (hcent l).le) hb
    (fun l _ ↦ hξb l) hv hx.le
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (hB.trans ?_)
  -- the exponent
  set u := b * x / V with hu_def
  have hu : 0 < u := by positivity
  rw [Real.rpow_def_of_pos (by positivity)]
  refine Real.exp_le_exp.2 ?_
  have hlog : Real.log (Real.exp 1 * V / (b * x)) = 1 - Real.log u := by
    have : Real.exp 1 * V / (b * x) = Real.exp 1 / u := by
      rw [hu_def]
      field_simp
    rw [this, Real.log_div (Real.exp_pos 1).ne' hu.ne', Real.log_exp]
  rw [hlog]
  have h1 : Real.log u ≤ Real.log (1 + u) := Real.log_le_log hu (by linarith)
  have h2 : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  have hVu : V / b ^ 2 * u = x / b := by
    rw [hu_def]
    field_simp
  have hk : 0 ≤ V / b ^ 2 := by positivity
  have hxb : 0 ≤ x / b := by positivity
  have hexp : -(V / b ^ 2 * ((1 + u) * Real.log (1 + u) - u)) =
      -(V / b ^ 2) * Real.log (1 + u) - x / b * Real.log (1 + u) + x / b := by
    rw [← hVu]
    ring
  rw [hexp]
  nlinarith [mul_nonneg hxb (sub_nonneg.2 h1), mul_nonneg hk h2]

/-! ### The grid for the dual variable -/

/-- One factor, below `1/(2c)`: for `z ≤ c`, `0 ≤ λ ≤ λ' ≤ 1/(2c)` and `λ' - λ ≤ 1/(2cS)`,
`1 - λ z ≤ (1 + 1/S)(1 - λ' z)`. -/
lemma one_sub_mul_le_of_le_half {c S z lam lam' : ℝ} (hc : 0 < c) (hS : 0 < S) (hz : z ≤ c)
    (h0 : 0 ≤ lam) (hll : lam ≤ lam') (hl' : lam' ≤ 1 / (2 * c))
    (hd : lam' - lam ≤ 1 / (2 * c * S)) :
    1 - lam * z ≤ (1 + 1 / S) * (1 - lam' * z) := by
  rcases le_or_gt z 0 with hz0 | hz0
  · have h1 : 1 - lam * z ≤ 1 - lam' * z := by nlinarith
    have h2 : 0 ≤ 1 - lam' * z := by nlinarith
    have h3 : 0 ≤ 1 / S * (1 - lam' * z) := by positivity
    nlinarith
  · -- `1 - λ z = (1 - λ' z) + (λ' - λ) z` and `(λ' - λ) z ≤ z/(2cS) ≤ (1 - λ' z)/S`
    have hlz : lam' * z ≤ z / (2 * c) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).1 hl') hz0.le
      nlinarith
    have hz2c : z / (2 * c) ≤ 1 - lam' * z := by
      have : z / (2 * c) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hdz : (lam' - lam) * z ≤ z / (2 * c * S) :=
      (mul_le_mul_of_nonneg_right hd hz0.le).trans_eq (by ring)
    have hzS : z / (2 * c * S) ≤ 1 / S * (1 - lam' * z) := by
      rw [show z / (2 * c * S) = 1 / S * (z / (2 * c)) by field_simp]
      exact mul_le_mul_of_nonneg_left hz2c (by positivity)
    nlinarith

/-- One factor, above `1/(2c)`: for `z ≤ c`, `1/(2c) ≤ λ' ≤ λ ≤ 1/c` and `λ - λ' ≤ 1/(2cS)`,
`1 - λ z ≤ (1 + 1/S)(1 - λ' z)`. -/
lemma one_sub_mul_le_of_half_le {c S z lam lam' : ℝ} (hc : 0 < c) (hS : 0 < S) (hz : z ≤ c)
    (hl' : 1 / (2 * c) ≤ lam') (hll : lam' ≤ lam) (hl : lam ≤ 1 / c)
    (hd : lam - lam' ≤ 1 / (2 * c * S)) :
    1 - lam * z ≤ (1 + 1 / S) * (1 - lam' * z) := by
  have hl'0 : 0 < lam' := lt_of_lt_of_le (by positivity) hl'
  rcases le_or_gt 0 z with hz0 | hz0
  · have h1 : 1 - lam * z ≤ 1 - lam' * z := by nlinarith
    have h2 : 0 ≤ 1 - lam' * z := by
      have : lam' * z ≤ 1 := by
        have hlc : lam' * c ≤ 1 := by
          exact (le_div_iff₀ hc).1 (hll.trans hl)
        nlinarith
      linarith
    have h3 : 0 ≤ 1 / S * (1 - lam' * z) := by positivity
    nlinarith
  · -- `1 - λ z = (1 - λ' z) + (λ - λ') |z|` and `(λ - λ') |z| ≤ |z|/(2cS) ≤ (1 - λ' z)/S`
    have hz2c : -z / (2 * c) ≤ 1 - lam' * z := by
      have : -z / (2 * c) ≤ lam' * -z := by
        rw [div_le_iff₀ (by positivity)]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c)).1 hl'
        nlinarith
      linarith
    have hdz : (lam - lam') * -z ≤ -z / (2 * c * S) :=
      (mul_le_mul_of_nonneg_right hd (by linarith)).trans_eq (by ring)
    have hzS : -z / (2 * c * S) ≤ 1 / S * (1 - lam' * z) := by
      rw [show -z / (2 * c * S) = 1 / S * (-z / (2 * c)) by field_simp]
      exact mul_le_mul_of_nonneg_left hz2c (by positivity)
    nlinarith

/-- [INC-P004, Lemma `lem:grid`] Let `c > 0`, `s ≥ 1`, `z_1, …, z_s ≤ c`,
`Q(λ) = ∏_{l=1}^s (1 - λ z_l)` for `λ ∈ [0, 1/c]`, and `λ_k = k/(2cs)` for `k = 0, …, 2s`. Then
`max_{λ ∈ [0, 1/c]} Q(λ) ≤ e max_{0 ≤ k ≤ 2s} Q(λ_k)`, written pointwise. Below `1/(2c)` the grid
point is the next one, `k = ⌈2csλ⌉`; above, the previous one, `k = ⌊2csλ⌋`; each factor grows by
at most `1 + 1/s` (`one_sub_mul_le_of_le_half`, `one_sub_mul_le_of_half_le`), and
`(1 + 1/s)^s ≤ e^{(1/s) s} = e` (`Incognita.BatchedBandits.one_add_pow_le_exp`). -/
theorem grid_max_le {c : ℝ} (hc : 0 < c) {s : ℕ} (hs : 1 ≤ s)
    {z : Fin s → ℝ} (hz : ∀ l, z l ≤ c) :
    ∀ lam ∈ Set.Icc 0 (1 / c), ∃ k : ℕ, k ≤ 2 * s ∧
      ∏ l, (1 - lam * z l) ≤ Real.exp 1 * ∏ l, (1 - k / (2 * c * s) * z l) := by
  intro lam ⟨h0, h1⟩
  have hS : (0 : ℝ) < s := by exact_mod_cast hs
  have h2cs : 0 < 2 * c * s := by positivity
  -- a grid point `λ'` with every factor bounded by `(1 + 1/s)` times its value at `λ'`
  suffices H : ∃ k : ℕ, k ≤ 2 * s ∧ 0 ≤ (k : ℝ) / (2 * c * s) ∧ (k : ℝ) / (2 * c * s) ≤ 1 / c ∧
      ∀ l, 1 - lam * z l ≤ (1 + 1 / (s : ℝ)) * (1 - k / (2 * c * s) * z l) by
    obtain ⟨k, hk, hk0, hk1, hfac⟩ := H
    refine ⟨k, hk, ?_⟩
    have hnn : ∀ l, 0 ≤ 1 - (k : ℝ) / (2 * c * s) * z l := fun l ↦ by
      rcases le_or_gt 0 (z l) with hz0 | hz0
      · have : (k : ℝ) / (2 * c * s) * z l ≤ 1 / c * c :=
          mul_le_mul hk1 (hz l) hz0 (by positivity)
        rw [one_div_mul_cancel hc.ne'] at this
        linarith
      · nlinarith
    have hnn' : ∀ l, 0 ≤ 1 - lam * z l := fun l ↦ by
      rcases le_or_gt 0 (z l) with hz0 | hz0
      · have : lam * z l ≤ 1 / c * c := mul_le_mul h1 (hz l) hz0 (by positivity)
        rw [one_div_mul_cancel hc.ne'] at this
        linarith
      · nlinarith
    calc ∏ l, (1 - lam * z l) ≤ ∏ l, ((1 + 1 / (s : ℝ)) * (1 - k / (2 * c * s) * z l)) :=
          Finset.prod_le_prod₀ (fun l _ ↦ hnn' l) fun l _ ↦ hfac l
      _ = (1 + 1 / (s : ℝ)) ^ s * ∏ l, (1 - k / (2 * c * s) * z l) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ Real.exp 1 * ∏ l, (1 - k / (2 * c * s) * z l) :=
          mul_le_mul_of_nonneg_right
            ((BatchedBandits.one_add_pow_le_exp (by positivity) s).trans_eq
              (by rw [one_div_mul_cancel hS.ne'])) (Finset.prod_nonneg fun l _ ↦ hnn l)
  rcases le_or_gt lam (1 / (2 * c)) with hl | hl
  · -- the next grid point, `k = ⌈2csλ⌉ ≤ s`
    refine ⟨⌈2 * c * s * lam⌉₊, ?_, by positivity, ?_, fun l ↦ ?_⟩
    · have : 2 * c * s * lam ≤ s := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c)).1 hl
        nlinarith
      have := Nat.ceil_le.2 this
      omega
    · rw [div_le_iff₀ h2cs]
      have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * c * s * lam)
      have hcs : 2 * c * s * lam ≤ s := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c)).1 hl
        nlinarith
      have : (⌈2 * c * s * lam⌉₊ : ℝ) ≤ s := by exact_mod_cast Nat.ceil_le.2 hcs
      calc (⌈2 * c * s * lam⌉₊ : ℝ) ≤ s := this
        _ ≤ 1 / c * (2 * c * s) := by field_simp; linarith
    · have hge : lam ≤ (⌈2 * c * s * lam⌉₊ : ℝ) / (2 * c * s) := by
        rw [le_div_iff₀ h2cs]
        linarith [Nat.le_ceil (2 * c * s * lam)]
      have hlt : (⌈2 * c * s * lam⌉₊ : ℝ) / (2 * c * s) - lam ≤ 1 / (2 * c * s) := by
        have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * c * s * lam)
        rw [sub_le_iff_le_add, div_le_iff₀ h2cs, add_mul, one_div_mul_cancel h2cs.ne']
        linarith
      have hle : (⌈2 * c * s * lam⌉₊ : ℝ) / (2 * c * s) ≤ 1 / (2 * c) := by
        have hcs : 2 * c * s * lam ≤ s := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c)).1 hl
          nlinarith
        have : (⌈2 * c * s * lam⌉₊ : ℝ) ≤ s := by exact_mod_cast Nat.ceil_le.2 hcs
        rw [div_le_div_iff₀ h2cs (by positivity)]
        nlinarith
      exact one_sub_mul_le_of_le_half hc hS (hz l) h0 hge hle hlt
  · -- the previous grid point, `s ≤ k = ⌊2csλ⌋ ≤ 2s`
    have hcs : (s : ℝ) ≤ 2 * c * s * lam := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c)).1 hl.le
      nlinarith
    have hcs' : 2 * c * s * lam ≤ 2 * s := by
      have := (le_div_iff₀ hc).1 h1
      nlinarith
    refine ⟨⌊2 * c * s * lam⌋₊, ?_, by positivity, ?_, fun l ↦ ?_⟩
    · have : ⌊2 * c * s * lam⌋₊ ≤ ⌊(2 * s : ℝ)⌋₊ := Nat.floor_le_floor hcs'
      rwa [show (2 * s : ℝ) = ((2 * s : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast] at this
    · rw [div_le_iff₀ h2cs]
      have := Nat.floor_le (by positivity : 0 ≤ 2 * c * s * lam)
      calc (⌊2 * c * s * lam⌋₊ : ℝ) ≤ 2 * c * s * lam := this
        _ ≤ 1 / c * (2 * c * s) := by
          have := (le_div_iff₀ hc).1 h1
          field_simp
          nlinarith
    · have hle : (⌊2 * c * s * lam⌋₊ : ℝ) / (2 * c * s) ≤ lam := by
        rw [div_le_iff₀ h2cs]
        linarith [Nat.floor_le (by positivity : 0 ≤ 2 * c * s * lam)]
      have hlt : lam - (⌊2 * c * s * lam⌋₊ : ℝ) / (2 * c * s) ≤ 1 / (2 * c * s) := by
        have := Nat.lt_floor_add_one (2 * c * s * lam)
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2cs]
        linarith
      have hge : 1 / (2 * c) ≤ (⌊2 * c * s * lam⌋₊ : ℝ) / (2 * c * s) := by
        have hfl : (s : ℝ) ≤ ⌊2 * c * s * lam⌋₊ := by
          exact_mod_cast Nat.le_floor hcs
        rw [div_le_div_iff₀ (by positivity) h2cs]
        nlinarith
      exact one_sub_mul_le_of_half_le hc hS (hz l) hge hle h1 hlt

/-! ### The good part -/

/-- One variable of [INC-P004, Lemma `lem:goodpart`, Step 1], in product form: for every `y`,
`g > 0` and `λ ≥ 0`, `(1 + λ y) exp (-λ g) ≤ max {1, y/g}`, since
`1 + λ y ≤ max {1, y/g} (1 + λ g) ≤ max {1, y/g} exp (λ g)`. -/
lemma one_add_mul_mul_exp_neg_le {y g lam : ℝ} (hg : 0 < g) (hl : 0 ≤ lam) :
    (1 + lam * y) * Real.exp (-(lam * g)) ≤ max 1 (y / g) := by
  set M := max 1 (y / g)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMy : y ≤ M * g := (div_le_iff₀ hg).1 (le_max_right _ _)
  have h1 : 1 + lam * y ≤ M * (1 + lam * g) := by nlinarith
  have h2 : M * (1 + lam * g) ≤ M * Real.exp (lam * g) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (lam * g)]) (by linarith)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- [INC-P004, Lemma `lem:goodpart`] Let `c > 0`, `s ≥ 1`, `z_1, …, z_s ≤ c`, and let
`B ⊆ {1, …, s}` be nonempty with `z_l < 0` for `l ∈ B`; let `k = |B|`, and assume that
`∑_{l ∉ B} z_l ≥ h` for some `h > 0`. Then, for every `λ ∈ [0, 1/c]`,
`∏_{l=1}^s (1 - λ z_l) ≤ ∏_{l ∈ B} max {1, k |z_l| / h}`. Outside `B`, `0 ≤ 1 - λ z_l ≤
exp (-λ z_l)`, so that part of the product is at most `exp (-λ h) = ∏_{l ∈ B} exp (-λ h / k)`;
each factor of `B` is then bounded by `one_add_mul_mul_exp_neg_le` with `g = h/k`. The hypothesis
`s ≥ 1` is not used (it follows from `B` nonempty). -/
theorem goodpart_prod_le {c : ℝ} (hc : 0 < c) {s : ℕ} (_hs : 1 ≤ s)
    {z : Fin s → ℝ} (hz : ∀ l, z l ≤ c) {B : Finset (Fin s)} (hB : B.Nonempty)
    (hBneg : ∀ l ∈ B, z l < 0) {h : ℝ} (hh : 0 < h) (hgood : h ≤ ∑ l ∈ Bᶜ, z l) :
    ∀ lam ∈ Set.Icc 0 (1 / c),
      ∏ l, (1 - lam * z l) ≤ ∏ l ∈ B, max 1 (B.card * |z l| / h) := by
  intro lam ⟨h0, h1⟩
  have hk : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hnn : ∀ l, 0 ≤ 1 - lam * z l := fun l ↦ by
    rcases le_or_gt 0 (z l) with hz0 | hz0
    · have : lam * z l ≤ 1 / c * c := mul_le_mul h1 (hz l) hz0 (by positivity)
      rw [one_div_mul_cancel hc.ne'] at this
      linarith
    · nlinarith
  -- the part outside `B`
  have hout : ∏ l ∈ Bᶜ, (1 - lam * z l) ≤ Real.exp (-(lam * h)) := by
    calc ∏ l ∈ Bᶜ, (1 - lam * z l) ≤ ∏ l ∈ Bᶜ, Real.exp (-(lam * z l)) :=
          Finset.prod_le_prod₀ (fun l _ ↦ hnn l) fun l _ ↦ by
            linarith [Real.add_one_le_exp (-(lam * z l))]
      _ = Real.exp (-(lam * ∑ l ∈ Bᶜ, z l)) := by
          rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      _ ≤ Real.exp (-(lam * h)) := Real.exp_le_exp.2 (by nlinarith)
  -- `exp (-λ h)` spread over `B`
  have hspread : Real.exp (-(lam * h)) = ∏ l ∈ B, Real.exp (-(lam * (h / B.card))) := by
    rw [Finset.prod_const, ← Real.exp_natCast_mul]
    congr 1
    field_simp
  rw [← Finset.prod_mul_prod_compl B]
  calc (∏ l ∈ B, (1 - lam * z l)) * ∏ l ∈ Bᶜ, (1 - lam * z l)
      ≤ (∏ l ∈ B, (1 - lam * z l)) * Real.exp (-(lam * h)) :=
        mul_le_mul_of_nonneg_left hout (Finset.prod_nonneg fun l _ ↦ hnn l)
    _ = ∏ l ∈ B, ((1 + lam * |z l|) * Real.exp (-(lam * (h / B.card)))) := by
        rw [hspread, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        rw [abs_of_neg (hBneg l hl)]
        ring
    _ ≤ ∏ l ∈ B, max 1 (B.card * |z l| / h) := by
        refine Finset.prod_le_prod₀ (fun l _ ↦ by positivity) fun l _ ↦ ?_
        have := one_add_mul_mul_exp_neg_le (y := |z l|) (div_pos hh hk) h0
        rwa [div_div_eq_mul_div, mul_comm (|z l|)] at this

end Incognita.P004
