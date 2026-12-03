/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue

/-! # The constants `u⋆`, `a⋆`, `κ` and `λ_K` of the bounds on the value of the limit game

The constants of [INC-P001, Definition `def:kappa`]: `u⋆ ≈ 1.256431` is the positive root of
`e^u = 1 + 2u`, `a⋆ = √(2u⋆)`, `κ = 2a⋆ / (1 + a⋆²) ≈ 0.902512`, and
`λ_K = exp(-K h(1/K) / (K - 1))`, where `h` is the binary entropy (Mathlib's `Real.binEntropy`, in
nats).

## Main definitions

* `Incognita.StochasticBandits.uStar`, `aStar`, `kappa`, `lambdaK`.

## Main statements (the checks of AGENTS.md §6.4)

* `uStar_pos`, `exp_uStar` (known case: `u⋆` is a positive root of `e^u = 1 + 2u`, so the
  infimum that defines it is not a junk value), `eq_uStar_of_exp_eq` (it is the only one),
  `one_lt_uStar`, `uStar_lt_two`.
* `kappa_pos`, `kappa_eq` (known case: the second formula of the paper,
  `κ = √2 (1 - e^{-u⋆}) / √u⋆`), `kappa_lt_one`.
* `lambdaK_two` (known case: `λ_2 = 1/4`, as in the paper), `lambdaK_pos`.
-/

@[expose] public section

open Real

namespace Incognita.StochasticBandits

/-- The constant `u⋆ ≈ 1.256431` [INC-P001, Definition `def:kappa`]: the positive root of
`e^u = 1 + 2u`, written as the infimum of the positive roots; there is exactly one
(`exp_uStar`, `eq_uStar_of_exp_eq`). -/
noncomputable def uStar : ℝ := sInf {u : ℝ | 0 < u ∧ exp u = 1 + 2 * u}

/-- The constant `a⋆ = √(2u⋆) ≈ 1.585201` [INC-P001, Definition `def:kappa`]. -/
noncomputable def aStar : ℝ := √(2 * uStar)

/-- The constant `κ = 2a⋆ / (1 + a⋆²) ≈ 0.902512` [INC-P001, Definition `def:kappa`]. -/
noncomputable def kappa : ℝ := 2 * aStar / (1 + aStar ^ 2)

/-- The constant `λ_K = exp(-K h(1/K) / (K - 1))` [INC-P001, Definition `def:kappa`], with `h` the
binary entropy `h(q) = -q log q - (1 - q) log(1 - q)` (Mathlib's `Real.binEntropy`). For `K = 1`
the division by `0` gives `λ_1 = 1`; the paper uses `K ≥ 2` only. -/
noncomputable def lambdaK (K : ℕ) : ℝ := exp (-(K * binEntropy (1 / K)) / (K - 1))

/-- Below a positive root `v` of `e^u = 1 + 2u`, `e^u < 1 + 2u` (strict convexity of `exp`). -/
lemma exp_lt_of_lt_root {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : exp v = 1 + 2 * v) :
    exp u < 1 + 2 * u := by
  have hv0 : 0 < v := hu.trans huv
  have ha : 0 < 1 - u / v := by rw [sub_pos, div_lt_one hv0]; exact huv
  have h := strictConvexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ v) hv0.ne ha
    (div_pos hu hv0) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one, hv] at h
  have : u / v * v = u := div_mul_cancel₀ u hv0.ne'
  calc exp u = exp (u / v * v) := by rw [this]
    _ < 1 - u / v + u / v * (1 + 2 * v) := h
    _ = 1 + 2 * u := by rw [mul_add, mul_one, ← mul_assoc, mul_comm (u / v) 2, mul_assoc, this];
                        ring

/-- The positive roots of `e^u = 1 + 2u` form a single point of `(1, 2)`. -/
lemma exists_roots_eq_singleton :
    ∃ r, 1 < r ∧ r < 2 ∧ {u : ℝ | 0 < u ∧ exp u = 1 + 2 * u} = {r} := by
  have hcont : ContinuousOn (fun u ↦ exp u - (1 + 2 * u)) (Set.Icc 1 2) := by fun_prop
  have h1 : exp 1 - (1 + 2 * 1) < 0 := by linarith [exp_one_lt_d9]
  have h2 : 0 < exp 2 - (1 + 2 * 2) := by
    have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_one_gt_d9]
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := intermediate_value_Ioo (by norm_num) hcont ⟨h1, h2⟩
  have hr' : exp r = 1 + 2 * r := by linarith [hr]
  refine ⟨r, hr1, hr2, Set.eq_singleton_iff_unique_mem.2 ⟨⟨by linarith, hr'⟩, ?_⟩⟩
  rintro u ⟨hu, hu'⟩
  rcases lt_trichotomy u r with h | h | h
  · exact absurd hu' (exp_lt_of_lt_root hu h hr').ne
  · exact h
  · exact absurd hr' (exp_lt_of_lt_root (by linarith) h hu').ne

/-- `u⋆` is the root of `e^u = 1 + 2u` in `(1, 2)`. -/
lemma uStar_spec : 1 < uStar ∧ uStar < 2 ∧ exp uStar = 1 + 2 * uStar := by
  obtain ⟨r, hr1, hr2, hS⟩ := exists_roots_eq_singleton
  have hu : uStar = r := by rw [uStar, hS, csInf_singleton]
  have hr : r ∈ {u : ℝ | 0 < u ∧ exp u = 1 + 2 * u} := by rw [hS]; rfl
  exact ⟨hu ▸ hr1, hu ▸ hr2, hu ▸ hr.2⟩

lemma one_lt_uStar : 1 < uStar := uStar_spec.1

lemma uStar_lt_two : uStar < 2 := uStar_spec.2.1

lemma uStar_pos : 0 < uStar := one_pos.trans one_lt_uStar

/-- **Known case**: `u⋆` solves `e^u = 1 + 2u`. -/
lemma exp_uStar : exp uStar = 1 + 2 * uStar := uStar_spec.2.2

/-- `u⋆` is the only positive root of `e^u = 1 + 2u`. -/
lemma eq_uStar_of_exp_eq {u : ℝ} (hu : 0 < u) (h : exp u = 1 + 2 * u) : u = uStar := by
  obtain ⟨r, -, -, hS⟩ := exists_roots_eq_singleton
  have hmem : u ∈ {u : ℝ | 0 < u ∧ exp u = 1 + 2 * u} := ⟨hu, h⟩
  have hstar : uStar ∈ {u : ℝ | 0 < u ∧ exp u = 1 + 2 * u} := ⟨uStar_pos, exp_uStar⟩
  rw [hS] at hmem hstar
  exact hmem.trans hstar.symm

lemma aStar_sq : aStar ^ 2 = 2 * uStar := sq_sqrt (by linarith [uStar_pos])

lemma aStar_pos : 0 < aStar := sqrt_pos.2 (by linarith [uStar_pos])

lemma kappa_pos : 0 < kappa := by
  unfold kappa
  have := aStar_pos
  positivity

/-- `κ < 1`, since `2a < 1 + a²` for `a ≠ 1`. -/
lemma kappa_lt_one : kappa < 1 := by
  unfold kappa
  have ha : aStar ≠ 1 := by
    intro h
    have := aStar_sq
    rw [h] at this
    linarith [one_lt_uStar]
  rw [div_lt_one (by positivity)]
  have : 0 < (aStar - 1) ^ 2 := by positivity
  nlinarith

/-- **Known case**: the second formula of [INC-P001, Definition `def:kappa`],
`κ = √2 (1 - e^{-u⋆}) / √u⋆`. -/
lemma kappa_eq : kappa = √2 * (1 - exp (-uStar)) / √uStar := by
  have hu := uStar_pos
  have hsu : 0 < √uStar := sqrt_pos.2 hu
  have ha : aStar = √2 * √uStar := by rw [aStar, sqrt_mul (by norm_num)]
  have hexp : exp (-uStar) = 1 / (1 + 2 * uStar) := by rw [exp_neg, exp_uStar, one_div]
  have key : ∀ s : ℝ, 0 < s →
      2 * (√2 * s) / (1 + 2 * s ^ 2) = √2 * (1 - 1 / (1 + 2 * s ^ 2)) / s := by
    intro s hs
    have : 0 < 1 + 2 * s ^ 2 := by positivity
    field_simp
    ring
  rw [kappa, aStar_sq, hexp, ha]
  have := key (√uStar) hsu
  rwa [sq_sqrt hu.le] at this

/-- **Known case**: `λ_2 = 1/4` [INC-P001, Definition `def:kappa`]. -/
lemma lambdaK_two : lambdaK 2 = 1 / 4 := by
  have h : -((2 : ℕ) * binEntropy (1 / (2 : ℕ))) / ((2 : ℕ) - 1 : ℝ) = -log 4 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, log_pow, Nat.cast_ofNat, one_div, binEntropy_two_inv]
    norm_num
  rw [lambdaK, h, exp_neg, exp_log (by norm_num), one_div]

lemma lambdaK_pos (K : ℕ) : 0 < lambdaK K := exp_pos _

end Incognita.StochasticBandits
