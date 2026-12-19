/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.GaussianTails
public import Incognita.P009.Witnesses
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma

/-! # P009, `lem:2a-sums`: elementary sums

[INC-P009, Lemma `lem:2a-sums`], items (a), (b) and (c):

* `sum_exp_neg_sqrt`: (a), `∑_{k ≥ 1} e^{-y √k} ≤ e^{-y} (1 + 2 (1 + y) / y²)` for `y > 0`; it is
  `lem:2b-gauss`(b), `tsum_exp_neg_mul_sqrt_le`;
* `sum_rpow_exp_neg_sqrt`: (b), `∑_{n ≥ 1} n^ζ e^{-c √n} ≤ 2 / c² + 2 Γ(2ζ + 2) / c^{2ζ + 2}` for
  `c > 0` and `ζ ∈ [0, 1]`, by comparison of the term `n` with `∫_{n-1}^n (1 + x^ζ) e^{-c √x} dx`
  and Mathlib's `integral_rpow_mul_exp_neg_mul_rpow` (the substitution `x = u²` of the paper);
* `sum_unimodal_le_integral_false`: the frozen statement of (c) is false as written: its
  right-hand side `∫ t in Set.Ioi 0, φ t + 2 * h * ⨆ …` is the integral of `φ + 2 h sup φ` (the
  integral notation extends to the right), which is `0` when `sup φ > 0`
  (`statement-corrections.md`, `SC1`). The paper's statement, with `(∫_0^∞ φ) + 2 h sup φ`, is
  proved in `Exploration/P009/UnimodalSums.lean`, ready for the corrected frozen statement.
-/

@[expose] public section

open MeasureTheory Real Set

namespace Incognita.P009

/-- [INC-P009, Lemma `lem:2a-sums`(a)] For `y > 0`,
`∑_{k ≥ 1} e^{-y √k} ≤ e^{-y} (1 + 2 (1 + y) / y²)`, and the series converges: the same
inequality as [INC-P009, Lemma `lem:2b-gauss`(b)], `tsum_exp_neg_mul_sqrt_le`. -/
theorem sum_exp_neg_sqrt {y : ℝ} (hy : 0 < y) :
    Summable (fun k : ℕ ↦ Real.exp (-(y * √((k : ℝ) + 1)))) ∧
      ∑' k : ℕ, Real.exp (-(y * √((k : ℝ) + 1))) ≤ Real.exp (-y) * (1 + 2 * (1 + y) / y ^ 2) :=
  tsum_exp_neg_mul_sqrt_le hy

/-- `∫_0^∞ x^q e^{-c √x} dx = 2 Γ(2q + 2) / c^{2q + 2}` for `c > 0` and `q > -1` (Mathlib's
`integral_rpow_mul_exp_neg_mul_rpow` with the power `1/2`). -/
lemma integral_rpow_mul_exp_neg_mul_sqrt {c q : ℝ} (hc : 0 < c) (hq : -1 < q) :
    ∫ x in Ioi (0 : ℝ), x ^ q * exp (-c * x ^ (1 / 2 : ℝ)) =
      2 * Gamma (2 * q + 2) / c ^ (2 * q + 2) := by
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) hq hc]
  have h1 : -(q + 1) / (1 / 2 : ℝ) = -(2 * q + 2) := by ring
  have h2 : (q + 1) / (1 / 2 : ℝ) = 2 * q + 2 := by ring
  rw [h1, h2, rpow_neg hc.le]
  field_simp

/-- [INC-P009, Lemma `lem:2a-sums`(b)], the partial sums: for `c > 0` and `ζ ∈ [0, 1]`,
`∑_{n = 1}^N n^ζ e^{-c √n} ≤ 2 / c² + 2 Γ(2ζ + 2) / c^{2ζ + 2}`. The term `n` is at most
`∫_{n-1}^n (1 + x^ζ) e^{-c √x} dx`, since `n^ζ ≤ (x + 1)^ζ ≤ 1 + x^ζ` and `e^{-c √n} ≤ e^{-c √x}`
there. -/
lemma sum_range_rpow_exp_neg_sqrt_le {c ζ : ℝ} (hc : 0 < c) (hζ : ζ ∈ Set.Icc (0 : ℝ) 1)
    (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ ζ * exp (-(c * √((n : ℝ) + 1))) ≤
      2 / c ^ 2 + 2 * Gamma (2 * ζ + 2) / c ^ (2 * ζ + 2) := by
  set g : ℝ → ℝ := fun x ↦
    x ^ (0 : ℝ) * exp (-c * x ^ (1 / 2 : ℝ)) + x ^ ζ * exp (-c * x ^ (1 / 2 : ℝ)) with hg
  have hg0 : IntegrableOn (fun x : ℝ ↦ x ^ (0 : ℝ) * exp (-c * x ^ (1 / 2 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) hc
  have hgζ : IntegrableOn (fun x : ℝ ↦ x ^ ζ * exp (-c * x ^ (1 / 2 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith [hζ.1]) (by norm_num) hc
  have hgi : IntegrableOn g (Ioi 0) := hg0.add hgζ
  have hgnn : ∀ x, 0 ≤ x → 0 ≤ g x := fun x hx ↦ by
    simp only [hg]
    have := rpow_nonneg hx ζ
    have := rpow_nonneg hx 0
    positivity
  have hint : ∫ x in Ioi (0 : ℝ), g x = 2 / c ^ 2 + 2 * Gamma (2 * ζ + 2) / c ^ (2 * ζ + 2) := by
    rw [integral_add hg0 hgζ, integral_rpow_mul_exp_neg_mul_sqrt hc (by norm_num),
      integral_rpow_mul_exp_neg_mul_sqrt hc (by linarith [hζ.1])]
    norm_num
  have hii : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable g volume a b := fun a b ha hb ↦ by
    refine intervalIntegrable_iff.mpr (hgi.mono_set fun x hx ↦ ?_)
    rw [uIoc, mem_Ioc] at hx
    exact lt_of_le_of_lt (le_min ha hb) hx.1
  -- the term `n` against the integral over `[n, n + 1]`
  have hterm : ∀ n : ℕ, ((n : ℝ) + 1) ^ ζ * exp (-(c * √((n : ℝ) + 1))) ≤
      ∫ x in (n : ℝ)..n + 1, g x := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc ((n : ℝ) + 1) ^ ζ * exp (-(c * √((n : ℝ) + 1)))
        = ∫ _ in (n : ℝ)..n + 1, ((n : ℝ) + 1) ^ ζ * exp (-(c * √((n : ℝ) + 1))) := by simp
      _ ≤ ∫ x in (n : ℝ)..n + 1, g x := by
        refine intervalIntegral.integral_mono_on (by linarith) (by simp)
          (hii _ _ hn (by linarith)) ?_
        intro x hx
        have hx0 : 0 ≤ x := hn.trans hx.1
        simp only [hg, rpow_zero, one_mul, ← sqrt_eq_rpow]
        have h1 : ((n : ℝ) + 1) ^ ζ ≤ 1 + x ^ ζ := by
          calc ((n : ℝ) + 1) ^ ζ ≤ (x + 1) ^ ζ :=
                rpow_le_rpow (by positivity) (by linarith [hx.1]) hζ.1
            _ ≤ x ^ ζ + 1 ^ ζ := rpow_add_le_add_rpow hx0 zero_le_one hζ.1 hζ.2
            _ = 1 + x ^ ζ := by rw [one_rpow, add_comm]
        have h2 : exp (-(c * √((n : ℝ) + 1))) ≤ exp (-c * √x) := by
          rw [neg_mul]
          gcongr
          exact hx.2
        have h3 : 0 ≤ exp (-(c * √((n : ℝ) + 1))) := (exp_pos _).le
        have h4 : 0 ≤ ((n : ℝ) + 1) ^ ζ := by positivity
        calc ((n : ℝ) + 1) ^ ζ * exp (-(c * √((n : ℝ) + 1)))
            ≤ (1 + x ^ ζ) * exp (-c * √x) := mul_le_mul h1 h2 h3 (by positivity)
          _ = exp (-c * √x) + x ^ ζ * exp (-c * √x) := by ring
  calc ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ ζ * exp (-(c * √((n : ℝ) + 1)))
      ≤ ∑ n ∈ Finset.range N, ∫ x in (n : ℝ)..n + 1, g x := Finset.sum_le_sum fun n _ ↦ hterm n
    _ = ∫ x in (0 : ℝ)..N, g x := by
        have := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g)
          (a := fun n : ℕ ↦ (n : ℝ)) (n := N) fun k _ ↦
            hii _ _ (Nat.cast_nonneg k) (Nat.cast_nonneg _)
        simpa using this
    _ ≤ ∫ x in Ioi (0 : ℝ), g x := by
        rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
        exact setIntegral_mono_set hgi
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hgnn x (le_of_lt hx))
          (Filter.Eventually.of_forall fun x (hx : x ∈ Ioc (0 : ℝ) N) ↦ (hx.1 : x ∈ Ioi 0))
    _ = _ := hint

/-- [INC-P009, Lemma `lem:2a-sums`(b)] For `c > 0` and `ζ ∈ [0, 1]`,
`∑_{n ≥ 1} n^ζ e^{-c √n} ≤ 2 / c² + 2 Γ(2ζ + 2) / c^{2ζ + 2}`, and the series converges
(`sum_range_rpow_exp_neg_sqrt_le`). -/
theorem sum_rpow_exp_neg_sqrt {c ζ : ℝ} (hc : 0 < c)
    (hζ : ζ ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ ζ * Real.exp (-(c * √((n : ℝ) + 1)))) ∧
      ∑' n : ℕ, ((n : ℝ) + 1) ^ ζ * Real.exp (-(c * √((n : ℝ) + 1))) ≤
        2 / c ^ 2 + 2 * Real.Gamma (2 * ζ + 2) / c ^ (2 * ζ + 2) := by
  have hnn : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) ^ ζ * Real.exp (-(c * √((n : ℝ) + 1))) :=
    fun n ↦ by positivity
  exact ⟨summable_of_sum_range_le hnn (sum_range_rpow_exp_neg_sqrt_le hc hζ),
    Real.tsum_le_of_sum_range_le hnn (sum_range_rpow_exp_neg_sqrt_le hc hζ)⟩

/-- **The frozen statement of [INC-P009, Lemma `lem:2a-sums`(c)] is false as written**
(`statement-corrections.md`, `SC1`): in `Incognita.Statements.P009.sum_unimodal_le_integral`, the
integral notation `∫ t in Set.Ioi 0, φ t + 2 * h * ⨆ …` extends to the right, so the right-hand
side is `∫_0^∞ (φ + 2 h sup φ)`, not the paper's `∫_0^∞ φ + 2 h sup φ`. When `sup φ > 0` the
integrand is not integrable on `(0, ∞)` and its Bochner integral is `0`. Counterexample:
`φ = 1_{(0, 1]}`, `x* = 1`, `h = 1`, `x_j = j + 1` (the witness
`sum_unimodal_le_integral_satisfiable`), where `h ∑_j φ(x_j) ≥ 1 > 0`. The paper's
statement itself holds (draft proof in `Exploration/P009/UnimodalSums.lean`). -/
theorem sum_unimodal_le_integral_false :
    ¬ ∀ {φ : ℝ → ℝ}, (∀ x, 0 < x → 0 ≤ φ x) → MeasureTheory.IntegrableOn φ (Set.Ioi 0) →
      BddAbove (φ '' Set.Ioi 0) → ∀ {xs : ℝ}, MonotoneOn φ (Set.Ioc 0 xs) →
      AntitoneOn φ (Set.Ici xs ∩ Set.Ioi 0) → ∀ {h : ℝ}, 0 < h → ∀ {x : ℕ → ℝ}, 0 < x 0 →
      (∀ j, x j + h ≤ x (j + 1)) →
      Summable (fun j ↦ φ (x j)) ∧
        h * ∑' j, φ (x j) ≤ ∫ t in Set.Ioi 0, φ t + 2 * h * ⨆ t : Set.Ioi (0 : ℝ), φ t := by
  intro H
  set φ : ℝ → ℝ := (Set.Ioc (0 : ℝ) 1).indicator fun _ ↦ 1 with hφ
  have hφ1 : ∀ t, φ t ≤ 1 := fun t ↦ by
    simp only [hφ, Set.indicator_apply]; split_ifs <;> norm_num
  have hφone : φ 1 = 1 := by simp [hφ]
  -- the hypotheses hold: the witness of the frozen statement
  obtain ⟨hφ0, hφi, hbdd, hmono, hanti, -, hx0, hgap⟩ := sum_unimodal_le_integral_satisfiable
  obtain ⟨hs, hle⟩ := H (φ := φ) hφ0 hφi hbdd (xs := 1) hmono hanti (h := 1) one_pos
    (x := fun j ↦ (j : ℝ) + 1) hx0 hgap
  -- `sup φ ≥ φ(1) = 1 > 0`, so the integrand `φ + 2 sup φ` is not integrable on `(0, ∞)`
  set S := ⨆ t : Set.Ioi (0 : ℝ), φ t with hS
  have hS1 : 1 ≤ S := hφone ▸ le_ciSup (f := fun t : Set.Ioi (0 : ℝ) ↦ φ t)
    ⟨1, by rintro _ ⟨t, rfl⟩; exact hφ1 t⟩ ⟨1, one_pos⟩
  have hint : ∫ t in Set.Ioi 0, φ t + 2 * 1 * S = 0 := by
    refine integral_undef fun hi ↦ ?_
    have hc : IntegrableOn (fun _ : ℝ ↦ 2 * 1 * S) (Ioi 0) :=
      (hi.sub hφi).congr (Filter.Eventually.of_forall fun t ↦ by simp [hφ])
    rw [integrableOn_const_iff] at hc
    rcases hc with hc | hc
    · have : 2 * 1 * S = 0 := by simpa using hc
      linarith
    · simp at hc
  rw [hint] at hle
  have h0 : φ (((0 : ℕ) : ℝ) + 1) ≤ ∑' j : ℕ, φ ((j : ℝ) + 1) :=
    hs.le_tsum 0 fun j _ ↦ hφ0 _ (by positivity)
  simp only [Nat.cast_zero, zero_add, hφone] at h0
  linarith

end Incognita.P009
