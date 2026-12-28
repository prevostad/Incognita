/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.PosteriorStatesChecks

/-! # P017, `lem:gauss` (first claim) and `lem:informative`

The proofs of the frozen statements `Incognita.Statements.P017.gauss_bound` [INC-P017, Lemma
`lem:gauss`, `(eq:gauss)`] and `Incognita.Statements.P017.informative` [INC-P017, Lemma
`lem:informative`].

The bound is proved as in the paper. The proof of `lem:informative` is shorter than the paper's, for
convenience: there is no curve of ties and no derivative. Let `e = g_i - g_k`, let `σ g` be `g` with
the coordinates `i` and `k` exchanged, let `u = |a|`, and let
`v(g) = (y_i - y_k) e / 2 - (a_i - a_k) ((g_i - ḡ)² - (g_k - ḡ)²) / 4 - (a_i - a_k)² e² / (4 u)`.
Then `Λ_g(s) = exp(2 v(g)) Λ_{σ g}(s)` (`stateLikelihood_eq_exp_mul_swap`)
and `v(σ g) = -v(g)`. For an exchangeable prior this gives
`2 ∫ v Λ = ∫ v(g) (Λ_g - Λ_{σ g}) ≥ 0`, with a strict inequality unless `v = 0` almost everywhere.
At a tie the first term of `v` has the integral `0`, and the sign of `(a_i - a_k)(q_i - q_k)`
follows.

## Main statements

* `stateLikelihood_le`: the Gaussian bound, for all `y` and all positive clocks.
* `Incognita.P017.gauss_bound` [INC-P017, Lemma `lem:gauss`, `(eq:gauss)`].
* `Incognita.P017.informative` [INC-P017, Lemma `lem:informative`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Bound

variable {α : Type*} [Fintype α]

/-- The dispersion of `g` around its mean `ḡ` for the clocks `a`:
`∑_k a_k (g_k - ḡ)² = ∑_k a_k g_k² - |a|⁻¹ (∑_k a_k g_k)²`, also when `|a| = 0`. -/
lemma sum_mul_sub_clockMean_sq (s : (α → ℝ) × (α → ℝ)) (g : α → ℝ) :
    ∑ k, s.2 k * (g k - clockMean g s) ^ 2 =
      ∑ k, s.2 k * g k ^ 2 - (∑ k, s.2 k)⁻¹ * (∑ k, s.2 k * g k) ^ 2 := by
  have : ∀ c : ℝ, ∑ k, s.2 k * (g k - c) ^ 2 =
      ∑ k, s.2 k * g k ^ 2 - 2 * c * ∑ k, s.2 k * g k + c ^ 2 * ∑ k, s.2 k := fun c ↦ by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [this, clockMean]
  rcases eq_or_ne (∑ k, s.2 k) 0 with h | h
  · simp [h]
  · field_simp
    ring

/-- The Gaussian bound of [INC-P017, Lemma `lem:gauss`], for every `y ∈ ℝ^K` and all positive
clocks `a`: `Λ_g(y, a) ≤ exp(|g| |y| - ½ |g|² min_k a_k)` when `∑_k g_k = 0`. -/
lemma stateLikelihood_le [Nonempty α] {s : (α → ℝ) × (α → ℝ)} (ha : ∀ k, 0 < s.2 k) {g : α → ℝ}
    (hg : ∑ k, g k = 0) :
    stateLikelihood g s ≤ Real.exp (√(∑ k, g k ^ 2) * √(∑ k, s.1 k ^ 2) -
      (∑ k, g k ^ 2) * (⨅ k, s.2 k) / 2) := by
  set c := clockMean g s
  have hm : ∀ k, ⨅ k, s.2 k ≤ s.2 k := fun k ↦ ciInf_le (Set.finite_range _).bddBelow k
  have hm0 : 0 ≤ ⨅ k, s.2 k := le_ciInf fun k ↦ (ha k).le
  have h1 : ∑ k, g k ^ 2 ≤ ∑ k, (g k - c) ^ 2 := by
    have : ∑ k, (g k - c) ^ 2 = ∑ k, g k ^ 2 - 2 * c * ∑ k, g k + ∑ _k : α, c ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [this, hg, mul_zero, sub_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 : (∑ k, g k ^ 2) * (⨅ k, s.2 k) ≤ ∑ k, s.2 k * (g k - c) ^ 2 := by
    refine (mul_le_mul_of_nonneg_right h1 hm0).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hm k) (sq_nonneg _)
  refine Real.exp_le_exp.2 ?_
  linarith [Real.sum_mul_le_sqrt_mul_sqrt Finset.univ g s.1]

/-- A Gaussian function beats every power: `(1 + r²)^n exp(r Y - r² m / 2)` is bounded, for
`m > 0`. -/
lemma one_add_sq_pow_mul_exp_le (n : ℕ) (Y : ℝ) {m : ℝ} (hm : 0 < m) (r : ℝ) :
    (1 + r ^ 2) ^ n * Real.exp (r * Y - r ^ 2 * m / 2) ≤
      n.factorial * (4 / m) ^ n * Real.exp (Y ^ 2 / m + m / 4) := by
  have h1 := Real.pow_div_factorial_le_exp (x := (1 + r ^ 2) * (m / 4)) (by positivity) n
  have h2 : (1 + r ^ 2) ^ n ≤ n.factorial * (4 / m) ^ n * Real.exp ((1 + r ^ 2) * (m / 4)) := by
    rw [div_le_iff₀ (by positivity), mul_pow] at h1
    calc (1 + r ^ 2) ^ n = (4 / m) ^ n * ((1 + r ^ 2) ^ n * (m / 4) ^ n) := by
          rw [mul_left_comm, ← mul_pow, div_mul_div_cancel₀ hm.ne', div_self four_ne_zero, one_pow,
            mul_one]
      _ ≤ (4 / m) ^ n * (Real.exp ((1 + r ^ 2) * (m / 4)) * n.factorial) := by gcongr
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h3 : 0 ≤ (r * m / 2 - Y) ^ 2 / m := by positivity
  have h4 : (r * m / 2 - Y) ^ 2 / m = r ^ 2 * m / 4 - r * Y + Y ^ 2 / m := by
    field_simp
    ring
  linarith

/-- A function of at most quadratic growth, times the likelihood at a state, is integrable for a
finite measure carried by `S`. -/
lemma integrable_mul_stateLikelihood [Nonempty α] {ρ : Measure (α → ℝ)} [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ g ∂ρ, ∑ k, g k = 0) {s : (α → ℝ) × (α → ℝ)} (ha : ∀ k, 0 < s.2 k) {w : (α → ℝ) → ℝ}
    (hw : Measurable w) {D : ℝ} (hD : ∀ g, |w g| ≤ D * (1 + ∑ k, g k ^ 2)) :
    Integrable (fun g ↦ w g * stateLikelihood g s) ρ := by
  have hm : 0 < ⨅ k, s.2 k := (Finite.exists_min s.2).elim fun k hk ↦
    (ha k).trans_le (le_ciInf hk)
  have hmeas : Measurable fun g ↦ stateLikelihood g s := by
    unfold stateLikelihood clockMean
    fun_prop
  have hD0 : 0 ≤ D := by simpa using (abs_nonneg _).trans (hD 0)
  refine Integrable.of_bound (hw.mul hmeas).aestronglyMeasurable
    (D * ((1 : ℕ).factorial * (4 / ⨅ k, s.2 k) ^ 1 *
      Real.exp (√(∑ k, s.1 k ^ 2) ^ 2 / (⨅ k, s.2 k) + (⨅ k, s.2 k) / 4)))
    (hρ.mono fun g hg ↦ ?_)
  have h0 : 0 ≤ ∑ k, g k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 := one_add_sq_pow_mul_exp_le 1 √(∑ k, s.1 k ^ 2) hm √(∑ k, g k ^ 2)
  rw [Real.sq_sqrt h0, pow_one] at h1
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ stateLikelihood g s from Real.exp_nonneg _)]
  calc |w g| * stateLikelihood g s ≤ D * (1 + ∑ k, g k ^ 2) * _ :=
        mul_le_mul (hD g) (stateLikelihood_le ha hg) (Real.exp_nonneg _) (by positivity)
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 hD0

end Bound

/-- [INC-P017, Lemma `lem:gauss`, `(eq:gauss)`] For every state `s = (y, a)` and every `g ∈ S`,
that is `∑_k g_k = 0`, `Λ_g(s) ≤ exp(|g| |y| - ½ |g|² min_k a_k)`. -/
theorem gauss_bound
    {α : Type*} [Fintype α] [Nontrivial α] {s : (α → ℝ) × (α → ℝ)}
    (hs : s ∈ Incognita.StochasticBandits.LimitGame.stateSpace α) {g : α → ℝ}
    (hg : ∑ k, g k = 0) :
    Incognita.StochasticBandits.LimitGame.stateLikelihood g s ≤
      Real.exp (Real.sqrt (∑ k, g k ^ 2) * Real.sqrt (∑ k, s.1 k ^ 2) -
        (∑ k, g k ^ 2) * (⨅ k, s.2 k) / 2) :=
  stateLikelihood_le hs.2.1 hg

section Swap

variable {α : Type*} [Fintype α]

/-- The exponent `v(g)` of the exchange of the arms `i` and `k` (see the head of the file):
`Λ_g(s) = e^{2 v(g)} Λ_{σ g}(s)`, where `σ` exchanges the coordinates `i` and `k` of `g`. -/
lemma stateLikelihood_eq_exp_mul_swap [DecidableEq α] {s : (α → ℝ) × (α → ℝ)}
    (hu : ∑ k, s.2 k ≠ 0) {i k : α} (hik : i ≠ k) (g : α → ℝ) :
    stateLikelihood g s = Real.exp (2 * ((s.1 i - s.1 k) / 2 * (g i - g k) -
        (s.2 i - s.2 k) / 4 * ((g i - clockMean g s) ^ 2 - (g k - clockMean g s) ^ 2) -
        (s.2 i - s.2 k) ^ 2 / (4 * ∑ k, s.2 k) * (g i - g k) ^ 2)) *
      stateLikelihood (fun l ↦ g (Equiv.swap i k l)) s := by
  -- `∑_l b_l (f(g_l) - f((σ g)_l)) = (b_i - b_k) (f(g_i) - f(g_k))`
  have key : ∀ (b : α → ℝ) (f : ℝ → ℝ), ∑ l, b l * f (g (Equiv.swap i k l)) =
      ∑ l, b l * f (g l) - (b i - b k) * (f (g i) - f (g k)) := fun b f ↦ by
    have h : ∑ l, (b l * f (g l) - b l * f (g (Equiv.swap i k l))) =
        (b i - b k) * (f (g i) - f (g k)) := by
      rw [Fintype.sum_eq_add i k hik fun l hl ↦ by
        rw [Equiv.swap_apply_of_ne_of_ne hl.1 hl.2, sub_self], Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      ring
    rw [Finset.sum_sub_distrib] at h
    linarith
  have h1 := key s.1 id
  have h2 := key s.2 (· ^ 2)
  have h3 := key s.2 id
  simp only [id] at h1 h3
  rw [stateLikelihood, stateLikelihood, ← Real.exp_add, sum_mul_sub_clockMean_sq,
    sum_mul_sub_clockMean_sq, h2, h3]
  simp only [mul_comm _ (s.1 _), h1, clockMean]
  congr 1
  field_simp
  ring

/-- The main step of [INC-P017, Lemma `lem:informative`], for an exchangeable finite measure `π` on
`S` that charges `{g_i ≠ g_k}`. At a tie, `(a_i - a_k)(q_i - q_k) ≤ -(a_i - a_k)² A / u`, with
`A = ∫ (g_i - g_k)² Λ_g(s) π(dg) > 0` and `u = |a|`; and `y_i = y_k` if `a_i = a_k`. -/
lemma integral_swap_of_tie [Nonempty α] {π : Measure (α → ℝ)} [IsFiniteMeasure π]
    (hπ : IsExchangeablePrior π) {s : (α → ℝ) × (α → ℝ)} (ha : ∀ k, 0 < s.2 k) {i k : α}
    (hik : i ≠ k) (hnd : 0 < π {g | g i ≠ g k})
    (htie : ∫ g, g i * stateLikelihood g s ∂π = ∫ g, g k * stateLikelihood g s ∂π) :
    (s.2 i = s.2 k → s.1 i = s.1 k) ∧
    (s.2 k < s.2 i → ∫ g, (g i - clockMean g s) ^ 2 * stateLikelihood g s ∂π <
      ∫ g, (g k - clockMean g s) ^ 2 * stateLikelihood g s ∂π) := by
  classical
  have hS := hπ.ae_sum_eq_zero
  have hu : 0 < ∑ k, s.2 k := Finset.sum_pos (fun k _ ↦ ha k) Finset.univ_nonempty
  have hle : ∀ (g : α → ℝ) l, g l ^ 2 ≤ ∑ k, g k ^ 2 := fun g l ↦
    Finset.single_le_sum (f := fun k ↦ g k ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)
  -- the integrability of the terms
  have hint1 : ∀ l, Integrable (fun g ↦ g l * stateLikelihood g s) π := fun l ↦
    integrable_mul_stateLikelihood hS ha (measurable_pi_apply l) (D := 1) fun g ↦ by
      rw [one_mul, abs_le]
      constructor <;> nlinarith [hle g l, sq_nonneg (g l - 1), sq_nonneg (g l + 1)]
  have hint2 : ∀ l, Integrable (fun g ↦ (g l - clockMean g s) ^ 2 * stateLikelihood g s) π :=
    fun l ↦ integrable_mul_stateLikelihood hS ha (by unfold clockMean; fun_prop)
      (D := 2 + 2 * ((∑ k, s.2 k)⁻¹ ^ 2 * ∑ k, s.2 k ^ 2)) fun g ↦ by
        have h1 : clockMean g s ^ 2 ≤ (∑ k, s.2 k)⁻¹ ^ 2 * ((∑ k, s.2 k ^ 2) * ∑ k, g k ^ 2) := by
          rw [clockMean, mul_pow]
          exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)
        have h2 : 0 ≤ (∑ k, s.2 k)⁻¹ ^ 2 * ∑ k, s.2 k ^ 2 := by positivity
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [hle g l, sq_nonneg (g l + clockMean g s)]
  have hint3 : Integrable (fun g ↦ (g i - g k) ^ 2 * stateLikelihood g s) π :=
    integrable_mul_stateLikelihood hS ha (by fun_prop) (D := 4) fun g ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [hle g i, hle g k, sq_nonneg (g i + g k)]
  -- the exchange of the two arms
  set v : (α → ℝ) → ℝ := fun g ↦ (s.1 i - s.1 k) / 2 * (g i - g k) -
    (s.2 i - s.2 k) / 4 * ((g i - clockMean g s) ^ 2 - (g k - clockMean g s) ^ 2) -
    (s.2 i - s.2 k) ^ 2 / (4 * ∑ k, s.2 k) * (g i - g k) ^ 2 with hv
  set σ : (α → ℝ) → α → ℝ := fun g l ↦ g (Equiv.swap i k l) with hσ
  have hσσ : ∀ g, σ (σ g) = g := fun g ↦ funext fun l ↦ by simp [hσ]
  have hΛ : ∀ g, stateLikelihood g s = Real.exp (2 * v g) * stateLikelihood (σ g) s := fun g ↦
    stateLikelihood_eq_exp_mul_swap hu.ne' hik g
  have hvσ : ∀ g, v (σ g) = -v g := fun g ↦ by
    have h1 := hΛ g
    rw [hΛ (σ g), hσσ, ← mul_assoc, ← Real.exp_add] at h1
    have h2 := (Real.exp_eq_one_iff _).1 ((mul_eq_right₀ (Real.exp_ne_zero _)).1 h1.symm)
    linarith
  have hpres : MeasurePreserving σ π π := ⟨measurable_perm_coord _, hπ.map_perm _⟩
  -- `∫ v Λ` in two ways
  have hfun : (fun g ↦ v g * stateLikelihood g s) = fun g ↦
      (s.1 i - s.1 k) / 2 * (g i * stateLikelihood g s - g k * stateLikelihood g s) -
      (s.2 i - s.2 k) / 4 * ((g i - clockMean g s) ^ 2 * stateLikelihood g s -
        (g k - clockMean g s) ^ 2 * stateLikelihood g s) -
      (s.2 i - s.2 k) ^ 2 / (4 * ∑ k, s.2 k) * ((g i - g k) ^ 2 * stateLikelihood g s) :=
    funext fun g ↦ by simp only [hv]; ring
  have hi1 := ((hint1 i).sub (hint1 k)).const_mul ((s.1 i - s.1 k) / 2)
  have hi2 := ((hint2 i).sub (hint2 k)).const_mul ((s.2 i - s.2 k) / 4)
  have hi3 := hint3.const_mul ((s.2 i - s.2 k) ^ 2 / (4 * ∑ k, s.2 k))
  have hvi : Integrable (fun g ↦ v g * stateLikelihood g s) π := by
    rw [hfun]
    exact (hi1.sub hi2).sub hi3
  have hval : ∫ g, v g * stateLikelihood g s ∂π =
      -((s.2 i - s.2 k) / 4 * (∫ g, (g i - clockMean g s) ^ 2 * stateLikelihood g s ∂π -
        ∫ g, (g k - clockMean g s) ^ 2 * stateLikelihood g s ∂π)) -
      (s.2 i - s.2 k) ^ 2 / (4 * ∑ k, s.2 k) *
        ∫ g, (g i - g k) ^ 2 * stateLikelihood g s ∂π := by
    rw [hfun]
    refine (integral_sub (hi1.sub hi2) hi3).trans ?_
    refine (congrArg (· - _) (integral_sub hi1 hi2)).trans ?_
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sub' (hint1 i) (hint1 k), integral_sub' (hint2 i) (hint2 k), htie]
    ring
  have hsym : ∫ g, v g * (stateLikelihood g s - stateLikelihood (σ g) s) ∂π =
      2 * ∫ g, v g * stateLikelihood g s ∂π := by
    have h1 : Integrable (fun g ↦ v (σ g) * stateLikelihood (σ g) s) π :=
      hpres.integrable_comp_of_integrable hvi
    have h2 : ∫ g, v (σ g) * stateLikelihood (σ g) s ∂π = ∫ g, v g * stateLikelihood g s ∂π := by
      conv_rhs => rw [← hpres.map_eq]
      exact (integral_map hpres.measurable.aemeasurable
        (by rw [hpres.map_eq]; exact hvi.aestronglyMeasurable)).symm
    rw [two_mul]
    nth_rw 2 [← h2]
    rw [← integral_add hvi h1]
    exact integral_congr_ae (.of_forall fun g ↦ by simp only [hvσ]; ring)
  have hdiff : ∀ g, v g * (stateLikelihood g s - stateLikelihood (σ g) s) =
      v g * (Real.exp (2 * v g) - 1) * stateLikelihood (σ g) s := fun g ↦ by
    rw [hΛ g]
    ring
  have hnn : ∀ g, 0 ≤ v g * (stateLikelihood g s - stateLikelihood (σ g) s) := fun g ↦ by
    rw [hdiff]
    refine mul_nonneg ?_ (Real.exp_nonneg _)
    rcases le_total 0 (v g) with h | h
    · exact mul_nonneg h (sub_nonneg.2 (Real.one_le_exp (by linarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 (Real.exp_le_one_iff.2 (by linarith)))
  have hpos : 0 ≤ ∫ g, v g * (stateLikelihood g s - stateLikelihood (σ g) s) ∂π :=
    integral_nonneg fun g ↦ hnn g
  rw [hsym] at hpos
  refine ⟨fun hai ↦ ?_, fun hai ↦ ?_⟩
  · -- equal clocks: `v = (y_i - y_k) (g_i - g_k) / 2`
    by_contra hy
    have hzero : ∫ g, v g * (stateLikelihood g s - stateLikelihood (σ g) s) ∂π = 0 := by
      rw [hsym, hval, hai]
      simp
    have hi : Integrable (fun g ↦ v g * (stateLikelihood g s - stateLikelihood (σ g) s)) π :=
      (hvi.add (hpres.integrable_comp_of_integrable hvi)).congr
        (.of_forall fun g ↦ by simp only [Pi.add_apply, Function.comp_apply, hvσ]; ring)
    refine hnd.ne' (measure_mono_null (fun g hg ↦ ?_)
      ((integral_eq_zero_iff_of_nonneg hnn hi).1 hzero))
    have hv0 : v g ≠ 0 := by
      simp only [hv, hai, sub_self, zero_div, zero_mul, sub_zero, ne_eq, zero_pow two_ne_zero]
      exact mul_ne_zero (div_ne_zero (sub_ne_zero.2 hy) two_ne_zero) (sub_ne_zero.2 hg)
    change v g * (stateLikelihood g s - stateLikelihood (σ g) s) ≠ 0
    rw [hdiff]
    refine mul_ne_zero (mul_ne_zero hv0 (sub_ne_zero.2 fun h ↦ hv0 ?_)) (Real.exp_ne_zero _)
    linarith [(Real.exp_eq_one_iff _).1 h]
  · have hA : 0 < ∫ g, (g i - g k) ^ 2 * stateLikelihood g s ∂π := by
      refine (integral_pos_iff_support_of_nonneg
        (fun g ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) hint3).2
        (hnd.trans_le (measure_mono fun g hg ↦ ?_))
      exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 hg)) (Real.exp_ne_zero _)
    have hd : 0 < s.2 i - s.2 k := sub_pos.2 hai
    have h1 : 0 < (s.2 i - s.2 k) ^ 2 / (4 * ∑ k, s.2 k) *
      ∫ g, (g i - g k) ^ 2 * stateLikelihood g s ∂π := by positivity
    rw [hval] at hpos
    by_contra! hq
    have h2 := mul_nonneg (div_pos hd four_pos).le (sub_nonneg.2 hq)
    linarith

end Swap

/-- [INC-P017, Lemma `lem:informative`, (i) and (ii)] Let `t ∈ (0, 1]`, let `s = (y, a)` be a state
and let `i ≠ k` be two arms with `m_i(t, s) = m_k(t, s)`. (i) If `a_i = a_k`, then `y_i = y_k`.
(ii) If `a_i > a_k`, then `q_i(t, s) < q_k(t, s)`. -/
theorem informative
    {α : Type*} [Fintype α] [Nontrivial α]
    {ρ : MeasureTheory.Measure (α → ℝ)} [MeasureTheory.IsFiniteMeasure ρ]
    (hρ : Incognita.StochasticBandits.LimitGame.IsExchangeablePrior ρ)
    (hnd : ∀ j l : α, j ≠ l → 0 < ρ {g | g j ≠ g l})
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) {s : (α → ℝ) × (α → ℝ)}
    (hs : s ∈ Incognita.StochasticBandits.LimitGame.stateSpace α) {i k : α} (hik : i ≠ k)
    (htie : Incognita.StochasticBandits.LimitGame.postMean ρ t s i =
      Incognita.StochasticBandits.LimitGame.postMean ρ t s k) :
    (s.2 i = s.2 k → s.1 i = s.1 k) ∧
    (s.2 k < s.2 i → Incognita.StochasticBandits.LimitGame.postDispersion ρ t s i <
      Incognita.StochasticBandits.LimitGame.postDispersion ρ t s k) := by
  have hr : (√t)⁻¹ ≠ 0 := (inv_pos.2 (Real.sqrt_pos.2 ht.1)).ne'
  have hfin : IsFiniteMeasure (scaledPrior t ρ) := by
    unfold scaledPrior
    infer_instance
  refine integral_swap_of_tie (hρ.scaledPrior t) hs.2.1 hik ?_ htie
  have hm : MeasurableSet {g : α → ℝ | g i ≠ g k} :=
    (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply k)).compl
  rw [scaledPrior, Measure.map_apply (by fun_prop) hm]
  convert hnd i k hik using 2
  ext g
  simp [hr]

end Incognita.P017
