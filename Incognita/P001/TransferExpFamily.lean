/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.Minimax
public import Incognita.StochasticBandits.LimitGame
public import Mathlib.Analysis.Calculus.Taylor
public import LMLExplore.Probability.Moments.Tilted

/-! # P001, `thm:lowEF`: the steps that do not need the embedding

Steps of the proof of the frozen statement `Incognita.Statements.P001.transfer_expFamily`
[INC-P001, Theorem `thm:lowEF`] that do not need Skorokhod's embedding of the rewards (Steps 1–3,
5 and the probabilistic part of Step 6, not proved yet). Throughout, `ψ = cgf id ρ` is the
log-partition function of the family, `J = [θ₀ - β, θ₀ + β] ⊆ int Θ`, and `δ_k = h_k/(σ √T)`.

* Taylor's formula for a function analytic on an interval: `exists_taylor_of_analyticOnNhd`, and
  the bounds that the proof draws from `|f'''| ≤ C` on the interval:
  `abs_iteratedDeriv_two_sub_le` (`|f''(x) - f''(y)| ≤ C |x - y|`),
  `abs_deriv_sub_deriv_sub_le` (Step 4, the mean value theorem for `f'`),
  `abs_taylor_two_le` (Step 6, `|q(δ)| ≤ C |δ|³/6`) and
  `second_diff_le_of_abs_iteratedDeriv_three_le` (Step 6, the second difference
  `f(a + 2δ) - 2 f(a + δ) + f(a) ≤ δ² (f''(a) + 2 C |δ|)`).
* `abs_iteratedDeriv_three_le_sSup`: `C₃ = sup_J |ψ'''|` bounds `|ψ'''|` on `J`.
* Setting: `transfer_expFamily_setting` (`σ > 0`, `η_T ≤ 1/2` and the window `|δ_k| ≤ β/2` for
  `T ≥ T₁`, so that the instances are defined).
* The log-partition function near `θ₀`: `abs_deriv_cgf_sub_le` (Step 4, the gaps),
  `mul_abs_cgf_taylor_le` and `mul_cgf_second_diff_le` (Step 6, `T |q(δ_k)|` and
  `T [ψ(θ₀ + 2δ_k) - 2ψ(θ₀ + δ_k) + ψ(θ₀)]`), `integral_exp_sq_expFamily` (Step 6, the Laplace
  transform of the squared likelihood ratio); `gap_expFamily_eq` (the gaps of `ν^{T,h}`).
* Step 7 and the claims (ii), (iii): `transfer_bounds_of_gap`, `transfer_value_bounds`.
* `transfer_expFamily_of_coupling`: the frozen statement, given the coupling of Steps 1–3, 5 and 6
  (a limit policy `Q̃` for each learner, the regret formula `(eq:low-regret)` with weights
  `N_k ≥ 0`, the bound `|𝓔_h| ≤ ε_T` and `r(Q̃, h) ≤ 2H`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal

namespace Incognita.P001

/-! ### Taylor's formula on an interval -/

section Taylor

variable {f : ℝ → ℝ} {s : Set ℝ}

/-- **Taylor's formula** with the Lagrange remainder, for a function analytic on a set containing
the segment `[x₀, x]`: `f(x) = ∑_{k ≤ n} f^{(k)}(x₀) (x - x₀)^k / k! + f^{(n+1)}(z) (x - x₀)^{n+1}
/ (n+1)!` for some `z` of the segment (Mathlib's `taylor_mean_remainder_lagrange_iteratedDeriv`,
with the derivatives within the segment replaced by the derivatives). -/
lemma exists_taylor_of_analyticOnNhd (hf : AnalyticOnNhd ℝ f s) {x₀ x : ℝ}
    (hs : uIcc x₀ x ⊆ s) (n : ℕ) :
    ∃ z ∈ uIcc x₀ x, f x = ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f x₀ * (x - x₀) ^ k / k.factorial +
      iteratedDeriv (n + 1) f z * (x - x₀) ^ (n + 1) / (n + 1).factorial := by
  rcases eq_or_ne x₀ x with rfl | hx
  · refine ⟨x₀, left_mem_uIcc, ?_⟩
    simp [Finset.sum_range_succ']
  have hu : UniqueDiffOn ℝ (uIcc x₀ x) := uniqueDiffOn_uIcc hx
  obtain ⟨z, hz, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx
    ((hf.mono hs).contDiffOn hu)
  refine ⟨z, uIoo_subset_uIcc_self hz, ?_⟩
  rw [taylor_within_apply] at h
  have hsum : ∀ k ∈ Finset.range (n + 1),
      ((k.factorial : ℝ)⁻¹ * (x - x₀) ^ k) • iteratedDerivWithin k f (uIcc x₀ x) x₀ =
        iteratedDeriv k f x₀ * (x - x₀) ^ k / k.factorial := by
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf _ (hs left_mem_uIcc)).contDiffAt
      left_mem_uIcc, smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hsum] at h
  linarith

/-- A point of the segment `[p, q]` is as close to `a` as the farther end. -/
lemma abs_sub_le_of_mem_uIcc {p q z a r : ℝ} (hz : z ∈ uIcc p q) (hp : |p - a| ≤ r)
    (hq : |q - a| ≤ r) : |z - a| ≤ r := by
  rw [abs_le] at hp hq ⊢
  rcases mem_uIcc.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith

variable {l u C : ℝ}

/-- The successive derivatives of a function analytic on a set are analytic on it. -/
lemma analyticOnNhd_iteratedDeriv (hf : AnalyticOnNhd ℝ f s) (n : ℕ) :
    AnalyticOnNhd ℝ (iteratedDeriv n f) s := by
  rw [iteratedDeriv_eq_iterate]
  exact hf.iterated_deriv n

/-- If `|f'''| ≤ C` on an interval, `|f''(x) - f''(y)| ≤ C |x - y|` on it. -/
lemma abs_iteratedDeriv_two_sub_le (hf : AnalyticOnNhd ℝ f (Icc l u))
    (hC : ∀ x ∈ Icc l u, |iteratedDeriv 3 f x| ≤ C) {x y : ℝ} (hx : x ∈ Icc l u)
    (hy : y ∈ Icc l u) :
    |iteratedDeriv 2 f x - iteratedDeriv 2 f y| ≤ C * |x - y| := by
  have hs : uIcc y x ⊆ Icc l u := uIcc_subset_Icc hy hx
  obtain ⟨z, hz, h⟩ := exists_taylor_of_analyticOnNhd (analyticOnNhd_iteratedDeriv hf 2) hs 0
  have h3 : iteratedDeriv 1 (iteratedDeriv 2 f) = iteratedDeriv 3 f := by
    rw [iteratedDeriv_one, ← iteratedDeriv_succ]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, iteratedDeriv_zero, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, mul_one, pow_one, Nat.factorial_one, h3] at h
  rw [h, add_sub_cancel_left, abs_mul]
  exact mul_le_mul_of_nonneg_right (hC z (hs hz)) (abs_nonneg _)

/-- **The mean value theorem for `f'`** (Step 4 of the proof of [INC-P001, Theorem `thm:lowEF`]):
if `|f'''| ≤ C` on an interval and `x, y` are within `r` of its point `c`, then
`|f'(x) - f'(y) - f''(c) (x - y)| ≤ C r |x - y|`. -/
lemma abs_deriv_sub_deriv_sub_le (hf : AnalyticOnNhd ℝ f (Icc l u))
    (hC : ∀ x ∈ Icc l u, |iteratedDeriv 3 f x| ≤ C) {x y c r : ℝ} (hx : x ∈ Icc l u)
    (hy : y ∈ Icc l u) (hc : c ∈ Icc l u) (hxc : |x - c| ≤ r) (hyc : |y - c| ≤ r) :
    |deriv f x - deriv f y - iteratedDeriv 2 f c * (x - y)| ≤ C * r * |x - y| := by
  have hs : uIcc y x ⊆ Icc l u := uIcc_subset_Icc hy hx
  have hd : AnalyticOnNhd ℝ (deriv f) (Icc l u) := by
    simpa [iteratedDeriv_one] using analyticOnNhd_iteratedDeriv hf 1
  obtain ⟨z, hz, h⟩ := exists_taylor_of_analyticOnNhd hd hs 0
  have h2 : iteratedDeriv 1 (deriv f) = iteratedDeriv 2 f := by
    rw [iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, iteratedDeriv_zero, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, mul_one, pow_one, Nat.factorial_one, h2] at h
  have hzc : |z - c| ≤ r := abs_sub_le_of_mem_uIcc hz hyc hxc
  have h' := abs_iteratedDeriv_two_sub_le hf hC (hs hz) hc
  rw [h, add_sub_cancel_left, ← sub_mul, abs_mul]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC c hc)
  exact mul_le_mul_of_nonneg_right (h'.trans (mul_le_mul_of_nonneg_left hzc hC0))
    (abs_nonneg _)

/-- **Taylor's formula of order two** (Step 6 of the proof of [INC-P001, Theorem `thm:lowEF`]): if
`|f'''| ≤ C` on an interval containing `x₀` and `x`,
`|f(x) - f(x₀) - f'(x₀) (x - x₀) - f''(x₀) (x - x₀)²/2| ≤ C |x - x₀|³/6`. -/
lemma abs_taylor_two_le (hf : AnalyticOnNhd ℝ f (Icc l u))
    (hC : ∀ x ∈ Icc l u, |iteratedDeriv 3 f x| ≤ C) {x₀ x : ℝ} (hx₀ : x₀ ∈ Icc l u)
    (hx : x ∈ Icc l u) :
    |f x - f x₀ - deriv f x₀ * (x - x₀) - iteratedDeriv 2 f x₀ * (x - x₀) ^ 2 / 2| ≤
      C * |x - x₀| ^ 3 / 6 := by
  have hs : uIcc x₀ x ⊆ Icc l u := uIcc_subset_Icc hx₀ hx
  obtain ⟨z, hz, h⟩ := exists_taylor_of_analyticOnNhd hf hs 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, iteratedDeriv_zero,
    iteratedDeriv_one, pow_zero, pow_one, Nat.factorial, Nat.cast_one, Nat.cast_ofNat,
    Nat.succ_eq_add_one, zero_add, Nat.reduceAdd, Nat.reduceMul] at h
  have he : f x - f x₀ - deriv f x₀ * (x - x₀) - iteratedDeriv 2 f x₀ * (x - x₀) ^ 2 / 2 =
      iteratedDeriv 3 f z * (x - x₀) ^ 3 / 6 := by
    rw [h]; norm_num; ring
  rw [he, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  gcongr
  exact hC z (hs hz)

/-- **The second difference** (Step 6 of the proof of [INC-P001, Theorem `thm:lowEF`]): if
`|f'''| ≤ C` on an interval containing `a`, `a + δ` and `a + 2δ`,
`f(a + 2δ) - 2 f(a + δ) + f(a) ≤ δ² (f''(a) + 2 C |δ|)`. -/
lemma second_diff_le_of_abs_iteratedDeriv_three_le (hf : AnalyticOnNhd ℝ f (Icc l u))
    (hC : ∀ x ∈ Icc l u, |iteratedDeriv 3 f x| ≤ C) {a δ : ℝ} (ha : a ∈ Icc l u)
    (ha1 : a + δ ∈ Icc l u) (ha2 : a + 2 * δ ∈ Icc l u) :
    f (a + 2 * δ) - 2 * f (a + δ) + f a ≤ δ ^ 2 * (iteratedDeriv 2 f a + 2 * C * |δ|) := by
  have hs1 : uIcc (a + δ) (a + 2 * δ) ⊆ Icc l u := uIcc_subset_Icc ha1 ha2
  have hs2 : uIcc (a + δ) a ⊆ Icc l u := uIcc_subset_Icc ha1 ha
  obtain ⟨z₁, hz₁, h₁⟩ := exists_taylor_of_analyticOnNhd hf hs1 1
  obtain ⟨z₂, hz₂, h₂⟩ := exists_taylor_of_analyticOnNhd hf hs2 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, iteratedDeriv_zero,
    iteratedDeriv_one, pow_zero, pow_one, Nat.factorial, Nat.cast_one, Nat.cast_ofNat,
    Nat.succ_eq_add_one, zero_add, Nat.reduceAdd, Nat.reduceMul] at h₁ h₂
  have hb : ∀ z, |z - a| ≤ 2 * |δ| → z ∈ Icc l u →
      iteratedDeriv 2 f z ≤ iteratedDeriv 2 f a + 2 * C * |δ| := by
    intro z hz hzI
    have h := abs_iteratedDeriv_two_sub_le hf hC hzI ha
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC a ha)
    have := (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left hz hC0))
    linarith
  have hδ0 : |a - a| ≤ 2 * |δ| := by simp
  have hδ1 : |a + δ - a| ≤ 2 * |δ| := by rw [add_sub_cancel_left]; linarith [abs_nonneg δ]
  have hδ2 : |a + 2 * δ - a| ≤ 2 * |δ| := by
    rw [add_sub_cancel_left, abs_mul, abs_two]
  have b₁ := hb z₁ (abs_sub_le_of_mem_uIcc hz₁ hδ1 hδ2) (hs1 hz₁)
  have b₂ := hb z₂ (abs_sub_le_of_mem_uIcc hz₂ hδ1 hδ0) (hs2 hz₂)
  have e₁ : a + 2 * δ - (a + δ) = δ := by ring
  have e₂ : a - (a + δ) = -δ := by ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  have hsq : 0 ≤ δ ^ 2 := sq_nonneg δ
  have key : f (a + 2 * δ) - 2 * f (a + δ) + f a =
      δ ^ 2 * (iteratedDeriv 2 f z₁ + iteratedDeriv 2 f z₂) / 2 := by
    rw [h₁, h₂]; norm_num; ring
  rw [key]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add b₁ b₂) hsq]

/-- On a compact interval, a function analytic on it has `|f'''|` bounded by its supremum there. -/
lemma abs_iteratedDeriv_three_le_sSup (hf : AnalyticOnNhd ℝ f (Icc l u)) {x : ℝ}
    (hx : x ∈ Icc l u) :
    |iteratedDeriv 3 f x| ≤ sSup ((fun θ ↦ |iteratedDeriv 3 f θ|) '' Icc l u) :=
  le_csSup (isCompact_Icc.bddAbove_image (analyticOnNhd_iteratedDeriv hf 3).continuousOn.abs)
    (mem_image_of_mem _ hx)

end Taylor

/-! ### The setting of the proof -/

section Setting

variable {α : Type*}

/-- `|h_k| ≤ H = max_{h ∈ S} |h|_∞` for `h` in the compact set `S`. -/
lemma abs_apply_le_sSup_norm [Fintype α] {S : Set (α → ℝ)} (hS : IsCompact S) {h : α → ℝ}
    (hh : h ∈ S) (k : α) : |h k| ≤ sSup ((fun h : α → ℝ ↦ ‖h‖) '' S) := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm h k).trans
    (le_csSup (hS.image continuous_norm).bddAbove (mem_image_of_mem _ hh))

/-- `|max_i h_i| ≤ H` when every `|h_k| ≤ H`. -/
lemma abs_iSup_le [Finite α] [Nonempty α] {h : α → ℝ} {H : ℝ} (hH : ∀ k, |h k| ≤ H) :
    |⨆ i, h i| ≤ H := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := h)
  rw [← hi]
  exact hH i

/-- The local gaps `max_i h_i - h_k` are nonnegative. -/
lemma sub_iSup_nonneg [Finite α] (h : α → ℝ) (k : α) : 0 ≤ (⨆ i, h i) - h k :=
  sub_nonneg.2 (le_ciSup (Finite.bddAbove_range h) k)

/-- The window of the instances (Setting of the proof of [INC-P001, Theorem `thm:lowEF`]): for
`T ≥ (2H/(σβ))²` and `|x| ≤ H`, `|x/(σ √T)| ≤ β/2`, so that `θ₀ + δ_k` and `θ₀ + 2δ_k` lie in
`J = [θ₀ - β, θ₀ + β]`. -/
lemma abs_div_mul_sqrt_le_half {σ β H T x : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hH : 0 < H)
    (hT : (2 * H / (σ * β)) ^ 2 ≤ T) (hx : |x| ≤ H) : |x / (σ * Real.sqrt T)| ≤ β / 2 := by
  have hs : 2 * H / (σ * β) ≤ Real.sqrt T := Real.le_sqrt_of_sq_le hT
  have hpos : 0 < σ * Real.sqrt T :=
    mul_pos hσ ((div_pos (by positivity) (mul_pos hσ hβ)).trans_le hs)
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have : 2 * H ≤ σ * β * Real.sqrt T := by
    rw [div_le_iff₀ (mul_pos hσ hβ)] at hs
    linarith
  nlinarith

/-- `η_T = C₃ H/(σ³ √T) ≤ 1/2` for `T ≥ (2 C₃ H/σ³)²`, when `T > 0` (Setting of the proof of
[INC-P001, Theorem `thm:lowEF`]). -/
lemma div_mul_sqrt_le_half {σ C H T : ℝ} (hσ : 0 < σ) (hT0 : 0 < T)
    (hT : (2 * C * H / σ ^ 3) ^ 2 ≤ T) : C * H / (σ ^ 3 * Real.sqrt T) ≤ 1 / 2 := by
  have hs : 2 * C * H / σ ^ 3 ≤ Real.sqrt T := Real.le_sqrt_of_sq_le hT
  have hpos : 0 < σ ^ 3 * Real.sqrt T := mul_pos (pow_pos hσ 3) (Real.sqrt_pos.2 hT0)
  rw [div_le_iff₀ (pow_pos hσ 3)] at hs
  rw [div_le_iff₀ hpos]
  nlinarith

end Setting

/-! ### The log-partition function near `θ₀` -/

section LogPartition

variable {ρ : Measure ℝ} {θ₀ β C₃ σ H T : ℝ}

/-- `ψ = cgf id ρ` is analytic on `J = [θ₀ - β, θ₀ + β] ⊆ int Θ`. -/
lemma analyticOnNhd_cgf_Icc (hJ : Icc (θ₀ - β) (θ₀ + β) ⊆ interior (integrableExpSet id ρ)) :
    AnalyticOnNhd ℝ (cgf id ρ) (Icc (θ₀ - β) (θ₀ + β)) :=
  analyticOnNhd_cgf.mono hJ

/-- The point `θ₀ + x/(σ √T)` lies in `J` when `|x/(σ √T)| ≤ β/2`, and so does
`θ₀ + 2 x/(σ √T)`. -/
lemma add_mem_Icc_of_abs_le_half {θ₀ β δ : ℝ} (hδ : |δ| ≤ β / 2) :
    θ₀ + δ ∈ Icc (θ₀ - β) (θ₀ + β) ∧ θ₀ + 2 * δ ∈ Icc (θ₀ - β) (θ₀ + β) := by
  rw [abs_le] at hδ
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- **Step 4** of the proof of [INC-P001, Theorem `thm:lowEF`], the gaps: for `|x|, |y| ≤ H` with
`|x/(σ √T)|, |y/(σ √T)| ≤ β/2`, `σ² = ψ''(θ₀)` and `|ψ'''| ≤ C₃` on `J`,
`|ψ'(θ₀ + x/(σ √T)) - ψ'(θ₀ + y/(σ √T)) - σ (x - y)/√T| ≤ η_T σ |x - y|/√T` with
`η_T = C₃ H/(σ³ √T)`. With `x = max_i h_i` and `y = h_k`, the gap `Δ_k` of the instance is within
`η_T` (relatively) of `σ (max_i h_i - h_k)/√T`. -/
lemma abs_deriv_cgf_sub_le (hJ : Icc (θ₀ - β) (θ₀ + β) ⊆ interior (integrableExpSet id ρ))
    (hC : ∀ θ ∈ Icc (θ₀ - β) (θ₀ + β), |iteratedDeriv 3 (cgf id ρ) θ| ≤ C₃)
    (hσ : 0 < σ) (hσ2 : σ ^ 2 = iteratedDeriv 2 (cgf id ρ) θ₀) (hβ : 0 < β) (hT : 0 < T)
    {x y : ℝ} (hx : |x| ≤ H) (hy : |y| ≤ H) (hxβ : |x / (σ * Real.sqrt T)| ≤ β / 2)
    (hyβ : |y / (σ * Real.sqrt T)| ≤ β / 2) :
    |deriv (cgf id ρ) (θ₀ + x / (σ * Real.sqrt T)) - deriv (cgf id ρ) (θ₀ + y / (σ * Real.sqrt T))
        - σ * (x - y) / Real.sqrt T| ≤
      C₃ * H / (σ ^ 3 * Real.sqrt T) * (σ * |x - y| / Real.sqrt T) := by
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hs : 0 < σ * Real.sqrt T := mul_pos hσ hsT
  have h0 : θ₀ ∈ Icc (θ₀ - β) (θ₀ + β) := ⟨by linarith, by linarith⟩
  have hr : ∀ z, |z| ≤ H → |θ₀ + z / (σ * Real.sqrt T) - θ₀| ≤ H / (σ * Real.sqrt T) := by
    intro z hz
    rw [add_sub_cancel_left, abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right hz hs.le
  have h := abs_deriv_sub_deriv_sub_le (analyticOnNhd_cgf_Icc hJ) hC
    (add_mem_Icc_of_abs_le_half hxβ).1 (add_mem_Icc_of_abs_le_half hyβ).1 h0 (hr x hx) (hr y hy)
  have e1 : iteratedDeriv 2 (cgf id ρ) θ₀ *
      (θ₀ + x / (σ * Real.sqrt T) - (θ₀ + y / (σ * Real.sqrt T))) = σ * (x - y) / Real.sqrt T := by
    rw [← hσ2]; field_simp; ring
  have e2 : |θ₀ + x / (σ * Real.sqrt T) - (θ₀ + y / (σ * Real.sqrt T))| =
      |x - y| / (σ * Real.sqrt T) := by
    rw [add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hs]
  rw [e1, e2] at h
  refine h.trans (le_of_eq ?_)
  field_simp

/-- **Step 6** of the proof of [INC-P001, Theorem `thm:lowEF`], Taylor's formula: with
`δ = x/(σ √T)`, `|x| ≤ H`, `|δ| ≤ β/2`, `σ² = ψ''(θ₀)` and `|ψ'''| ≤ C₃` on `J`, the remainder
`q(δ) = ψ(θ₀ + δ) - ψ(θ₀) - δ ψ'(θ₀) - σ² δ²/2` has `T |q(δ)| ≤ C₃ H³/(6 σ³ √T)`. -/
lemma mul_abs_cgf_taylor_le (hJ : Icc (θ₀ - β) (θ₀ + β) ⊆ interior (integrableExpSet id ρ))
    (hC : ∀ θ ∈ Icc (θ₀ - β) (θ₀ + β), |iteratedDeriv 3 (cgf id ρ) θ| ≤ C₃)
    (hσ : 0 < σ) (hσ2 : σ ^ 2 = iteratedDeriv 2 (cgf id ρ) θ₀) (hβ : 0 < β) (hT : 0 < T)
    {x : ℝ} (hx : |x| ≤ H) (hxβ : |x / (σ * Real.sqrt T)| ≤ β / 2) :
    T * |cgf id ρ (θ₀ + x / (σ * Real.sqrt T)) - cgf id ρ θ₀ -
        x / (σ * Real.sqrt T) * deriv (cgf id ρ) θ₀ - σ ^ 2 / 2 * (x / (σ * Real.sqrt T)) ^ 2| ≤
      C₃ * H ^ 3 / (6 * σ ^ 3 * Real.sqrt T) := by
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hs : 0 < σ * Real.sqrt T := mul_pos hσ hsT
  have h0 : θ₀ ∈ Icc (θ₀ - β) (θ₀ + β) := ⟨by linarith, by linarith⟩
  have h := abs_taylor_two_le (analyticOnNhd_cgf_Icc hJ) hC h0 (add_mem_Icc_of_abs_le_half hxβ).1
  rw [add_sub_cancel_left, ← hσ2] at h
  have hC0 : 0 ≤ C₃ := (abs_nonneg _).trans (hC θ₀ h0)
  have hδ : |x / (σ * Real.sqrt T)| ≤ H / (σ * Real.sqrt T) := by
    rw [abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right hx hs.le
  have hTsq : T = Real.sqrt T ^ 2 := (Real.sq_sqrt hT.le).symm
  calc T * |cgf id ρ (θ₀ + x / (σ * Real.sqrt T)) - cgf id ρ θ₀ -
        x / (σ * Real.sqrt T) * deriv (cgf id ρ) θ₀ - σ ^ 2 / 2 * (x / (σ * Real.sqrt T)) ^ 2|
      = T * |cgf id ρ (θ₀ + x / (σ * Real.sqrt T)) - cgf id ρ θ₀ -
        deriv (cgf id ρ) θ₀ * (x / (σ * Real.sqrt T)) -
          σ ^ 2 * (x / (σ * Real.sqrt T)) ^ 2 / 2| := by ring_nf
    _ ≤ T * (C₃ * (H / (σ * Real.sqrt T)) ^ 3 / 6) := by
        gcongr
        exact h.trans (by gcongr)
    _ = C₃ * H ^ 3 / (6 * σ ^ 3 * Real.sqrt T) := by
        nth_rewrite 1 [hTsq]; field_simp

/-- **Step 6** of the proof of [INC-P001, Theorem `thm:lowEF`], the second difference: with
`δ = x/(σ √T)`, `|x| ≤ H`, `|δ| ≤ β/2`, `σ² = ψ''(θ₀)` and `|ψ'''| ≤ C₃` on `J`,
`T [ψ(θ₀ + 2δ) - 2ψ(θ₀ + δ) + ψ(θ₀)] ≤ x² (1 + 2 η_T)` with `η_T = C₃ H/(σ³ √T)`. -/
lemma mul_cgf_second_diff_le (hJ : Icc (θ₀ - β) (θ₀ + β) ⊆ interior (integrableExpSet id ρ))
    (hC : ∀ θ ∈ Icc (θ₀ - β) (θ₀ + β), |iteratedDeriv 3 (cgf id ρ) θ| ≤ C₃)
    (hσ : 0 < σ) (hσ2 : σ ^ 2 = iteratedDeriv 2 (cgf id ρ) θ₀) (hβ : 0 < β) (hT : 0 < T)
    {x : ℝ} (hx : |x| ≤ H) (hxβ : |x / (σ * Real.sqrt T)| ≤ β / 2) :
    T * (cgf id ρ (θ₀ + 2 * (x / (σ * Real.sqrt T))) -
        2 * cgf id ρ (θ₀ + x / (σ * Real.sqrt T)) + cgf id ρ θ₀) ≤
      x ^ 2 * (1 + 2 * (C₃ * H / (σ ^ 3 * Real.sqrt T))) := by
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hs : 0 < σ * Real.sqrt T := mul_pos hσ hsT
  have h0 : θ₀ ∈ Icc (θ₀ - β) (θ₀ + β) := ⟨by linarith, by linarith⟩
  have h := second_diff_le_of_abs_iteratedDeriv_three_le (analyticOnNhd_cgf_Icc hJ) hC h0
    (add_mem_Icc_of_abs_le_half hxβ).1 (add_mem_Icc_of_abs_le_half hxβ).2
  rw [← hσ2] at h
  have hC0 : 0 ≤ C₃ := (abs_nonneg _).trans (hC θ₀ h0)
  have hδ : |x / (σ * Real.sqrt T)| ≤ H / (σ * Real.sqrt T) := by
    rw [abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right hx hs.le
  have hTsq : T = Real.sqrt T ^ 2 := (Real.sq_sqrt hT.le).symm
  calc T * (cgf id ρ (θ₀ + 2 * (x / (σ * Real.sqrt T))) -
        2 * cgf id ρ (θ₀ + x / (σ * Real.sqrt T)) + cgf id ρ θ₀)
      ≤ T * ((x / (σ * Real.sqrt T)) ^ 2 *
          (σ ^ 2 + 2 * C₃ * (H / (σ * Real.sqrt T)))) := by
        gcongr
        exact h.trans (by gcongr)
    _ = x ^ 2 * (1 + 2 * (C₃ * H / (σ ^ 3 * Real.sqrt T))) := by
        nth_rewrite 1 [hTsq]; field_simp

/-- **Step 6** of the proof of [INC-P001, Theorem `thm:lowEF`], the Laplace transform: the square
of the density `dν_{θ₀+δ}/dν_{θ₀}(x) = exp(δ x - (ψ(θ₀ + δ) - ψ(θ₀)))` has mean
`exp(ψ(θ₀ + 2δ) - 2ψ(θ₀ + δ) + ψ(θ₀))` under `ν_{θ₀}`, when `θ₀ + 2δ ∈ Θ` (each factor of
`E_0[L_h²]`; with `mul_cgf_second_diff_le`, its `T`-th power is at most `e^{h_k² (1 + 2η_T)}`). -/
lemma integral_exp_sq_expFamily [NeZero ρ] {δ : ℝ} (h0 : θ₀ ∈ integrableExpSet id ρ)
    (h2 : θ₀ + 2 * δ ∈ integrableExpSet id ρ) :
    ∫ x, Real.exp (δ * x - (cgf id ρ (θ₀ + δ) - cgf id ρ θ₀)) ^ 2 ∂(ρ.expFamily id θ₀) =
      Real.exp (cgf id ρ (θ₀ + 2 * δ) - 2 * cgf id ρ (θ₀ + δ) + cgf id ρ θ₀) := by
  have : IsProbabilityMeasure (ρ.expFamily id θ₀) := Measure.isProbabilityMeasure_expFamily h0
  have hint : Integrable (fun x ↦ Real.exp (2 * δ * id x)) (ρ.expFamily id θ₀) :=
    (Measure.integrable_exp_mul_expFamily_iff h0).2 h2
  have hm := exp_cgf hint
  rw [Measure.cgf_expFamily h0 h2] at hm
  calc ∫ x, Real.exp (δ * x - (cgf id ρ (θ₀ + δ) - cgf id ρ θ₀)) ^ 2 ∂(ρ.expFamily id θ₀)
      = ∫ x, Real.exp (2 * δ * id x) *
          Real.exp (-2 * (cgf id ρ (θ₀ + δ) - cgf id ρ θ₀)) ∂(ρ.expFamily id θ₀) := by
        congr with x
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        simp only [id, Nat.cast_ofNat]
        ring
    _ = mgf id (ρ.expFamily id θ₀) (2 * δ) *
          Real.exp (-2 * (cgf id ρ (θ₀ + δ) - cgf id ρ θ₀)) := by
        rw [integral_mul_const, mgf]
    _ = _ := by
        rw [← hm, ← Real.exp_add]
        congr 1
        ring

end LogPartition

/-! ### Step 7 and the claims (ii), (iii) -/

section Conclusion

/-- **Step 7** of the proof of [INC-P001, Theorem `thm:lowEF`], the conclusion (i), from the gap
bounds `(eq:low-gap)` `s (1 - η) A ≤ R ≤ s (1 + η) A` (with `s = σ √T`, `R = R_T(π, ν^{T,h})` and
`A = E_0[L_h φ_h(N(T)/T)]`), the bound `|A - r| ≤ ε` on `𝓔_h` and `0 ≤ r ≤ 2H` for the risk
`r = r(Q̃, h)`: the two bounds of (i) in the form of the frozen statement, and the lower bound
divided by `s`, which gives (iii). -/
lemma transfer_bounds_of_gap {s R A η ε H : ℝ} {r : ℝ≥0∞} (hs : 0 < s) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 2) (hH : 0 ≤ H) (hlow : s * (1 - η) * A ≤ R) (hup : R ≤ s * (1 + η) * A)
    (hr : r ≤ ENNReal.ofReal (2 * H)) (hA : |A - r.toReal| ≤ ε) :
    ENNReal.ofReal (R / s) ≤ r + ENNReal.ofReal (2 * H * η + 3 / 2 * ε) ∧
    r ≤ ENNReal.ofReal (R / s) + ENNReal.ofReal (2 * H * η + 3 / 2 * ε) ∧
    ENNReal.ofReal (s * (1 - η)) * (r - ENNReal.ofReal ε) ≤ ENNReal.ofReal R ∧
    ENNReal.ofReal (1 - η) * (r - ENNReal.ofReal ε) ≤ ENNReal.ofReal (R / s) := by
  have hrtop : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr
  have hr2 : r.toReal ≤ 2 * H := by
    rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * H)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
  have hr0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have hε : 0 ≤ ε := (abs_nonneg _).trans hA
  rw [abs_le] at hA
  have hRup : R / s ≤ (1 + η) * A := by
    rw [div_le_iff₀ hs]; linarith
  have hRlow : (1 - η) * A ≤ R / s := by
    rw [le_div_iff₀ hs]; linarith
  have hX : 0 ≤ 2 * H * η + 3 / 2 * ε := by positivity
  have hrr : r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hrtop).symm
  have hsub : r - ENNReal.ofReal ε = ENNReal.ofReal (r.toReal - ε) := by
    rw [ENNReal.ofReal_sub _ hε, ← hrr]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrr, ← ENNReal.ofReal_add hr0 hX]
    refine ENNReal.ofReal_le_ofReal (hRup.trans ?_)
    nlinarith
  · rw [hrr]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    nlinarith
  · rw [hsub, ← ENNReal.ofReal_mul (by nlinarith)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hlow)
    have : 0 ≤ s * (1 - η) := by nlinarith
    nlinarith
  · rw [hsub, ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ hRlow)
    nlinarith

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]

/-- **The claims (ii) and (iii)** of [INC-P001, Theorem `thm:lowEF`] from the lower bound of (i):
if every learner has a limit policy `Q` whose risks satisfy
`s (1 - η)(r(Q, h) - ε) ≤ R_T(π, ν_h)` and `(1 - η)(r(Q, h) - ε) ≤ R_T(π, ν_h)/s` for `h ∈ S`,
then `s (1 - η)(V_K(S) - ε) ≤ R⋆(ν '' S)` and, for every probability `Π` on `S`,
`(1 - η)(B_K(Π) - ε) ≤ inf_π ∫ R_T(π, ν_h)/s Π(dh)`. The instances `ν_h`, `h ∈ S`, are bandit
instances (`IsMarkovKernel`). -/
lemma transfer_value_bounds (S : Set (α → ℝ))
    (ν : (α → ℝ) → Kernel α ℝ) (T : ℕ) (s η ε : ℝ)
    (hmk : ∀ h ∈ S, IsMarkovKernel (ν h))
    (hQ : ∀ alg : Learning.Algorithm Unit α ℝ, ∃ Q : Measure (StochasticBandits.LimitGame.Omega α),
      StochasticBandits.LimitGame.IsLimitPolicy α Q ∧ ∀ h ∈ S, ∀ _ : IsMarkovKernel (ν h),
        ENNReal.ofReal (s * (1 - η)) *
            (StochasticBandits.LimitGame.risk α Q h - ENNReal.ofReal ε) ≤
          ENNReal.ofReal (∫ ω, Bandits.regret (ν h) Learning.IT.action T ω
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν h)))) ∧
        ENNReal.ofReal (1 - η) * (StochasticBandits.LimitGame.risk α Q h - ENNReal.ofReal ε) ≤
          ENNReal.ofReal ((∫ ω, Bandits.regret (ν h) Learning.IT.action T ω
            ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν h)))) / s)) :
    ENNReal.ofReal (s * (1 - η)) *
        (StochasticBandits.LimitGame.valueOn α S - ENNReal.ofReal ε) ≤
      StochasticBandits.minimaxRegret (ν '' S) T ∧
    ∀ prior : Measure (α → ℝ), IsProbabilityMeasure prior → prior Sᶜ = 0 →
      ENNReal.ofReal (1 - η) *
          (StochasticBandits.LimitGame.bayesValue α prior - ENNReal.ofReal ε) ≤
        ⨅ alg : Learning.Algorithm Unit α ℝ, ∫⁻ h,
          ⨆ _ : IsMarkovKernel (ν h),
            ENNReal.ofReal ((∫ ω, Bandits.regret (ν h) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν h)))) / s) ∂prior := by
  refine ⟨le_iInf fun alg ↦ ?_, fun prior _ hprior ↦ le_iInf fun alg ↦ ?_⟩
  · obtain ⟨Q, hlim, hh⟩ := hQ alg
    calc ENNReal.ofReal (s * (1 - η)) *
          (StochasticBandits.LimitGame.valueOn α S - ENNReal.ofReal ε)
        ≤ ENNReal.ofReal (s * (1 - η)) *
            ((⨆ h ∈ S, StochasticBandits.LimitGame.risk α Q h) - ENNReal.ofReal ε) := by
          gcongr
          exact iInf₂_le Q hlim
      _ ≤ ENNReal.ofReal (s * (1 - η)) *
            ⨆ h ∈ S, (StochasticBandits.LimitGame.risk α Q h - ENNReal.ofReal ε) := by
          gcongr
          exact le_of_eq (by simp_rw [ENNReal.iSup_sub])
      _ ≤ _ := by
          simp_rw [ENNReal.mul_iSup]
          refine iSup₂_le fun h hS ↦ ?_
          exact le_iSup₂_of_le (ν h) (mem_image_of_mem ν hS)
            (le_iSup_of_le (hmk h hS) (hh h hS (hmk h hS)).1)
  · obtain ⟨Q, hlim, hh⟩ := hQ alg
    have hae : ∀ᵐ h ∂prior, h ∈ S := by
      rw [ae_iff]
      exact hprior
    calc ENNReal.ofReal (1 - η) *
          (StochasticBandits.LimitGame.bayesValue α prior - ENNReal.ofReal ε)
        ≤ ENNReal.ofReal (1 - η) *
            ((∫⁻ h, StochasticBandits.LimitGame.risk α Q h ∂prior) - ENNReal.ofReal ε) := by
          gcongr
          exact iInf₂_le Q hlim
      _ ≤ ENNReal.ofReal (1 - η) *
            ∫⁻ h, (StochasticBandits.LimitGame.risk α Q h - ENNReal.ofReal ε) ∂prior := by
          gcongr
          simpa using lintegral_sub_le (μ := prior) (fun _ ↦ ENNReal.ofReal ε)
            (fun h ↦ StochasticBandits.LimitGame.risk α Q h) measurable_const
      _ = ∫⁻ h, ENNReal.ofReal (1 - η) *
            (StochasticBandits.LimitGame.risk α Q h - ENNReal.ofReal ε) ∂prior :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ _ := by
          refine lintegral_mono_ae (hae.mono fun h hS ↦ ?_)
          exact le_iSup_of_le (hmk h hS) (hh h hS (hmk h hS)).2

end Conclusion

/-! ### The setting of the frozen statement, and its reduction to the coupling -/

section Reduction

/-- **The setting** of the proof of [INC-P001, Theorem `thm:lowEF`], under the hypotheses of the
frozen statement: `σ > 0` with `σ² = ψ''(θ₀)`; `0 ≤ C₃` bounds `|ψ'''|` on `J`; and for every
integer `T ≥ T₁`: `T > 0`, `0 ≤ η_T ≤ 1/2`, and for `h ∈ S` and every arm `k`, `|h_k| ≤ H`,
`|max_i h_i| ≤ H`, `|h_k/(σ √T)| ≤ β/2` and `|max_i h_i/(σ √T)| ≤ β/2` (so the parameters
`θ₀ + δ_k`, `θ₀ + 2δ_k` and `θ₀ + max_i δ_i` lie in `J`). -/
lemma transfer_expFamily_setting {α : Type*} [Fintype α] [Nonempty α]
    (ρ : Measure ℝ) (hρ : ∀ c : ℝ, ¬ ∀ᵐ x ∂ρ, x = c)
    (θ₀ : ℝ) (hθ₀ : θ₀ ∈ interior (integrableExpSet id ρ)) (σ : ℝ)
    (hσ : σ = Real.sqrt (iteratedDeriv 2 (cgf id ρ) θ₀)) (β : ℝ) (hβ : 0 < β)
    (hJ : Icc (θ₀ - β) (θ₀ + β) ⊆ interior (integrableExpSet id ρ))
    (C₃ : ℝ) (hC₃ : C₃ = sSup ((fun θ ↦ |iteratedDeriv 3 (cgf id ρ) θ|) ''
      Icc (θ₀ - β) (θ₀ + β)))
    (S : Set (α → ℝ)) (hS : IsCompact S)
    (H : ℝ) (hH : H = sSup ((fun h : α → ℝ ↦ ‖h‖) '' S)) (hH0 : 0 < H)
    (T₁ : ℝ) (hT₁ : T₁ = max ((2 * H / (σ * β)) ^ 2) ((2 * C₃ * H / σ ^ 3) ^ 2))
    (η : ℕ → ℝ) (hη : ∀ T : ℕ, η T = C₃ * H / (σ ^ 3 * Real.sqrt T)) :
    0 < σ ∧ σ ^ 2 = iteratedDeriv 2 (cgf id ρ) θ₀ ∧ 0 ≤ C₃ ∧
      (∀ θ ∈ Icc (θ₀ - β) (θ₀ + β), |iteratedDeriv 3 (cgf id ρ) θ| ≤ C₃) ∧
      ∀ T : ℕ, T₁ ≤ T → 0 < (T : ℝ) ∧ 0 ≤ η T ∧ η T ≤ 1 / 2 ∧ ∀ h ∈ S, ∀ k : α,
        |h k| ≤ H ∧ |⨆ i, h i| ≤ H ∧ |h k / (σ * Real.sqrt T)| ≤ β / 2 ∧
          |(⨆ i, h i) / (σ * Real.sqrt T)| ≤ β / 2 := by
  have hψ2 : 0 < iteratedDeriv 2 (cgf id ρ) θ₀ := iteratedDeriv_two_cgf_pos hρ hθ₀
  have hσ0 : 0 < σ := hσ ▸ Real.sqrt_pos.2 hψ2
  have hσ2 : σ ^ 2 = iteratedDeriv 2 (cgf id ρ) θ₀ := by rw [hσ, Real.sq_sqrt hψ2.le]
  have hC : ∀ θ ∈ Icc (θ₀ - β) (θ₀ + β), |iteratedDeriv 3 (cgf id ρ) θ| ≤ C₃ := fun θ hθ ↦
    hC₃ ▸ abs_iteratedDeriv_three_le_sSup (analyticOnNhd_cgf_Icc hJ) hθ
  have hC0 : 0 ≤ C₃ := (abs_nonneg _).trans (hC θ₀ ⟨by linarith, by linarith⟩)
  refine ⟨hσ0, hσ2, hC0, hC, fun T hT ↦ ?_⟩
  have hT1 : (2 * H / (σ * β)) ^ 2 ≤ T := (le_max_left _ _).trans (hT₁ ▸ hT)
  have hT2 : (2 * C₃ * H / σ ^ 3) ^ 2 ≤ T := (le_max_right _ _).trans (hT₁ ▸ hT)
  have hT0 : 0 < (T : ℝ) := lt_of_lt_of_le (by positivity) hT1
  have hHk : ∀ h ∈ S, ∀ k, |h k| ≤ H := fun h hh k ↦ hH ▸ abs_apply_le_sSup_norm hS hh k
  refine ⟨hT0, ?_, ?_, fun h hh k ↦ ⟨hHk h hh k, abs_iSup_le (hHk h hh), ?_, ?_⟩⟩
  · rw [hη]; positivity
  · rw [hη]; exact div_mul_sqrt_le_half hσ0 hT0 hT2
  · exact abs_div_mul_sqrt_le_half hσ0 hβ hH0 hT1 (hHk h hh k)
  · exact abs_div_mul_sqrt_le_half hσ0 hβ hH0 hT1 (abs_iSup_le (hHk h hh))

/-- The gaps of the instance `ν^{T,h} = (ν_{θ₀ + h_k/(σ √T)})_k` (Step 3 of the proof of
[INC-P001, Theorem `thm:lowEF`]): when every `θ₀ + h_k/(σ √T)` lies in `J ⊆ int Θ`, the gap of arm
`k` is `ψ'(θ₀ + max_i h_i/(σ √T)) - ψ'(θ₀ + h_k/(σ √T))` (the mean of `ν_θ` is `ψ'(θ)`, which is
nondecreasing, so the best arm is one with the largest `h_k`). -/
lemma gap_expFamily_eq {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {ρ : Measure ℝ} {θ₀ β s : ℝ} (hs : 0 < s)
    (hJ : Icc (θ₀ - β) (θ₀ + β) ⊆ interior (integrableExpSet id ρ)) {h : α → ℝ}
    (hwin : ∀ k, |h k / s| ≤ β / 2) (k : α) :
    Bandits.gap (Kernel.ofFunOfCountable fun k ↦ ρ.expFamily id (θ₀ + h k / s)) k =
      deriv (cgf id ρ) (θ₀ + (⨆ i, h i) / s) - deriv (cgf id ρ) (θ₀ + h k / s) := by
  have hmem : ∀ k, θ₀ + h k / s ∈ interior (integrableExpSet id ρ) := fun k ↦
    hJ (add_mem_Icc_of_abs_le_half (hwin k)).1
  have hmean : ∀ k, ∫ x, id x ∂(Kernel.ofFunOfCountable fun k ↦ ρ.expFamily id (θ₀ + h k / s)) k =
      deriv (cgf id ρ) (θ₀ + h k / s) := fun k ↦ Measure.integral_expFamily (hmem k)
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := h)
  have hsup : (⨆ i, deriv (cgf id ρ) (θ₀ + h i / s)) = deriv (cgf id ρ) (θ₀ + h i₀ / s) := by
    refine le_antisymm (ciSup_le fun i ↦ monotoneOn_deriv_cgf (hmem i) (hmem i₀) ?_)
      (le_ciSup (f := fun i ↦ deriv (cgf id ρ) (θ₀ + h i / s)) (Finite.bddAbove_range _) i₀)
    gcongr
    rw [hi₀]
    exact le_ciSup (Finite.bddAbove_range h) i
  simp only [Bandits.gap, hmean, hsup, hi₀]

/-- Sums of gaps within a relative error `η`: if `|Δ_k - c G_k| ≤ η c G_k` and `N_k ≥ 0`, then
`∑_k Δ_k N_k` is within `(1 ± η) c ∑_k G_k N_k` (Step 4 of the proof of [INC-P001, Theorem
`thm:lowEF`], from the regret formula `(eq:low-regret)` to the gap bounds `(eq:low-gap)`). -/
lemma sum_mul_bounds_of_abs_sub_le {ι : Type*} [Fintype ι] {Δ G N : ι → ℝ} {c η : ℝ}
    (hN : ∀ k, 0 ≤ N k) (hΔ : ∀ k, |Δ k - c * G k| ≤ η * (c * G k)) :
    (1 - η) * (c * ∑ k, G k * N k) ≤ ∑ k, Δ k * N k ∧
      ∑ k, Δ k * N k ≤ (1 + η) * (c * ∑ k, G k * N k) := by
  simp_rw [Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun k _ ↦ ?_ <;> have := abs_le.1 (hΔ k) <;>
    nlinarith [hN k]

/-- **Reduction of [INC-P001, Theorem `thm:lowEF`] to the coupling of Steps 1–3, 5 and 6.** The
frozen statement `Incognita.Statements.P001.transfer_expFamily` holds as soon as, for every
integer `T ≥ T₁` and every learner, there is a limit policy `Q̃` such that, for every `h ∈ S`,
there are reals `N_k ≥ 0` (the paper's `E_0[L_h N_k(T)]`) with the regret formula
`(eq:low-regret)` `R_T(π, ν^{T,h}) = ∑_k Δ_k N_k` (Step 3, `Δ_k` the gaps of `ν^{T,h}`), the bound
`|A - r(Q̃, h)| ≤ ε_T` for `A = ∑_k (max_i h_i - h_k) N_k / T` (the paper's
`E_0[L_h φ_h(N(T)/T)]`: the bound `|𝓔_h| ≤ ε_T` of Step 7), and `r(Q̃, h) ≤ 2H`. This proves the
first conjunct (the instances are defined: `transfer_expFamily_setting`), Step 4 (the gap bounds
`(eq:low-gap)`: `gap_expFamily_eq`, `abs_deriv_cgf_sub_le`, `sum_mul_bounds_of_abs_sub_le`),
the end of Step 7 (`transfer_bounds_of_gap`) and the claims (ii), (iii)
(`transfer_value_bounds`). -/
theorem transfer_expFamily_of_coupling
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (ρ : MeasureTheory.Measure ℝ)
    (hρ : ∀ c : ℝ, ¬ ∀ᵐ x ∂ρ, x = c)
    (θ₀ : ℝ) (hθ₀ : θ₀ ∈ interior (ProbabilityTheory.integrableExpSet id ρ))
    (σ : ℝ)
    (hσ : σ = Real.sqrt (iteratedDeriv 2 (ProbabilityTheory.cgf id ρ) θ₀))
    (β : ℝ) (hβ : 0 < β)
    (hJ : Set.Icc (θ₀ - β) (θ₀ + β) ⊆ interior (ProbabilityTheory.integrableExpSet id ρ))
    (C₃ : ℝ) (hC₃ : C₃ = sSup ((fun θ ↦ |iteratedDeriv 3 (ProbabilityTheory.cgf id ρ) θ|) ''
      Set.Icc (θ₀ - β) (θ₀ + β)))
    (S : Set (α → ℝ)) (hS : IsCompact S)
    (H : ℝ) (hH : H = sSup ((fun h : α → ℝ ↦ ‖h‖) '' S)) (hH0 : 0 < H)
    (T₁ : ℝ) (hT₁ : T₁ = max ((2 * H / (σ * β)) ^ 2) ((2 * C₃ * H / σ ^ 3) ^ 2))
    (η ε : ℕ → ℝ) (hη : ∀ T : ℕ, η T = C₃ * H / (σ ^ 3 * Real.sqrt T))
    (ν : ℕ → (α → ℝ) → ProbabilityTheory.Kernel α ℝ)
    (hν : ∀ (T : ℕ) (h : α → ℝ), ν T h = ProbabilityTheory.Kernel.ofFunOfCountable
      fun k ↦ ρ.expFamily id (θ₀ + h k / (σ * Real.sqrt T)))
    (hcoupling : ∀ T : ℕ, T₁ ≤ T → ∀ alg : Learning.Algorithm Unit α ℝ,
      ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
        ∀ h ∈ S, ∀ _ : ProbabilityTheory.IsMarkovKernel (ν T h), ∃ N : α → ℝ, (∀ k, 0 ≤ N k) ∧
          ∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h))) =
            ∑ k, Bandits.gap (ν T h) k * N k ∧
          |(∑ k, ((⨆ i, h i) - h k) * N k) / T -
              (Incognita.StochasticBandits.LimitGame.risk α Q h).toReal| ≤ ε T ∧
          Incognita.StochasticBandits.LimitGame.risk α Q h ≤ ENNReal.ofReal (2 * H)) :
    ∀ T : ℕ, T₁ ≤ T →
      (∀ h ∈ S, ∀ k : α,
        θ₀ + h k / (σ * Real.sqrt T) ∈ interior (ProbabilityTheory.integrableExpSet id ρ)) ∧
      (∀ alg : Learning.Algorithm Unit α ℝ,
        ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
          Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
          ∀ h ∈ S, ∀ _ : ProbabilityTheory.IsMarkovKernel (ν T h),
            ENNReal.ofReal ((∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
                (σ * Real.sqrt T)) ≤
              Incognita.StochasticBandits.LimitGame.risk α Q h +
                ENNReal.ofReal (2 * H * η T + 3 / 2 * ε T) ∧
            Incognita.StochasticBandits.LimitGame.risk α Q h ≤
              ENNReal.ofReal ((∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
                (σ * Real.sqrt T)) + ENNReal.ofReal (2 * H * η T + 3 / 2 * ε T) ∧
            ENNReal.ofReal (σ * Real.sqrt T * (1 - η T)) *
                (Incognita.StochasticBandits.LimitGame.risk α Q h - ENNReal.ofReal (ε T)) ≤
              ENNReal.ofReal (∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h))))) ∧
      ENNReal.ofReal (σ * Real.sqrt T * (1 - η T)) *
          (Incognita.StochasticBandits.LimitGame.valueOn α S - ENNReal.ofReal (ε T)) ≤
        Incognita.StochasticBandits.minimaxRegret (ν T '' S) T ∧
      ∀ prior : MeasureTheory.Measure (α → ℝ), MeasureTheory.IsProbabilityMeasure prior →
        prior Sᶜ = 0 →
        ENNReal.ofReal (1 - η T) *
            (Incognita.StochasticBandits.LimitGame.bayesValue α prior - ENNReal.ofReal (ε T)) ≤
          ⨅ alg : Learning.Algorithm Unit α ℝ, ∫⁻ h,
            ⨆ _ : ProbabilityTheory.IsMarkovKernel (ν T h),
              ENNReal.ofReal ((∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
                ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
                (σ * Real.sqrt T)) ∂prior := by
  obtain ⟨hσ0, hσ2, -, hC, hset⟩ := transfer_expFamily_setting ρ hρ θ₀ hθ₀ σ hσ β hβ hJ C₃ hC₃ S hS
    H hH hH0 T₁ hT₁ η hη
  intro T hT
  obtain ⟨hT0, hη0, hη1, hwin⟩ := hset T hT
  have hs : 0 < σ * Real.sqrt T := mul_pos hσ0 (Real.sqrt_pos.2 hT0)
  have hmem : ∀ h ∈ S, ∀ k : α, θ₀ + h k / (σ * Real.sqrt T) ∈
      interior (ProbabilityTheory.integrableExpSet id ρ) := fun h hh k ↦
    hJ (add_mem_Icc_of_abs_le_half (hwin h hh k).2.2.1).1
  have : NeZero ρ := ⟨fun h0 ↦ hρ 0 (by simp [h0])⟩
  have hmk : ∀ h ∈ S, ProbabilityTheory.IsMarkovKernel (ν T h) := fun h hh ↦ by
    rw [hν]
    exact ⟨fun k ↦ Measure.isProbabilityMeasure_expFamily (interior_subset (hmem h hh k))⟩
  have hbounds : ∀ alg : Learning.Algorithm Unit α ℝ,
      ∃ Q : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α Q ∧
        ∀ h ∈ S, ∀ _ : ProbabilityTheory.IsMarkovKernel (ν T h),
          ENNReal.ofReal ((∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
              (σ * Real.sqrt T)) ≤
            Incognita.StochasticBandits.LimitGame.risk α Q h +
              ENNReal.ofReal (2 * H * η T + 3 / 2 * ε T) ∧
          Incognita.StochasticBandits.LimitGame.risk α Q h ≤
            ENNReal.ofReal ((∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
              (σ * Real.sqrt T)) + ENNReal.ofReal (2 * H * η T + 3 / 2 * ε T) ∧
          ENNReal.ofReal (σ * Real.sqrt T * (1 - η T)) *
              (Incognita.StochasticBandits.LimitGame.risk α Q h - ENNReal.ofReal (ε T)) ≤
            ENNReal.ofReal (∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) ∧
          ENNReal.ofReal (1 - η T) *
              (Incognita.StochasticBandits.LimitGame.risk α Q h - ENNReal.ofReal (ε T)) ≤
            ENNReal.ofReal ((∫ ω, Bandits.regret (ν T h) Learning.IT.action T ω
              ∂(Learning.trajMeasure alg (Learning.Environment.bandit (ν T h)))) /
              (σ * Real.sqrt T)) := by
    intro alg
    obtain ⟨Q, hlim, hQ⟩ := hcoupling T hT alg
    refine ⟨Q, hlim, fun h hh hk ↦ ?_⟩
    obtain ⟨N, hN, hreg, hA, hr⟩ := hQ h hh hk
    have hgap : ∀ k, |Bandits.gap (ν T h) k - σ / Real.sqrt T * ((⨆ i, h i) - h k)| ≤
        η T * (σ / Real.sqrt T * ((⨆ i, h i) - h k)) := by
      intro k
      have hk := abs_deriv_cgf_sub_le hJ hC hσ0 hσ2 hβ hT0 (hwin h hh k).2.1 (hwin h hh k).1
        (hwin h hh k).2.2.2 (hwin h hh k).2.2.1
      rw [abs_of_nonneg (sub_iSup_nonneg h k)] at hk
      rw [hν, gap_expFamily_eq hs hJ (fun k ↦ (hwin h hh k).2.2.1) k, hη T,
        div_mul_eq_mul_div]
      exact hk
    obtain ⟨hl, hu⟩ := sum_mul_bounds_of_abs_sub_le hN hgap
    have hTA : σ / Real.sqrt T * ∑ k, ((⨆ i, h i) - h k) * N k =
        σ * Real.sqrt T * ((∑ k, ((⨆ i, h i) - h k) * N k) / T) := by
      have hsT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
      field_simp
      rw [hsT]
      ring
    rw [← hreg, hTA] at hl hu
    exact transfer_bounds_of_gap hs hη0 hη1 hH0.le (by linarith) (by linarith) hr hA
  have hv := transfer_value_bounds S (ν T) T (σ * Real.sqrt T) (η T) (ε T) hmk fun alg ↦ by
    obtain ⟨Q, hlim, hQ⟩ := hbounds alg
    exact ⟨Q, hlim, fun h hh hk ↦ ⟨(hQ h hh hk).2.2.1, (hQ h hh hk).2.2.2⟩⟩
  refine ⟨hmem, fun alg ↦ ?_, hv.1, hv.2⟩
  obtain ⟨Q, hlim, hQ⟩ := hbounds alg
  exact ⟨Q, hlim, fun h hh hk ↦ ⟨(hQ h hh hk).1, (hQ h hh hk).2.1, (hQ h hh hk).2.2.1⟩⟩

end Reduction

end Incognita.P001
