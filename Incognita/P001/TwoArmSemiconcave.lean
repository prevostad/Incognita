/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.TwoArmScheme
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # P001, `lem:K2-semi`: semiconcavity of the block-revealing recursion

The proof of the frozen statement `Incognita.Statements.P001.twoArm_semiconcave`.

Instead of the paper's route (each option is a smooth supersolution of `∂² - 4d²`, the minimum is
a supersolution in the sense of distributions, then Schwarz's theorem on the second symmetric
derivative), we prove by backward induction a pointwise comparison property, with `k = 2d`:
for `x₀ ≤ x ≤ x₁`,
`Ψ(x₀) sinh(k(x₁ - x)) + Ψ(x₁) sinh(k(x - x₀)) ≤ Ψ(x) sinh(k(x₁ - x₀))`,
that is, `Ψ` lies above the solution of `y'' = k² y` with its boundary values at `x₀, x₁`. The
property holds for `0`, is preserved by adding a multiple of `e^{±ku}` (for which it is an
equality, `exp_mul_sinh_add`), by Gaussian convolution (the coefficients depend only on the
differences, `harm_integral_gaussianReal`) and by the minimum (the coefficients are nonnegative,
`harm_min`). The three claims of the lemma follow from it by elementary bounds on `sinh` and
`cosh` (`cosh z ≤ e^{z²/2}`, the convexity of `sinh` on `[0, ∞)`); the bound on the second
difference quotient does not use the continuity of `Ψ`.

## Main statements

* `Incognita.P001.twoArm_semiconcave` [INC-P001, Lemma `lem:K2-semi`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology

open scoped NNReal

namespace Incognita.P001

open Incognita.StochasticBandits.TwoArm

/-! ### Elementary bounds on `sinh` and `cosh` -/

/-- `sinh (θ a) ≤ θ sinh a` for `θ ∈ [0, 1]` and `a ≥ 0` (convexity of `sinh` on `[0, ∞)`). -/
lemma sinh_mul_le {θ a : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (ha : 0 ≤ a) :
    sinh (θ * a) ≤ θ * sinh a := by
  have hconv : ConvexOn ℝ (Set.Ici 0) sinh := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) continuous_sinh.continuousOn
      differentiable_sinh.differentiableOn ?_
    rw [Real.deriv_sinh, interior_Ici]
    intro x hx y hy hxy
    exact cosh_le_cosh.mpr (by
      rw [abs_of_pos (Set.mem_Ioi.mp hx), abs_of_pos (Set.mem_Ioi.mp hy)]; exact hxy)
  have := hconv.2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr le_rfl) hθ0 (sub_nonneg.mpr hθ1)
    (by ring)
  simpa using this

/-- The harmonic interpolation is exact for `e^{ku}`. -/
lemma exp_mul_sinh_add (k x₀ x x₁ : ℝ) :
    exp (k * x₀) * sinh (k * (x₁ - x)) + exp (k * x₁) * sinh (k * (x - x₀)) =
      exp (k * x) * sinh (k * (x₁ - x₀)) := by
  simp only [sinh_eq, mul_sub, exp_sub, exp_neg]
  field_simp
  ring

/-- The harmonic interpolation is exact for `e^{-ku}`. -/
lemma exp_neg_mul_sinh_add (k x₀ x x₁ : ℝ) :
    exp (-k * x₀) * sinh (k * (x₁ - x)) + exp (-k * x₁) * sinh (k * (x - x₀)) =
      exp (-k * x) * sinh (k * (x₁ - x₀)) := by
  have := exp_mul_sinh_add k (-x₁) (-x) (-x₀)
  rw [show -x - -x₁ = x₁ - x by ring, show -x₀ - -x = x - x₀ by ring,
    show -x₀ - -x₁ = x₁ - x₀ by ring] at this
  rw [show -k * x₀ = k * -x₀ by ring, show -k * x₁ = k * -x₁ by ring,
    show -k * x = k * -x by ring]
  linarith

/-! ### The comparison property and its preservation -/

/-- The comparison property is preserved by the minimum. -/
lemma harm_min {k : ℝ} (hk : 0 ≤ k) {f g : ℝ → ℝ}
    (hf : ∀ x₀ x x₁, x₀ ≤ x → x ≤ x₁ →
      f x₀ * sinh (k * (x₁ - x)) + f x₁ * sinh (k * (x - x₀)) ≤ f x * sinh (k * (x₁ - x₀)))
    (hg : ∀ x₀ x x₁, x₀ ≤ x → x ≤ x₁ →
      g x₀ * sinh (k * (x₁ - x)) + g x₁ * sinh (k * (x - x₀)) ≤ g x * sinh (k * (x₁ - x₀)))
    (x₀ x x₁ : ℝ) (h₀ : x₀ ≤ x) (h₁ : x ≤ x₁) :
    min (f x₀) (g x₀) * sinh (k * (x₁ - x)) + min (f x₁) (g x₁) * sinh (k * (x - x₀)) ≤
      min (f x) (g x) * sinh (k * (x₁ - x₀)) := by
  have s₁ : 0 ≤ sinh (k * (x₁ - x)) := sinh_nonneg_iff.mpr (mul_nonneg hk (by linarith))
  have s₂ : 0 ≤ sinh (k * (x - x₀)) := sinh_nonneg_iff.mpr (mul_nonneg hk (by linarith))
  have s : 0 ≤ sinh (k * (x₁ - x₀)) := sinh_nonneg_iff.mpr (mul_nonneg hk (by linarith))
  rw [min_mul_of_nonneg _ _ s]
  refine le_min ?_ ?_
  · refine le_trans ?_ (hf x₀ x x₁ h₀ h₁)
    gcongr <;> exact min_le_left _ _
  · refine le_trans ?_ (hg x₀ x x₁ h₀ h₁)
    gcongr <;> exact min_le_right _ _

/-- A Gaussian expectation as an expectation against the centred Gaussian law. -/
lemma integral_gaussianReal_eq_add {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) (v : ℝ≥0) :
    ∫ y, f y ∂gaussianReal u v = ∫ y, f (y + u) ∂gaussianReal 0 v := by
  rw [← zero_add u, ← gaussianReal_map_add_const, integral_map (measurable_add_const _).aemeasurable
    hf.aestronglyMeasurable]
  simp

/-- The Gaussian convolution of a bounded continuous function is continuous. -/
lemma continuous_integral_gaussianReal {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (v : ℝ≥0) : Continuous fun u ↦ ∫ y, f y ∂gaussianReal u v := by
  simp_rw [integral_gaussianReal_eq_add hf]
  refine continuous_of_dominated (bound := fun _ ↦ C)
    (fun u ↦ (hf.comp (by fun_prop : Continuous fun y : ℝ ↦ y + u)).aestronglyMeasurable)
    (fun u ↦ ae_of_all _ fun y ↦ by simpa using hC (y + u)) (integrable_const C)
    (ae_of_all _ fun y ↦ hf.comp (by fun_prop : Continuous fun u : ℝ ↦ y + u))

/-- The comparison property is preserved by Gaussian convolution, for a bounded continuous
function. -/
lemma harm_integral_gaussianReal {k : ℝ} {f : ℝ → ℝ} (hfc : Continuous f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C)
    (hf : ∀ x₀ x x₁, x₀ ≤ x → x ≤ x₁ →
      f x₀ * sinh (k * (x₁ - x)) + f x₁ * sinh (k * (x - x₀)) ≤ f x * sinh (k * (x₁ - x₀)))
    (v : ℝ≥0) (x₀ x x₁ : ℝ) (h₀ : x₀ ≤ x) (h₁ : x ≤ x₁) :
    (∫ y, f y ∂gaussianReal x₀ v) * sinh (k * (x₁ - x)) +
        (∫ y, f y ∂gaussianReal x₁ v) * sinh (k * (x - x₀)) ≤
      (∫ y, f y ∂gaussianReal x v) * sinh (k * (x₁ - x₀)) := by
  have hint : ∀ c, Integrable (fun y ↦ f (y + c)) (gaussianReal 0 v) := fun c ↦
    Integrable.of_bound
      (hfc.comp (by fun_prop : Continuous fun y : ℝ ↦ y + c)).aestronglyMeasurable C
      (ae_of_all _ fun y ↦ by simpa using hC (y + c))
  simp_rw [integral_gaussianReal_eq_add hfc]
  rw [← integral_mul_const, ← integral_mul_const, ← integral_mul_const,
    ← integral_add ((hint x₀).mul_const _) ((hint x₁).mul_const _)]
  refine integral_mono (((hint x₀).mul_const _).add ((hint x₁).mul_const _))
    ((hint x).mul_const _) fun y ↦ ?_
  have := hf (y + x₀) (y + x) (y + x₁) (by linarith) (by linarith)
  simp only [show y + x₁ - (y + x) = x₁ - x by ring, show y + x - (y + x₀) = x - x₀ by ring,
    show y + x₁ - (y + x₀) = x₁ - x₀ by ring] at this
  exact this

/-! ### The recursion -/

/-- The recursion is bounded: `0 ≤ Ψ ≤ (r/n) d e^{-2d² I_{ab}}` with `r` diagonals left. -/
lemma abs_revealAux_le {d : ℝ} (hd : 0 ≤ d) {lam : ℝ} (hlam : 0 < lam) (n r a b : ℕ) (u : ℝ) :
    |revealAux d lam n r a b u| ≤ r / n * (d * exp (-2 * d ^ 2 * latticeClock lam n a b)) := by
  rw [abs_of_nonneg (revealAux_nonneg hd lam n r a b u)]
  have h := revealAux_le hd hlam n r a b u
  have hm := le_min h.1 h.2
  rw [← mul_min_of_nonneg _ _ (by positivity), min_costRate_eq hd] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr ?_) hd) (by positivity))
  nlinarith [abs_nonneg u]

lemma continuous_costRate1 (d I : ℝ) : Continuous fun u ↦ costRate1 d u I := by
  unfold costRate1; fun_prop

lemma continuous_costRate2 (d I : ℝ) : Continuous fun u ↦ costRate2 d u I := by
  unfold costRate2; fun_prop

/-- The recursion is continuous (first claim of `lem:K2-semi`). -/
lemma continuous_revealAux {d : ℝ} (hd : 0 ≤ d) {lam : ℝ} (hlam : 0 < lam) (n r a b : ℕ) :
    Continuous (revealAux d lam n r a b) := by
  induction r generalizing a b with
  | zero => exact continuous_const
  | succ r ih =>
    exact ((continuous_const.mul (continuous_costRate1 d _)).add
        (continuous_integral_gaussianReal (ih (a + 1) b)
          (abs_revealAux_le hd hlam n r (a + 1) b) _)).min
      ((continuous_const.mul (continuous_costRate2 d _)).add
        (continuous_integral_gaussianReal (ih a (b + 1))
          (abs_revealAux_le hd hlam n r a (b + 1)) _))

/-- The comparison property for `ε g_1 + E[Ψ'(· + sZ)]`, the first option of the recursion. -/
lemma harm_option1 {d : ℝ} {f : ℝ → ℝ} (hfc : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hf : ∀ x₀ x x₁, x₀ ≤ x → x ≤ x₁ → f x₀ * sinh (2 * d * (x₁ - x)) +
      f x₁ * sinh (2 * d * (x - x₀)) ≤ f x * sinh (2 * d * (x₁ - x₀)))
    (e I : ℝ) (v : ℝ≥0) (x₀ x x₁ : ℝ) (h₀ : x₀ ≤ x) (h₁ : x ≤ x₁) :
    (e * costRate1 d x₀ I + ∫ y, f y ∂gaussianReal x₀ v) * sinh (2 * d * (x₁ - x)) +
        (e * costRate1 d x₁ I + ∫ y, f y ∂gaussianReal x₁ v) * sinh (2 * d * (x - x₀)) ≤
      (e * costRate1 d x I + ∫ y, f y ∂gaussianReal x v) * sinh (2 * d * (x₁ - x₀)) := by
  have hi := harm_integral_gaussianReal hfc hC hf v x₀ x x₁ h₀ h₁
  have hr : ∀ u, costRate1 d u I = d * exp (-2 * d ^ 2 * I) * exp (-(2 * d) * u) := fun u ↦ by
    rw [costRate1, mul_assoc d (exp _) (exp _), ← exp_add]; ring_nf
  have hg := exp_neg_mul_sinh_add (2 * d) x₀ x x₁
  rw [hr, hr, hr]
  linear_combination (e * (d * exp (-2 * d ^ 2 * I))) * hg + hi

/-- The comparison property for `ε g_2 + E[Ψ'(· + sZ)]`, the second option of the recursion. -/
lemma harm_option2 {d : ℝ} {f : ℝ → ℝ} (hfc : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hf : ∀ x₀ x x₁, x₀ ≤ x → x ≤ x₁ → f x₀ * sinh (2 * d * (x₁ - x)) +
      f x₁ * sinh (2 * d * (x - x₀)) ≤ f x * sinh (2 * d * (x₁ - x₀)))
    (e I : ℝ) (v : ℝ≥0) (x₀ x x₁ : ℝ) (h₀ : x₀ ≤ x) (h₁ : x ≤ x₁) :
    (e * costRate2 d x₀ I + ∫ y, f y ∂gaussianReal x₀ v) * sinh (2 * d * (x₁ - x)) +
        (e * costRate2 d x₁ I + ∫ y, f y ∂gaussianReal x₁ v) * sinh (2 * d * (x - x₀)) ≤
      (e * costRate2 d x I + ∫ y, f y ∂gaussianReal x v) * sinh (2 * d * (x₁ - x₀)) := by
  have hi := harm_integral_gaussianReal hfc hC hf v x₀ x x₁ h₀ h₁
  have hr : ∀ u, costRate2 d u I = d * exp (-2 * d ^ 2 * I) * exp ((2 * d) * u) := fun u ↦ by
    rw [costRate2, mul_assoc d (exp _) (exp _), ← exp_add]; ring_nf
  have hg := exp_mul_sinh_add (2 * d) x₀ x x₁
  rw [hr, hr, hr]
  linear_combination (e * (d * exp (-2 * d ^ 2 * I))) * hg + hi

/-- The comparison property of the recursion, with `k = 2d`: for `x₀ ≤ x ≤ x₁`,
`Ψ(x₀) sinh(k(x₁ - x)) + Ψ(x₁) sinh(k(x - x₀)) ≤ Ψ(x) sinh(k(x₁ - x₀))`. -/
lemma revealAux_harm {d : ℝ} (hd : 0 ≤ d) {lam : ℝ} (hlam : 0 < lam) (n r a b : ℕ)
    (x₀ x x₁ : ℝ) (h₀ : x₀ ≤ x) (h₁ : x ≤ x₁) :
    revealAux d lam n r a b x₀ * sinh (2 * d * (x₁ - x)) +
        revealAux d lam n r a b x₁ * sinh (2 * d * (x - x₀)) ≤
      revealAux d lam n r a b x * sinh (2 * d * (x₁ - x₀)) := by
  induction r generalizing a b x₀ x x₁ with
  | zero => simp [revealAux]
  | succ r ih =>
    simp only [revealAux]
    exact harm_min (by positivity)
      (harm_option1 (continuous_revealAux hd hlam n r (a + 1) b)
        (abs_revealAux_le hd hlam n r (a + 1) b) (fun _ _ _ ↦ ih (a + 1) b _ _ _) _ _ _)
      (harm_option2 (continuous_revealAux hd hlam n r a (b + 1))
        (abs_revealAux_le hd hlam n r a (b + 1)) (fun _ _ _ ↦ ih a (b + 1) _ _ _) _ _ _)
      x₀ x x₁ h₀ h₁

/-! ### The three claims -/

/-- `e^w - 1 ≤ w e^w`. -/
lemma exp_sub_one_le_mul_exp (w : ℝ) : exp w - 1 ≤ w * exp w := by
  have h := add_one_le_exp (-w)
  have h2 : exp (-w) * exp w = 1 := by rw [← exp_add]; simp
  nlinarith [exp_pos w]

/-- The second difference of a function with the comparison property:
`Ψ(u + η) + Ψ(u - η) - 2Ψ(u) ≤ 4d²η² Ψ(u) e^{2d²η²}` when `Ψ(u) ≥ 0`. -/
lemma second_diff_le {d : ℝ} (hd : 0 < d) {f : ℝ → ℝ}
    (hf : ∀ x₀ x x₁, x₀ ≤ x → x ≤ x₁ → f x₀ * sinh (2 * d * (x₁ - x)) +
      f x₁ * sinh (2 * d * (x - x₀)) ≤ f x * sinh (2 * d * (x₁ - x₀)))
    (u : ℝ) (hu : 0 ≤ f u) {η : ℝ} (hη : η ≠ 0) :
    f (u + η) + f (u - η) - 2 * f u ≤ 4 * d ^ 2 * η ^ 2 * f u * exp (2 * d ^ 2 * η ^ 2) := by
  have hpos : 0 < sinh (2 * d * |η|) := sinh_pos_iff.mpr (by positivity)
  have key : f (u + η) + f (u - η) ≤ 2 * f u * cosh (2 * d * η) := by
    have h := hf (u - |η|) u (u + |η|) (by linarith [abs_nonneg η]) (by linarith [abs_nonneg η])
    rw [show u + |η| - u = |η| by ring, show u - (u - |η|) = |η| by ring,
      show u + |η| - (u - |η|) = 2 * |η| by ring,
      show 2 * d * (2 * |η|) = 2 * (2 * d * |η|) by ring,
      sinh_two_mul, ← cosh_abs (2 * d * η), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * d)]
      at *
    have h' : (f (u - |η|) + f (u + |η|)) * sinh (2 * d * |η|) ≤
        (2 * f u * cosh (2 * d * |η|)) * sinh (2 * d * |η|) := by linarith
    have h'' := le_of_mul_le_mul_right h' hpos
    rcases le_or_gt 0 η with h0 | h0
    · rw [abs_of_nonneg h0] at h'' ⊢; linarith
    · rw [abs_of_neg h0] at h'' ⊢
      rw [show u - -η = u + η by ring, show u + -η = u - η by ring] at h''; linarith
  have hc : cosh (2 * d * η) - 1 ≤ 2 * d ^ 2 * η ^ 2 * exp (2 * d ^ 2 * η ^ 2) := by
    have h1 := cosh_le_exp_half_sq (2 * d * η)
    have h2 := exp_sub_one_le_mul_exp (2 * d ^ 2 * η ^ 2)
    rw [show (2 * d * η) ^ 2 / 2 = 2 * d ^ 2 * η ^ 2 by ring] at h1
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hc hu]

/-- The chord bound of a nonnegative function with the comparison property on `[x₀, x₁]`, given
an upper bound `M` of `f(x₀)` and `f(x₁)`. -/
lemma chord_le {d : ℝ} (hd : 0 < d) {f : ℝ → ℝ}
    (hf : ∀ x₀ x x₁, x₀ ≤ x → x ≤ x₁ → f x₀ * sinh (2 * d * (x₁ - x)) +
      f x₁ * sinh (2 * d * (x - x₀)) ≤ f x * sinh (2 * d * (x₁ - x₀)))
    {x₀ x₁ x M : ℝ} (h01 : x₀ < x₁) (h₀ : x₀ ≤ x) (h₁ : x ≤ x₁) (hf0 : 0 ≤ f x₀)
    (hM₀ : f x₀ ≤ M) (hM₁ : f x₁ ≤ M) :
    f x₀ + (x - x₀) / (x₁ - x₀) * (f x₁ - f x₀) - d ^ 2 * (x₁ - x₀) ^ 2 / 2 * M ≤ f x := by
  set H := x₁ - x₀ with hH
  have hHp : 0 < H := sub_pos.mpr h01
  set t := (x - x₀) / H with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hHp.le
  have ht1 : t ≤ 1 := (div_le_one hHp).mpr (by linarith)
  set S := sinh (2 * d * H) with hS
  have hSp : 0 < S := sinh_pos_iff.mpr (by positivity)
  have hs₁ : sinh (2 * d * (x₁ - x)) ≤ (1 - t) * S := by
    have : 2 * d * (x₁ - x) = (1 - t) * (2 * d * H) := by
      rw [ht]; field_simp; ring
    rw [this]; exact sinh_mul_le (by linarith) (by linarith) (by positivity)
  have hs₂ : sinh (2 * d * (x - x₀)) ≤ t * S := by
    have : 2 * d * (x - x₀) = t * (2 * d * H) := by
      rw [ht]; field_simp
    rw [this]; exact sinh_mul_le ht0 ht1 (by positivity)
  have hsum : S * (1 - d ^ 2 * H ^ 2 / 2) ≤ sinh (2 * d * (x₁ - x)) + sinh (2 * d * (x - x₀)) := by
    have e₁ : 2 * d * (x₁ - x) = d * H + d * (x₁ + x₀ - 2 * x) := by rw [hH]; ring
    have e₂ : 2 * d * (x - x₀) = d * H - d * (x₁ + x₀ - 2 * x) := by rw [hH]; ring
    have eS : S = 2 * sinh (d * H) * cosh (d * H) := by
      rw [hS, show 2 * d * H = 2 * (d * H) by ring, sinh_two_mul]
    rw [e₁, e₂, sinh_add, sinh_sub, eS]
    have hsh : 0 ≤ sinh (d * H) := sinh_nonneg_iff.mpr (by positivity)
    have hch : 1 ≤ cosh (d * (x₁ + x₀ - 2 * x)) := one_le_cosh _
    have hc := cosh_le_exp_half_sq (d * H)
    have hcp : 0 < cosh (d * H) := cosh_pos _
    have he : exp ((d * H) ^ 2 / 2) * exp (-((d * H) ^ 2 / 2)) = 1 := by rw [← exp_add]; simp
    have h1 := add_one_le_exp (-((d * H) ^ 2 / 2))
    -- `cosh(dH) (1 - d²H²/2) ≤ cosh(dH) e^{-d²H²/2} ≤ 1`
    have hk : cosh (d * H) * (1 - d ^ 2 * H ^ 2 / 2) ≤ 1 := by
      have : cosh (d * H) * exp (-((d * H) ^ 2 / 2)) ≤ 1 := by
        calc cosh (d * H) * exp (-((d * H) ^ 2 / 2))
            ≤ exp ((d * H) ^ 2 / 2) * exp (-((d * H) ^ 2 / 2)) := by gcongr
          _ = 1 := he
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hk hsh, mul_le_mul_of_nonneg_left hch hsh]
  have hmain := hf x₀ x x₁ h₀ h₁
  have hM0 : 0 ≤ M := hf0.trans hM₀
  have a₁ : f x₀ * ((1 - t) * S - sinh (2 * d * (x₁ - x))) ≤
      M * ((1 - t) * S - sinh (2 * d * (x₁ - x))) :=
    mul_le_mul_of_nonneg_right hM₀ (by linarith)
  have a₂ : f x₁ * (t * S - sinh (2 * d * (x - x₀))) ≤ M * (t * S - sinh (2 * d * (x - x₀))) :=
    mul_le_mul_of_nonneg_right hM₁ (by linarith)
  have a₃ := mul_le_mul_of_nonneg_left hsum hM0
  have key : (f x₀ + t * (f x₁ - f x₀) - d ^ 2 * H ^ 2 / 2 * M) * S ≤ f x * S := by
    nlinarith
  exact le_of_mul_le_mul_right key hSp

/-- [INC-P001, Lemma `lem:K2-semi`] For every `(a, b)`, the recursion `Ψ_{ab}` is continuous, its
second difference quotients at `u` are eventually at most every `c > 4d² Ψ_{ab}(u)`, and on every
interval `[x₀, x₁]` it lies above its chord minus `(d²h²/2) sup_{[x₀, x₁]} Ψ_{ab}`. Proved from the
comparison property `revealAux_harm` (see the module docstring), not from the paper's Schwarz
argument. The hypotheses `n ≥ 2`, `a, b ≥ 1`, `a + b ≤ n + 1` are not used. -/
theorem twoArm_semiconcave
    (d lam : ℝ) (hd : 0 < d) (hlam : 0 < lam) (n : ℕ) (_hn : 2 ≤ n)
    (a b : ℕ) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_hab : a + b ≤ n + 1) :
    Continuous (Incognita.StochasticBandits.TwoArm.revealRec d lam n a b) ∧
    (∀ u c : ℝ, 4 * d ^ 2 * Incognita.StochasticBandits.TwoArm.revealRec d lam n a b u < c →
      ∀ᶠ η in 𝓝[≠] (0 : ℝ),
        (Incognita.StochasticBandits.TwoArm.revealRec d lam n a b (u + η) +
            Incognita.StochasticBandits.TwoArm.revealRec d lam n a b (u - η) -
            2 * Incognita.StochasticBandits.TwoArm.revealRec d lam n a b u) / η ^ 2 ≤ c) ∧
    ∀ x₀ x₁ : ℝ, x₀ < x₁ → ∀ x ∈ Set.Icc x₀ x₁,
      Incognita.StochasticBandits.TwoArm.revealRec d lam n a b x₀ +
          (x - x₀) / (x₁ - x₀) * (Incognita.StochasticBandits.TwoArm.revealRec d lam n a b x₁ -
            Incognita.StochasticBandits.TwoArm.revealRec d lam n a b x₀) -
          d ^ 2 * (x₁ - x₀) ^ 2 / 2 *
            sSup (Incognita.StochasticBandits.TwoArm.revealRec d lam n a b '' Set.Icc x₀ x₁) ≤
        Incognita.StochasticBandits.TwoArm.revealRec d lam n a b x := by
  have hharm := revealAux_harm hd.le hlam n (n + 1 - (a + b)) a b
  have hnn := revealAux_nonneg hd.le lam n (n + 1 - (a + b)) a b
  refine ⟨continuous_revealAux hd.le hlam n _ a b, fun u c hc ↦ ?_, fun x₀ x₁ h01 x hx ↦ ?_⟩
  · have hcont : ContinuousAt (fun η : ℝ ↦ 4 * d ^ 2 * revealRec d lam n a b u *
        exp (2 * d ^ 2 * η ^ 2)) 0 := by fun_prop
    have hev := hcont.eventually (gt_mem_nhds (a := c) (by simpa using hc))
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with η hη hη0
    have hη0' : η ≠ 0 := hη0
    have hη2 : 0 < η ^ 2 := by positivity
    rw [div_le_iff₀ hη2]
    have := second_diff_le hd hharm u (hnn u) hη0'
    simp only [revealRec] at hη ⊢
    nlinarith
  · have hbdd : BddAbove (revealRec d lam n a b '' Set.Icc x₀ x₁) :=
      ⟨_, Set.forall_mem_image.mpr fun y _ ↦
        (le_abs_self _).trans (abs_revealAux_le hd.le hlam n (n + 1 - (a + b)) a b y)⟩
    exact chord_le hd hharm h01 hx.1 hx.2 (hnn x₀)
      (le_csSup hbdd ⟨x₀, ⟨le_rfl, h01.le⟩, rfl⟩) (le_csSup hbdd ⟨x₁, ⟨h01.le, le_rfl⟩, rfl⟩)

end Incognita.P001
