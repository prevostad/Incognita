/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.RobbinsMixture

/-! # P009, `lem:mixture`: the Laplace bound on the log-uniform mixture

Step 2 of the proof of [INC-P009, Lemma `lem:mixture`(i)], with the mixing law on a Borel set of
[INC-P009, Lemma `lem:mixture-set`]: `deriv_eq_of_isMax_window` is the first-order condition at
the maximiser of the log-likelihood ratio `E(u) = n (-u x - ψ(ϑ - u) + ψ(ϑ))`, `laplace_dichotomy`
the case analysis on this maximiser, and `lintegral_mixture_le` the bound
`eq:mix-laplace` on the mixture. `mixture_constant_le` compares the constants.
-/

@[expose] public section

open MeasureTheory Real Set

open scoped ENNReal

namespace Incognita.P009

/-- If `e h ≤ c h²` for all small `h > 0`, then `e ≤ 0`. -/
private lemma nonpos_of_forall_mul_le_sq {e c h₀ : ℝ} (hh₀ : 0 < h₀)
    (h : ∀ t ∈ Ioc 0 h₀, e * t ≤ c * t ^ 2) : e ≤ 0 := by
  have hlim : Filter.Tendsto (fun t ↦ c * t) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim (Filter.eventually_of_mem (Ioc_mem_nhdsGT hh₀) fun t ht ↦ ?_)
  exact le_of_mul_le_mul_right (by linarith [h t ht, sq t]) ht.1

/-- **The first-order conditions at the maximiser** of `E(u) = n (-u x - ψ(ϑ - u) + ψ(ϑ))` over
`[0, ū]` (Steps 2 and 3a of the proof of [INC-P009, Lemma `lem:mixture`]): at a maximiser `v > 0`,
`x ≤ ψ'(ϑ - v)`, with equality when `v < ū`. -/
lemma deriv_eq_of_isMax_window {ψ : ℝ → ℝ} {ϑ ub vm vp n x v : ℝ}
    (hψ : AnalyticOnNhd ℝ ψ (Icc (ϑ - ub) ϑ))
    (hvmW : ∀ t ∈ Icc (ϑ - ub) ϑ, vm ≤ iteratedDeriv 2 ψ t)
    (hvpW : ∀ t ∈ Icc (ϑ - ub) ϑ, iteratedDeriv 2 ψ t ≤ vp) (hn : 0 < n) (hv : v ∈ Ioc 0 ub)
    (hmax : ∀ u ∈ Icc 0 ub, n * (-u * x - ψ (ϑ - u) + ψ ϑ) ≤ n * (-v * x - ψ (ϑ - v) + ψ ϑ)) :
    x ≤ deriv ψ (ϑ - v) ∧ (v < ub → deriv ψ (ϑ - v) = x) := by
  have hmem : ∀ u ∈ Icc 0 ub, ϑ - u ∈ Icc (ϑ - ub) ϑ := fun u hu ↦
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hfo : ∀ u ∈ Icc 0 ub, (deriv ψ (ϑ - v) - x) * (u - v) ≤ vp / 2 * (v - u) ^ 2 := by
    intro u hu
    have h1 := (sub_sub_deriv_mul_le hψ hvmW hvpW (hmem v ⟨hv.1.le, hv.2⟩) (hmem u hu)).2
    rw [show ϑ - u - (ϑ - v) = v - u by ring] at h1
    linarith [le_of_mul_le_mul_left (hmax u hu) hn]
  have h0 : x ≤ deriv ψ (ϑ - v) := by
    linarith [nonpos_of_forall_mul_le_sq (e := -(deriv ψ (ϑ - v) - x)) (c := vp / 2) hv.1
      fun t ht ↦ by linarith [hfo (v - t) ⟨by linarith [ht.2], by linarith [hv.2, ht.1]⟩]]
  refine ⟨h0, fun hvub ↦ le_antisymm ?_ h0⟩
  linarith [nonpos_of_forall_mul_le_sq (e := deriv ψ (ϑ - v) - x) (c := vp / 2) (sub_pos.2 hvub)
    fun t ht ↦ by linarith [hfo (v + t) ⟨by linarith [ht.1, hv.1], by linarith [ht.2]⟩]]

/-- **The two cases of the Laplace bound** (Step 2 of the proof of [INC-P009, Lemma
`lem:mixture`(i)]): with `E(u) = n (-u x - ψ(ϑ - u) + ψ(ϑ))` on `[0, ū]`, `ū = (1 + ε) u₁`, where
`v₋ ≤ ψ'' ≤ v₊`, and `G` the maximum of `E` there, positive: on `[0, u₁]`, either `E` is below a
parabola of curvature `n v₋` at a maximiser `û` with `G ≤ n v₊ û² / 2`, or `E ≤ G / (1 + κ_ε)`,
`κ_ε = ε² / (r (1 + 2ε))`, `r = v₊ / v₋`. -/
lemma laplace_dichotomy {ψ : ℝ → ℝ} {ϑ u₁ ε vm vp n x G : ℝ} (hu₁ : 0 < u₁)
    (hε : ε ∈ Ioc 0 1) (hψ : AnalyticOnNhd ℝ ψ (Icc (ϑ - (1 + ε) * u₁) ϑ)) (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Icc (ϑ - (1 + ε) * u₁) ϑ, vm ≤ iteratedDeriv 2 ψ t)
    (hvpW : ∀ t ∈ Icc (ϑ - (1 + ε) * u₁) ϑ, iteratedDeriv 2 ψ t ≤ vp) (hn : 0 < n)
    (hG : 0 < G) (hle : ∀ u ∈ Icc 0 ((1 + ε) * u₁), n * (-u * x - ψ (ϑ - u) + ψ ϑ) ≤ G)
    (hatt : ∃ u ∈ Icc 0 ((1 + ε) * u₁), n * (-u * x - ψ (ϑ - u) + ψ ϑ) = G) :
    (∃ v, 0 < v ∧ G ≤ n * vp * v ^ 2 / 2 ∧ ∀ u ∈ Icc 0 u₁,
      n * (-u * x - ψ (ϑ - u) + ψ ϑ) ≤ G - n * vm * (u - v) ^ 2 / 2) ∨
    ∀ u ∈ Icc 0 u₁, n * (-u * x - ψ (ϑ - u) + ψ ϑ) ≤
      G / (1 + ε ^ 2 / (vp / vm * (1 + 2 * ε))) := by
  obtain ⟨hε0, hε1⟩ := hε
  set ub := (1 + ε) * u₁ with hub
  have hub0 : 0 < ub := by positivity
  obtain ⟨v, hv, hvG⟩ := hatt
  have hmem : ∀ u ∈ Icc 0 ub, ϑ - u ∈ Icc (ϑ - ub) ϑ := fun u hu ↦
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hvmp : vm ≤ vp := (hvmW _ (hmem v hv)).trans (hvpW _ (hmem v hv))
  have hvp : 0 < vp := hvm.trans_le hvmp
  -- Taylor's formula at `ϑ - a`
  have hT : ∀ a ∈ Icc 0 ub, ∀ u ∈ Icc 0 ub,
      vm * (a - u) ^ 2 / 2 ≤ ψ (ϑ - u) - ψ (ϑ - a) - deriv ψ (ϑ - a) * (a - u) ∧
      ψ (ϑ - u) - ψ (ϑ - a) - deriv ψ (ϑ - a) * (a - u) ≤ vp * (a - u) ^ 2 / 2 := by
    intro a ha u hu
    have h := sub_sub_deriv_mul_le hψ hvmW hvpW (hmem a ha) (hmem u hu)
    rwa [show ϑ - u - (ϑ - a) = a - u by ring] at h
  set e := deriv ψ (ϑ - v) - x with he
  have hv0 : 0 < v := hv.1.lt_of_ne' fun h ↦ by
    rw [h] at hvG; simp at hvG; linarith
  obtain ⟨hx, hxeq⟩ := deriv_eq_of_isMax_window hψ hvmW hvpW hn ⟨hv0, hv.2⟩ fun u hu ↦
    (hle u hu).trans_eq hvG.symm
  have he0 : 0 ≤ e := sub_nonneg.2 hx
  rcases hv.2.eq_or_lt with hvub | hvub
  · -- the maximiser is `ū`
    right
    intro u hu
    set κ := ε ^ 2 / (vp / vm * (1 + 2 * ε)) with hκ
    have hκ0 : 0 < κ := by positivity
    have hκvp : κ * vp * (1 + 2 * ε) = ε ^ 2 * vm := by rw [hκ]; field_simp
    have hκε : κ ≤ ε := by
      rw [hκ, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right ((one_le_div hvm).2 hvmp) (by positivity : 0 ≤ ε ^ 2)]
    set d := ub - u with hd
    have hdu : ε * u ≤ d := by rw [hd, hub]; nlinarith [hu.2]
    have hd0 : 0 < d := by rw [hd, hub]; nlinarith [hu.2]
    have huI : u ∈ Icc 0 ub := ⟨hu.1, by linarith⟩
    have h1 := hT v hv u huI
    have h2 := (hT u huI v hv).2
    have h3 := (hT u huI 0 ⟨le_rfl, hub0.le⟩).2
    have hvu : v - u = d := by rw [hvub]
    rw [hvu] at h1
    rw [← neg_sub v u, hvu, neg_sq] at h2
    rw [sub_zero, sub_zero] at h3
    -- `ψ'(ϑ - u) ≤ ψ'(ϑ - ū) + v₊ (ū - u)`
    have hder : deriv ψ (ϑ - u) - x ≤ e + vp * d :=
      le_of_mul_le_mul_right (by simp only [he]; nlinarith [h1.2]) hd0
    -- the upper bound on `E(u)` and the lower bound on `G - E(u)`
    have hup : -u * x - ψ (ϑ - u) + ψ ϑ ≤ e * u + vp * (u * d + u ^ 2 / 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hder hu.1]
    have hlow : e * d + vm * d ^ 2 / 2 ≤
        (-v * x - ψ (ϑ - v) + ψ ϑ) - (-u * x - ψ (ϑ - u) + ψ ϑ) := by
      have hvx : v * x = u * x + d * x := by rw [← hvu]; ring
      simp only [he]
      linarith [h1.1]
    have hA : κ * (e * u) ≤ e * d := by
      have : κ * u ≤ d := (mul_le_mul_of_nonneg_right hκε hu.1).trans hdu
      nlinarith
    have hB : κ * vp * (u * d + u ^ 2 / 2) ≤ vm * d ^ 2 / 2 := by
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 1 + 2 * ε)
      have hq : ε ^ 2 * (2 * u * d + u ^ 2) ≤ d ^ 2 * (1 + 2 * ε) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hdu) (by positivity : 0 ≤ d + 2 * ε * d),
          mul_nonneg (sub_nonneg.2 hdu) (mul_nonneg hε0.le hu.1)]
      linear_combination (u * d + u ^ 2 / 2) * hκvp + vm / 2 * hq
    rw [le_div_iff₀ (by positivity), ← hvG]
    have h4 := mul_le_mul_of_nonneg_left hup hκ0.le
    have h5 : (-u * x - ψ (ϑ - u) + ψ ϑ) * (1 + κ) ≤ -v * x - ψ (ϑ - v) + ψ ϑ := by linarith
    linarith [mul_le_mul_of_nonneg_left h5 hn.le]
  · -- an interior maximiser
    left
    have he2 : deriv ψ (ϑ - v) = x := hxeq hvub
    refine ⟨v, hv0, ?_, fun u hu ↦ ?_⟩
    · have h := (hT v hv 0 ⟨le_rfl, hub0.le⟩).2
      rw [sub_zero, sub_zero, he2] at h
      linarith [mul_le_mul_of_nonneg_left h hn.le]
    · have h := (hT v hv u ⟨hu.1, hu.2.trans (by rw [hub]; nlinarith)⟩).1
      rw [he2] at h
      linarith [mul_le_mul_of_nonneg_left h hn.le]

/-- **The Laplace bound on the mixture** (`eq:mix-laplace` in the proof of [INC-P009, Lemma
`lem:mixture`(i)], with the mixing law `1_S du / (u Λ)` of [INC-P009, Lemma `lem:mixture-set`]):
if `E` satisfies one of the two cases of `laplace_dichotomy`, `S ⊆ [u₀, u₁]`, `G ≥ L / 2` and
`Λ √L ≤ e^{q L / 2}`, then `∫_S e^{E(u)} du / (u Λ) ≤ 2.4 √(2 π r) / (Λ √L) e^G`. Both terms of the
bound are evaluated at `G = L / 2`, so that the paper's condition `L ≥ 1 / q` is not used. -/
lemma lintegral_mixture_le {E : ℝ → ℝ} (hE : Measurable E) {S : Set ℝ} (hSm : MeasurableSet S)
    {u₀ u₁ Λ vm vp n q κ G L : ℝ} (hu₀ : 0 < u₀) (hS : S ⊆ Icc u₀ u₁) (hΛ : Λ = ∫ u in S, u⁻¹)
    (hΛ0 : 0 < Λ) (hvm : 0 < vm) (hvmp : vm ≤ vp) (hn : 0 < n) (hL : 0 < L) (hGL : L / 2 ≤ G)
    (hκ : 0 < κ) (hq0 : 0 ≤ q) (hq : q ≤ 1 / (4 * (vp / vm))) (hqκ : q ≤ κ / (1 + κ))
    (hΛL : Λ * √L ≤ exp (q * L / 2)) (hdich : (∃ v, 0 < v ∧ G ≤ n * vp * v ^ 2 / 2 ∧
      ∀ u ∈ Icc 0 u₁, E u ≤ G - n * vm * (u - v) ^ 2 / 2) ∨ ∀ u ∈ Icc 0 u₁, E u ≤ G / (1 + κ)) :
    ∫⁻ u, ENNReal.ofReal (exp (E u))
        ∂(volume.restrict S).withDensity (fun u ↦ ENNReal.ofReal (u⁻¹ / Λ)) ≤
      ENNReal.ofReal (2.4 * √(2 * π * (vp / vm)) / (Λ * √L) * exp G) := by
  have hvp : 0 < vp := hvm.trans_le hvmp
  have hG : 0 < G := by linarith
  set r := vp / vm with hr
  have hr1 : 1 ≤ r := (one_le_div hvm).2 hvmp
  set b := n * vm / 2 with hb
  have hb0 : 0 < b := by positivity
  have hu : ∀ u ∈ S, 0 < u := fun u hu ↦ hu₀.trans_le (hS hu).1
  have hS0 : ∀ u ∈ S, u ∈ Icc 0 u₁ := fun u huS ↦ ⟨(hu u huS).le, (hS huS).2⟩
  -- the pointwise bound: a Gaussian density plus the crude term
  obtain ⟨A, v, hA0, hA, hpt⟩ : ∃ A v : ℝ, 0 ≤ A ∧
      A * √(π / b) ≤ 2 * √(2 * π * r) / (Λ * √L) * exp G ∧
      ∀ u ∈ S, exp (E u) * (u⁻¹ / Λ) ≤
        A * exp (-b * (u - v) ^ 2) + exp ((1 - q) * G) * (u⁻¹ / Λ) := by
    rcases hdich with ⟨v, hv, hGv, hEv⟩ | hE'
    · refine ⟨2 / (v * Λ) * exp G, v, by positivity, ?_, fun u huS ↦ ?_⟩
      · have h1 : √(π / b) * √L ≤ v * √(2 * π * r) := by
          rw [← sqrt_mul (by positivity)]
          refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
          rw [mul_pow, sq_sqrt (by positivity), hb, hr, div_mul_eq_mul_div,
            div_le_iff₀ (by positivity)]
          calc π * L ≤ π * (n * vp * v ^ 2) := by gcongr; linarith
            _ = _ := by field_simp
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * exp G * Λ)]
      · have hu0 := hu u huS
        rcases le_or_gt (v / 2) u with huv | huv
        · have h1 : u⁻¹ ≤ 2 / v := by
            rw [inv_eq_one_div, div_le_div_iff₀ hu0 hv]; linarith
          have h2 : exp (E u) ≤ exp G * exp (-b * (u - v) ^ 2) := by
            rw [← exp_add]
            exact exp_le_exp.2 ((hEv u (hS0 u huS)).trans_eq (by rw [hb]; ring))
          calc _ ≤ exp G * exp (-b * (u - v) ^ 2) * (2 / v / Λ) := by gcongr
            _ = 2 / (v * Λ) * exp G * exp (-b * (u - v) ^ 2) := by field_simp
            _ ≤ _ := le_add_of_nonneg_right (by positivity)
        · have h1 : E u ≤ (1 - q) * G := by
            have h3 : q * G ≤ n * vm * (u - v) ^ 2 / 2 :=
              calc q * G ≤ 1 / (4 * r) * (n * vp * v ^ 2 / 2) := by gcongr
                _ = n * vm * (v / 2) ^ 2 / 2 := by rw [hr]; field_simp; ring
                _ ≤ _ := by gcongr ?_ / 2; gcongr n * vm * ?_; nlinarith
            linarith [hEv u (hS0 u huS)]
          exact le_add_of_nonneg_of_le (by positivity) (by gcongr)
    · refine ⟨0, 0, le_rfl, by rw [zero_mul]; positivity, fun u huS ↦ ?_⟩
      have hu0 := hu u huS
      rw [zero_mul, zero_add]
      gcongr
      refine (hE' u (hS0 u huS)).trans ?_
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hG.le (sub_nonneg.2 ((le_div_iff₀ (by positivity)).1 hqκ))]
  -- the two integrals
  have hgauss : ∫⁻ u : ℝ, ENNReal.ofReal (A * exp (-b * (u - v) ^ 2)) =
      ENNReal.ofReal (A * √(π / b)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (((integrable_exp_neg_mul_sq hb0).comp_sub_right v).const_mul A)
      (ae_of_all _ fun u ↦ by positivity), integral_const_mul,
      integral_sub_right_eq_self (fun u ↦ exp (-b * u ^ 2)) v, integral_gaussian]
  have hmass : ∫⁻ u in S, ENNReal.ofReal (exp ((1 - q) * G) * (u⁻¹ / Λ)) =
      ENNReal.ofReal (exp ((1 - q) * G)) := by
    have hint : Integrable (fun u : ℝ ↦ u⁻¹) (volume.restrict S) :=
      .of_integral_ne_zero (hΛ ▸ hΛ0.ne')
    rw [← ofReal_integral_eq_lintegral_ofReal ((hint.div_const Λ).const_mul _)
      ((ae_restrict_iff' hSm).2 (ae_of_all _ fun u huS ↦ by
        have := hu u huS; simp only [Pi.zero_apply]; positivity)),
      integral_const_mul, integral_div, ← hΛ, div_self hΛ0.ne', mul_one]
  -- the crude term
  have hcrude : exp ((1 - q) * G) ≤ 0.4 * √(2 * π * r) / (Λ * √L) * exp G := by
    have h2 : (2.5 : ℝ) ≤ √(2 * π * r) := le_sqrt_of_sq_le (by nlinarith [pi_gt_d2])
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc exp ((1 - q) * G) * (Λ * √L) ≤ exp ((1 - q) * G) * exp (q * L / 2) := by gcongr
      _ = exp (G - q * (G - L / 2)) := by rw [← exp_add]; ring_nf
      _ ≤ exp G := exp_le_exp.2 (sub_le_self _ (mul_nonneg hq0 (by linarith)))
      _ ≤ _ := le_mul_of_one_le_left (exp_pos G).le (by linarith)
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  calc _ ≤ ∫⁻ u in S, (ENNReal.ofReal (A * exp (-b * (u - v) ^ 2)) +
        ENNReal.ofReal (exp ((1 - q) * G) * (u⁻¹ / Λ))) := by
        refine setLIntegral_mono' hSm fun u huS ↦ ?_
        have hu0 := hu u huS
        rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), mul_comm]
        exact ENNReal.ofReal_le_ofReal (hpt u huS)
    _ ≤ ENNReal.ofReal (A * √(π / b)) + ENNReal.ofReal (exp ((1 - q) * G)) := by
        rw [lintegral_add_left (by fun_prop), hmass, ← hgauss]
        gcongr
        exact Measure.restrict_le_self
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((add_le_add hA hcrude).trans_eq ?_)
        ring

/-- **The numerical comparisons** (Step 6 of the proof of [INC-P009, Lemma `lem:mixture`(i)]): with
`ϖ = e^{2 k}` and `c_E(r) = κ₀ e^{-5r} / √r`, `p_L = c_E(r) / ϖ Λ √L e^{-L}` is at most
`e^{-L / 2 - 2 √(r L) - 2 r} / (2 L)`, the crude bound of Step 5, and at most
`e^{-2 r} Λ √L / (2.4 √(2 π r)) · b e^{-K / b}`, `b = 1 - 1 / L`, `K = L + k + 2 r + 1`. -/
lemma mixture_constant_le {r L Λ k p : ℝ} (hr : 1 ≤ r) (hL : 4 ≤ L) (hΛ : 0 ≤ Λ) (hk : 0 ≤ k)
    (hΛL : Λ * √L ≤ exp (L / 8)) (hp : p = 3 * exp (-3.5) / (4 * 2.4 * √(2 * π)) *
      exp (-(5 * r)) / √r / exp (2 * k) * Λ * √L * exp (-L)) :
    p ≤ exp (-(L / 2 + 2 * √(r * L) + 2 * r)) * (1 / (2 * L)) ∧
      p ≤ exp (-(2 * r)) / (2.4 * √(2 * π * r)) * (Λ * √L) *
        ((1 - 1 / L) * exp (-((L + k + 2 * r + 1) / (1 - 1 / L)))) := by
  subst hp
  have hL0 : 0 < L := by linarith
  constructor
  · set κ := 3 * exp (-3.5) / (4 * 2.4 * √(2 * π)) with hκ
    have hκ0 : 0 < κ := by positivity
    have hκ1 : κ ≤ 1 / 48 := by
      have h1 : (2 : ℝ) ≤ √(2 * π) := le_sqrt_of_sq_le (by nlinarith [pi_gt_d2])
      have h2 : (7.5 : ℝ) ≤ exp 3.5 := by
        linarith [quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3.5 by norm_num)]
      rw [hκ, exp_neg, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hsr : 1 ≤ √r := one_le_sqrt.2 hr
    -- `2 √(r L) ≤ 3 r + L / 3`
    have hamgm : 2 * √(r * L) ≤ 3 * r + L / 3 := by
      linarith [sqrt_le_iff.2 (⟨by positivity, by nlinarith [sq_nonneg (3 * r - L / 3)]⟩ :
        0 ≤ (3 * r + L / 3) / 2 ∧ r * L ≤ ((3 * r + L / 3) / 2) ^ 2)]
    have hLe : L ≤ 24 * exp (L / 24) := by linarith [add_one_le_exp (L / 24)]
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    calc κ * exp (-(5 * r)) / √r / exp (2 * k) * Λ * √L * exp (-L) * (2 * L)
        = κ * exp (-(5 * r)) / √r / exp (2 * k) * (Λ * √L) * exp (-L) * (2 * L) := by ring
      _ ≤ 1 / 48 * exp (-(5 * r)) / 1 / 1 * exp (L / 8) * exp (-L) * (2 * (24 * exp (L / 24))) := by
          gcongr
          exact one_le_exp (by positivity)
      _ = exp (-(5 * r) + L / 8 + -L + L / 24) := by
          simp only [exp_add]; ring
      _ ≤ exp (-(L / 2 + 2 * √(r * L) + 2 * r)) := exp_le_exp.2 (by linarith)
  · have hb : 3 / 4 ≤ 1 - 1 / L := by
      have : 1 / L ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hL
      linarith
    -- `K / b ≤ L + 2 k + 3 r + 3.5`
    have hKb : (L + k + 2 * r + 1) / (1 - 1 / L) ≤ L + 2 * k + 3 * r + 3.5 := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (L + 2 * k + 3 * r + 3.5) * (1 - 1 / L) =
          L - 1 + (2 * k + 3 * r + 3.5) * (1 - 1 / L) := by field_simp; ring
      rw [h1]
      nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * k + 3 * r + 3.5)]
    have h2 : 3 / 4 * exp (-(L + 2 * k + 3 * r + 3.5)) ≤
        (1 - 1 / L) * exp (-((L + k + 2 * r + 1) / (1 - 1 / L))) := by gcongr
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hs : √(2 * π * r) = √(2 * π) * √r := sqrt_mul (by positivity) _
    have he : exp (-(2 * r)) * exp (-(L + 2 * k + 3 * r + 3.5)) =
        exp (-3.5) * exp (-(5 * r)) * exp (-L) / exp (2 * k) := by
      rw [← exp_add, ← exp_add, ← exp_add, ← exp_sub]; congr 1; ring
    rw [hs]
    calc _ = 3 / 4 * (exp (-3.5) * exp (-(5 * r)) * exp (-L) / exp (2 * k)) * (Λ * √L) /
          (2.4 * (√(2 * π) * √r)) := by field_simp
      _ = _ := by rw [← he]; ring

end Incognita.P009
