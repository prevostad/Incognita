/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P017.MergeArms
public import Mathlib.Data.ZMod.Basic

/-! # An optimal spider uses only the most informative arms

[INC-P017, Lemma `lem:optspider`] (`optspider`). The paper tests an optimal spider against the
policy that pulls one arm for a short time, follows it while it leads and restarts. Here the
competitors are the policies that follow a weighted leader, for all the weights
(`Incognita.P017.MergeArms`), and the test is the first-order condition at the weights of the
spider. It needs no restart at a random time, and it gives the inequality `(eq:test)` of the paper
for the sign of `θ w_l`, and for both signs when `w_l = 0` (`weight_test`): this is all that Step 3
(no negative weight) and Step 4 use, and they are those of the paper.

* `slope_le_of_nonneg`: the bound of `slope_le_of_forall_localPayoff_le` for real weights;
* `ne_single_of_forall_localPayoff_le`: Step 1, `w` is not one of the `e_j`;
* `weight_test`: Step 2, the part of `(eq:test)` that is used;
* `nonneg_of_weight_test`: Steps 3 and 4, on the weights.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal NNReal unitInterval InnerProductSpace

namespace Incognita.P017

open Incognita.StochasticBandits.LimitGame

section Weights

variable {α : Type*} [Fintype α] [DecidableEq α] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {v : α → E} {w : α → ℝ}

/-- **The weighted leaders are competitors**, for real weights `x_a ≥ 0` and signs `ε_a = ±1`: if no
limit policy has a payoff larger than `Υ ∫_0^1 √(2 s / π) ds`, then
`(∑_a x_a) ∑_a ε_a x_a |v_a|² - ⟨∑_a ε_a x_a v_a, ∑_a x_a v_a⟩ ≤ (∑_a x_a)² Υ`. -/
lemma slope_le_of_nonneg [Nontrivial α] {Υ : ℝ} (hmax : ∀ R' : Measure (Omega α),
      IsLimitPolicy α R' → localPayoff v 1 R' ≤ Υ * ∫ s in (0 : ℝ)..1, √(2 * s / Real.pi))
    {ε : α → ℝ} (hε : ∀ a, ε a ^ 2 = 1) {x : α → ℝ} (hx : ∀ a, 0 ≤ x a) :
    (∑ a, x a) * ∑ a, ε a * x a * ‖v a‖ ^ 2 - ⟪∑ a, (ε a * x a) • v a, ∑ a, x a • v a⟫_ℝ ≤
      (∑ a, x a) ^ 2 * Υ := by
  let H : (α → ℝ) → ℝ := fun y ↦ (∑ a, y a) * ∑ a, ε a * y a * ‖v a‖ ^ 2 -
    ⟪∑ a, (ε a * y a) • v a, ∑ a, y a • v a⟫_ℝ - (∑ a, y a) ^ 2 * Υ
  have hHc : Continuous H := by simp only [H]; fun_prop
  have hHs : ∀ (c : ℝ) y, H (fun a ↦ c * y a) = c ^ 2 * H y := fun c y ↦ by
    have h1 : ∑ a, (ε a * (c * y a)) • v a = c • ∑ a, (ε a * y a) • v a := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_smul]; congr 1; ring
    have h2 : ∑ a, ε a * (c * y a) * ‖v a‖ ^ 2 = c * ∑ a, ε a * y a * ‖v a‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    simp only [H]
    rw [h1, h2]
    simp only [← Finset.mul_sum, mul_smul, ← Finset.smul_sum, real_inner_smul_left,
      real_inner_smul_right]
    ring
  -- positive integer weights: `n_a` copies of the arm `a`, indexed by `ZMod (∑_a n_a)`
  have hint : ∀ n : α → ℕ, (∀ a, 0 < n a) → H (fun a ↦ (n a : ℝ)) ≤ 0 := fun n hn ↦ by
    have hcard : 1 < ∑ a, n a := by
      refine (Fintype.one_lt_card (α := α)).trans_le ?_
      rw [← Finset.card_univ, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun a _ ↦ hn a
    have : Fact (1 < ∑ a, n a) := ⟨hcard⟩
    have : NeZero (∑ a, n a) := ⟨by omega⟩
    let e : ZMod (∑ a, n a) ≃ Σ a, Fin (n a) := Fintype.equivOfCardEq (by simp [ZMod.card])
    have h := slope_le_of_forall_localPayoff_le hmax (fun i ↦ (e i).1) hε
    have hR : ∀ g : α → ℝ, ∑ i, g (e i).1 = ∑ a, n a * g a := fun g ↦ by
      rw [Equiv.sum_comp e fun p ↦ g p.1, Fintype.sum_sigma]
      simp
    have hE : ∀ g : α → E, ∑ i, g (e i).1 = ∑ a, (n a : ℝ) • g a := fun g ↦ by
      rw [Equiv.sum_comp e fun p ↦ g p.1, Fintype.sum_sigma]
      simp [Nat.cast_smul_eq_nsmul]
    rw [hR fun a ↦ ε a * ‖v a‖ ^ 2, hE fun a ↦ ε a • v a, hE v, ZMod.card] at h
    simp only [H, sub_nonpos]
    push_cast at h
    simp only [smul_smul, ← mul_assoc] at h
    simpa only [mul_comm (ε _)] using h
  have hlim : Tendsto (fun k : ℕ ↦ fun a ↦ (k : ℝ)⁻¹ * ((⌊x a * k⌋₊ + 1 : ℕ) : ℝ)) atTop (𝓝 x) := by
    refine tendsto_pi_nhds.2 fun a ↦ ?_
    have h1 := ((tendsto_nat_floor_mul_div_atTop (hx a)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h1
    refine h1.congr fun k ↦ ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  have h := le_of_tendsto' ((hHc.tendsto x).comp hlim) fun k ↦ by
    rw [Function.comp_apply, hHs]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hint _ fun a ↦ Nat.succ_pos _)
  exact sub_nonpos.1 h

/-- Step 1 of the proof of [INC-P017, Lemma `lem:optspider`]: the weights of an optimal spider are
not one of the `e_j`. -/
lemma ne_single_of_forall_localPayoff_le [Nontrivial α] (hv : AffineIndependent ℝ v)
    (hw : IsLocalWeights v w) {R : Measure (Omega α)} (hR : IsSpider v w R)
    (hmax : ∀ R' : Measure (Omega α), IsLimitPolicy α R' → localPayoff v 1 R' ≤ localPayoff v 1 R)
    (j : α) : w ≠ Pi.single j 1 := by
  rintro rfl
  have hL := hR.isLimitPolicy
  have hin : ∀ k, ⟪v j, v k⟫_ℝ = ‖v j‖ ^ 2 := fun k ↦ by
    simpa [Pi.single_apply, ite_smul] using hw.inner_eq k
  have hpos : ∀ k ≠ j, 0 < ⟪v k - v j, v k⟫_ℝ := fun k hk ↦ by
    have h1 : 0 < ‖v k - v j‖ ^ 2 := by
      have := norm_pos_iff.2 (sub_ne_zero.2 (hv.injective.ne hk)); positivity
    have h2 : ‖v k - v j‖ ^ 2 = ⟪v k - v j, v k⟫_ℝ := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm, hin k]
      ring
    exact h2 ▸ h1
  -- the other arms are never pulled
  have hzero : ∀ᵐ p ∂R, ∀ k ≠ j, ∀ s, p.2 s k = 0 ∧ p.1 s k = 0 := by
    have h : ∀ k ≠ j, ∀ᵐ p ∂R, ∀ s, p.2 s k = 0 ∧ p.1 s k = 0 := fun k hk ↦ by
      refine (ae_eq_zero_of_forall_nonneg hL (Pi.single k 1) (hR.mem_leg.mono fun p hp s ↦ ?_)).mono
        fun p hp ↦ hp k (by simp)
      obtain ⟨i, L, q, hx, hq⟩ := hp s
      have h1 : ∑ l, (Pi.single k 1 : α → ℝ) l * p.1 s l = if k = i then q else 0 := by
        simp [hx, Pi.single_apply, hk]
      rw [h1]
      split_ifs with hki
      · exact nonneg_of_mul_nonneg_left (hki ▸ hq j) (hpos k hk)
      · exact le_rfl
    exact ae_all_iff.2 fun k ↦ by
      by_cases hk : k = j
      · exact ae_of_all _ fun p h ↦ (h hk).elim
      · exact (h k hk).mono fun p hp _ ↦ hp
  -- the payoff is `0`
  set J : α → α → ℝ := fun a b ↦ ∫ p, ∫ s in Set.Ioc 0 1, p.1 s a ∂clockMeasure p.2 b ∂R with hJ
  have hrow : ∀ a b, a ≠ j → J a b = 0 := fun a b ha ↦ by
    refine integral_eq_zero_of_ae (hzero.mono fun p hp ↦ ?_)
    simp [(hp a ha _).2]
  have hcol : ∀ a b, b ≠ j → J a b = 0 := fun a b hb ↦ by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hzero, hL.ae_mem] with p hp hp2
    have h1 : clockMeasure p.2 b = 0 := by
      rw [← Measure.measure_univ_eq_zero, clockMeasure_univ hp2.2, (hp b hb 1).1,
        ENNReal.ofReal_zero]
    simp [h1]
  have hall : ∀ a b, J a b = 0 := fun a b ↦ by
    by_cases hb : b = j
    · subst hb
      rw [← sum_integral_reward_clock_eq_zero hL a]
      exact (Finset.sum_eq_single b (fun i _ hi ↦ hcol a i hi) (by simp)).symm
    · exact hcol a b hb
  have hpay : localPayoff v 1 R = 0 := by
    rw [localPayoff_eq_sum v hL]
    exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦
      mul_eq_zero_of_right _ (hall a b)
  -- the leader of the arms `j` and `k` is better
  obtain ⟨k, hk⟩ := exists_ne j
  have h := slope_le_of_nonneg (v := v) (Υ := 0) (fun R' hR' ↦ by
    rw [zero_mul, ← hpay]; exact hmax R' hR') (ε := fun _ ↦ 1) (fun _ ↦ one_pow 2)
    (x := Pi.single j 1 + Pi.single k 1) fun a ↦ add_nonneg
      (by rw [Pi.single_apply]; split_ifs <;> simp) (by rw [Pi.single_apply]; split_ifs <;> simp)
  simp only [Pi.add_apply, one_mul, add_smul, add_mul, Finset.sum_add_distrib, Pi.single_apply,
    ite_mul, ite_smul, zero_mul, zero_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, mul_zero] at h
  have h1 := hpos k hk
  rw [inner_sub_left, real_inner_self_eq_norm_sq, hin] at h1
  rw [real_inner_comm, hin] at h
  linarith

/-- Step 2 of the proof of [INC-P017, Lemma `lem:optspider`]: `(eq:test)`, multiplied by
`N = ∑_a |w_a|`, for one of the two signs. With `κ = ∑_a w_a |v_a - v̂|²` and a sign `θ` such that
no limit policy has a payoff larger than `(θ κ / N) ∫_0^1 √(2 s / π) ds`, for every arm `l` and
every sign `e` with `e θ w_l ≥ 0`, `e (N |v_l|² - ⟨v_l, ∑_a |w_a| v_a⟩) ≤ θ κ`. -/
lemma weight_test [Nontrivial α] (hw : IsLocalWeights v w) {θ : ℝ} (hθ : θ ^ 2 = 1)
    (hmax : ∀ R' : Measure (Omega α), IsLimitPolicy α R' → localPayoff v 1 R' ≤
      θ * (∑ a, w a * ‖v a - ∑ b, w b • v b‖ ^ 2) / (∑ a, |w a|) *
        ∫ s in (0 : ℝ)..1, √(2 * s / Real.pi)) (l : α) {e : ℝ} (he : e ^ 2 = 1)
    (hel : 0 ≤ e * (θ * w l)) :
    e * ((∑ a, |w a|) * ‖v l‖ ^ 2 - ⟪v l, ∑ a, |w a| • v a⟫_ℝ) ≤
      θ * ∑ a, w a * ‖v a - ∑ b, w b • v b‖ ^ 2 := by
  set N := ∑ a, |w a|
  set u := ∑ b, w b • v b with hu
  set κ := ∑ a, w a * ‖v a - u‖ ^ 2 with hκ
  set V := ∑ a, |w a| • v a with hV
  have hN : 0 < N := by
    refine (one_pos.trans_le ?_)
    rw [← hw.sum_eq_one]
    exact Finset.sum_le_sum fun a _ ↦ le_abs_self _
  have hθ' : |θ| = 1 := (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 (by rwa [sq_abs])
  -- the signs of the test
  let ε : α → ℝ := fun a ↦ if a = l then e else if 0 ≤ θ * w a then 1 else -1
  have hε : ∀ a, ε a ^ 2 = 1 := fun a ↦ by
    simp only [ε]; split_ifs <;> simp [he]
  have habs : ∀ a, ε a * |w a| = θ * w a := fun a ↦ by
    have h1 : |w a| = |θ * w a| := by rw [abs_mul, hθ', one_mul]
    simp only [ε]
    split_ifs with hal h0
    · subst hal
      have h2 : |θ * w a| = e * (θ * w a) := by
        rw [← abs_of_nonneg hel, abs_mul e, (pow_eq_one_iff_of_nonneg (abs_nonneg e) two_ne_zero).1
          (by rwa [sq_abs]), one_mul]
      rw [h1, h2, ← mul_assoc, ← sq, he, one_mul]
    · rw [h1, abs_of_nonneg h0, one_mul]
    · rw [h1, abs_of_neg (not_le.1 h0)]; ring
  have hκ' : κ = ∑ a, w a * ‖v a‖ ^ 2 - ‖u‖ ^ 2 := by
    have h := Finset.sum_mul_norm_sub_sq_eq Finset.univ hw.sum_eq_one 0 v
    simp only [zero_sub, norm_neg, norm_sub_rev (∑ l, w l • v l)] at h
    linarith
  have huV : ⟪u, V⟫_ℝ = N * ‖u‖ ^ 2 := by
    simp only [hV, inner_sum, inner_smul_right, hu, hw.inner_eq, N, Finset.sum_mul]
  -- the test at the weights `|w| + s e_l`
  have key : ∀ s : ℝ, 0 < s → e * (N * ‖v l‖ ^ 2 - ⟪v l, V⟫_ℝ) ≤ θ * κ + s * (θ * κ / N) :=
    fun s hs ↦ by
      have h := slope_le_of_nonneg hmax hε (x := fun a ↦ |w a| + if a = l then s else 0)
        fun a ↦ add_nonneg (abs_nonneg _) (by split_ifs <;> simp [hs.le])
      have h1 : ∀ a, ε a * (|w a| + if a = l then s else 0) =
          θ * w a + if a = l then s * e else 0 := fun a ↦ by
        rw [mul_add, habs]
        split_ifs with hal
        · simp only [ε, hal, ite_true]; ring
        · rw [mul_zero]
      simp only [h1, add_smul, add_mul, Finset.sum_add_distrib, ite_mul, ite_smul, zero_mul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_smul, ← Finset.smul_sum,
        inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq] at h
      simp only [mul_assoc, ← Finset.mul_sum] at h
      rw [← hu, ← hV, huV, hw.inner_eq l] at h
      have h2 : ∑ a, w a * ‖v a‖ ^ 2 = κ + ‖u‖ ^ 2 := by linarith
      rw [h2] at h
      have h3 : (N + s) ^ 2 * (θ * κ / N) = (N + s) * (θ * κ) + s * ((N + s) * (θ * κ / N)) := by
        field_simp
      have h4 : s * (e * (N * ‖v l‖ ^ 2 - ⟪v l, V⟫_ℝ)) ≤ s * (θ * κ + s * (θ * κ / N)) := by
        have h5 : (N + s) * (θ * κ / N) = θ * κ + s * (θ * κ / N) := by field_simp
        rw [← h5]
        linarith
      exact le_of_mul_le_mul_left h4 hs
  have hlim : Tendsto (fun s : ℝ ↦ θ * κ + s * (θ * κ / N)) (𝓝[>] 0) (𝓝 (θ * κ)) := by
    have : Continuous fun s : ℝ ↦ θ * κ + s * (θ * κ / N) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)

omit [DecidableEq α] in
/-- `|∑_a c_a x_a|² ≤ (∑_a c_a) ∑_a c_a |x_a|²` for weights `c_a ≥ 0`. -/
private lemma norm_sum_smul_sq_le {c : α → ℝ} (hc : ∀ a, 0 ≤ c a) (x : α → E) :
    ‖∑ a, c a • x a‖ ^ 2 ≤ (∑ a, c a) * ∑ a, c a * ‖x a‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun a _ ↦ hc a)
      (fun a _ ↦ mul_nonneg (hc a) (sq_nonneg _)) fun a _ ↦ le_of_eq ?_)
  rw [norm_smul, Real.norm_of_nonneg (hc a)]
  ring

/-- Steps 3 and 4 of the proof of [INC-P017, Lemma `lem:optspider`]: the inequalities `(eq:test)`
imply that the weights are nonnegative and that the arms with a positive weight have the largest
norm. -/
lemma nonneg_of_weight_test (hv : AffineIndependent ℝ v) (hw : IsLocalWeights v w)
    (hne : ∀ j, w ≠ Pi.single j 1) {θ : ℝ} (hθ : θ ^ 2 = 1)
    (hpos : 0 ≤ θ * ∑ a, w a * ‖v a - ∑ b, w b • v b‖ ^ 2)
    (htest : ∀ l e, e ^ 2 = 1 → 0 ≤ e * (θ * w l) →
      e * ((∑ a, |w a|) * ‖v l‖ ^ 2 - ⟪v l, ∑ a, |w a| • v a⟫_ℝ) ≤
        θ * ∑ a, w a * ‖v a - ∑ b, w b • v b‖ ^ 2) :
    (∀ j, 0 ≤ w j) ∧ ∀ j, 0 < w j → ∀ k, ‖v k‖ ≤ ‖v j‖ := by
  set N := ∑ a, |w a|
  set u := ∑ b, w b • v b with hu
  set κ := ∑ a, w a * ‖v a - u‖ ^ 2 with hκ
  set V := ∑ a, |w a| • v a with hV
  let x : α → E := fun a ↦ v a - u
  -- no vector is the point `v̂`
  have hx0 : ∀ l, x l ≠ 0 := fun l hl ↦ by
    have h1 : ∑ b, (Pi.single l 1 : α → ℝ) b • v b = u := by
      simp [Pi.single_apply, ite_smul, sub_eq_zero.1 hl]
    refine hne l (hw.unique hv ⟨by simp, fun w' hw' ↦ ?_⟩)
    rw [h1]
    exact hw.norm_le w' hw'
  have hux : ∀ l, ⟪u, x l⟫_ℝ = 0 := fun l ↦ by
    simp only [x]
    rw [inner_sub_right, hu, hw.inner_eq, real_inner_self_eq_norm_sq, sub_self]
  have hnorm : ∀ l, ‖v l‖ ^ 2 = ‖u‖ ^ 2 + ‖x l‖ ^ 2 := fun l ↦ by
    have h1 : v l = u + x l := by simp [x]
    rw [h1, norm_add_sq_real, hux]; ring
  have hwx : ∑ a, w a • x a = 0 := by
    simp only [x, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw.sum_eq_one, one_smul]
    exact sub_self u
  set Z := ∑ a, |w a| • x a with hZ
  have hVZ : V = N • u + Z := by
    simp only [hV, hZ, x, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, N]
    abel
  have hb : ∀ l, N * ‖v l‖ ^ 2 - ⟪v l, V⟫_ℝ = N * ‖x l‖ ^ 2 - ⟪x l, Z⟫_ℝ := fun l ↦ by
    have h1 : ⟪u, Z⟫_ℝ = 0 := by simp [hZ, inner_sum, inner_smul_right, hux]
    have h2 : v l = u + x l := by simp [x]
    rw [hnorm, hVZ, h2, inner_add_left, inner_add_right, inner_add_right, inner_smul_right,
      inner_smul_right, h1, real_inner_self_eq_norm_sq, real_inner_comm, hux]
    ring
  simp only [hb] at htest
  have hsign : ∀ l, ∃ e, e ^ 2 = 1 ∧ e * (θ * w l) = |w l| := fun l ↦ by
    have h1 : |w l| = |θ * w l| := by
      rw [abs_mul, (pow_eq_one_iff_of_nonneg (abs_nonneg θ) two_ne_zero).1 (by rwa [sq_abs]),
        one_mul]
    rcases le_total 0 (θ * w l) with h | h
    · exact ⟨1, one_pow 2, by rw [h1, abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [h1, abs_of_nonpos h]; ring⟩
  -- the inequalities of the arms with `w_l ≠ 0` are equalities
  have heq : ∀ l, |w l| * (N * ‖x l‖ ^ 2 - ⟪x l, Z⟫_ℝ) = w l * κ := by
    have hle : ∀ l, θ * w l * (N * ‖x l‖ ^ 2 - ⟪x l, Z⟫_ℝ) ≤ |w l| * (θ * κ) := fun l ↦ by
      obtain ⟨e, he, hel⟩ := hsign l
      have h1 := mul_le_mul_of_nonneg_left (htest l e he (hel ▸ abs_nonneg _)) (abs_nonneg (w l))
      refine le_trans (le_of_eq ?_) h1
      rw [← hel]
      linear_combination (-(θ * w l * (N * ‖x l‖ ^ 2 - ⟪x l, Z⟫_ℝ))) * he
    have hsum : ∑ l, θ * w l * (N * ‖x l‖ ^ 2 - ⟪x l, Z⟫_ℝ) = ∑ l, |w l| * (θ * κ) := by
      have h1 : ∑ l, w l * ⟪x l, Z⟫_ℝ = 0 := by
        simp only [← real_inner_smul_left, ← sum_inner, hwx, inner_zero_left]
      rw [← Finset.sum_mul, Finset.sum_congr rfl fun l _ ↦ show θ * w l * (N * ‖x l‖ ^ 2 -
        ⟪x l, Z⟫_ℝ) = θ * N * (w l * ‖x l‖ ^ 2) - θ * (w l * ⟪x l, Z⟫_ℝ) by ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
      change θ * N * κ - θ * 0 = N * (θ * κ)
      ring
    intro l
    have h1 := (Finset.sum_eq_sum_iff_of_le fun l _ ↦ hle l).1 hsum l (Finset.mem_univ l)
    obtain ⟨e, he, hel⟩ := hsign l
    have h2 : |w l| * |w l| = w l * w l := abs_mul_abs_self _
    by_cases hl : w l = 0
    · simp [hl]
    · refine mul_left_cancel₀ hl ?_
      linear_combination |w l| * θ * h1 - (|w l| * w l * (N * ‖x l‖ ^ 2 - ⟪x l, Z⟫_ℝ)) * hθ +
        κ * h2 + κ * |w l| * |w l| * hθ
  -- the positive and the negative parts of the weights
  let c : α → ℝ := fun a ↦ (|w a| + w a) / 2
  let d : α → ℝ := fun a ↦ (|w a| - w a) / 2
  have hc : ∀ a, 0 ≤ c a := fun a ↦ by simp only [c]; linarith [neg_abs_le (w a)]
  have hd : ∀ a, 0 ≤ d a := fun a ↦ by simp only [d]; linarith [le_abs_self (w a)]
  have hsumc : ∑ a, c a = 1 + ∑ a, d a := by
    rw [← hw.sum_eq_one, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [c, d]; ring
  have hNd : N = 1 + 2 * ∑ a, d a := by
    rw [← hw.sum_eq_one, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [d]; ring
  have hcx : ∑ a, c a • x a = ∑ a, d a • x a := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hwx]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← sub_smul]; congr 1; simp only [c, d]; ring
  have hZd : Z = (2 : ℝ) • ∑ a, d a • x a := by
    rw [two_smul]
    nth_rewrite 1 [← hcx]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← add_smul]; congr 1; simp only [c, d]; ring
  have hA := norm_sum_smul_sq_le hc x
  have hB := norm_sum_smul_sq_le hd x
  have hκ2 : κ = ∑ a, c a * ‖x a‖ ^ 2 - ∑ a, d a * ‖x a‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [c, d, x]; ring
  -- the equation `(eq:balance)`
  have hbal : N * (∑ a, c a * ‖x a‖ ^ 2 + ∑ a, d a * ‖x a‖ ^ 2) - ‖Z‖ ^ 2 = κ := by
    have h1 : ∑ a, |w a| * ⟪x a, Z⟫_ℝ = ‖Z‖ ^ 2 := by
      simp only [← real_inner_smul_left, ← sum_inner, ← hZ, real_inner_self_eq_norm_sq]
    have h2 := Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) ↦ heq l
    rw [← Finset.sum_mul, hw.sum_eq_one, one_mul] at h2
    rw [← h2, ← h1, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [c, d]; ring
  rw [hsumc, hcx] at hA
  rw [hZd, norm_smul, mul_pow, hκ2, hNd] at hbal
  set n := ∑ a, d a
  set A := ∑ a, c a * ‖x a‖ ^ 2
  set B := ∑ a, d a * ‖x a‖ ^ 2
  set q := ‖∑ a, d a • x a‖ ^ 2
  norm_num at hbal
  have hn0 : 0 ≤ n := Finset.sum_nonneg fun a _ ↦ hd a
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun a _ ↦ mul_nonneg (hd a) (sq_nonneg _)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun a _ ↦ mul_nonneg (hc a) (sq_nonneg _)
  have hq0 : 0 ≤ q := sq_nonneg _
  have hn : n = 0 := by
    by_contra hn
    have hn' : 0 < n := hn0.lt_of_ne' hn
    have h1 : n * A + (1 + n) * B = 2 * q := by linarith
    have h2 : q ≤ 0 := by
      have h3 := mul_le_mul_of_nonneg_left hA (sq_nonneg n)
      have h4 := mul_le_mul_of_nonneg_left hB (sq_nonneg (1 + n))
      nlinarith [congrArg (fun z ↦ n * (1 + n) * z) h1]
    have h5 : B = 0 := by nlinarith [mul_nonneg hn0 hA0, mul_nonneg hn0 hB0]
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (hd a) (sq_nonneg _)).1 h5
    refine hn (Finset.sum_eq_zero fun a ha ↦ (mul_eq_zero.1 (h6 a ha)).resolve_right ?_)
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (hx0 a))
  have hd0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hd a).1 hn
  have habs : ∀ a, |w a| = w a := fun a ↦ by
    have := hd0 a (Finset.mem_univ a)
    simp only [d] at this
    linarith
  have hw0 : ∀ a, 0 ≤ w a := fun a ↦ abs_eq_self.1 (habs a)
  have hZ0 : Z = 0 := by simp only [hZ, habs, hwx]
  have hN1 : N = 1 := by rw [hNd, hn]; ring
  simp only [hZ0, inner_zero_right, sub_zero, hN1, one_mul] at heq htest
  refine ⟨hw0, fun j hj k ↦ ?_⟩
  have h1 : ‖x j‖ ^ 2 = κ := by
    have := heq j
    rw [habs] at this
    exact mul_left_cancel₀ hj.ne' this
  have hκ0 : 0 < κ := h1 ▸ by have := norm_pos_iff.2 (hx0 j); positivity
  have hθ1 : θ = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hθ.trans (one_pow 2).symm) with h | h
    · exact h
    · rw [h] at hpos; linarith
  have h2 := htest k 1 (one_pow 2) (by rw [hθ1]; simpa using hw0 k)
  rw [← abs_norm (v k), ← abs_norm (v j), ← sq_le_sq, hnorm, hnorm, h1]
  rw [hθ1] at h2
  linarith

end Weights

/-- [INC-P017, Lemma `lem:optspider`] Let `R` be a spider whose payoff is the largest at every
horizon `r ∈ (0, 1]`. Then (i) almost surely the rewards are on the line `ℝ w` for a set of times of
measure `0`; (ii) the weights are nonnegative and at least two of them are positive; (iii) the arms
with a positive weight have the largest norm `|v_j|`, and their clocks are positive at all times
`r > 0`, almost surely. -/
theorem optspider
    {α : Type*} [Fintype α] [Nontrivial α] [DecidableEq α]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : α → E} (hv : AffineIndependent ℝ v) {w : α → ℝ}
    (hw : Incognita.StochasticBandits.LimitGame.IsLocalWeights v w)
    {R : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α)}
    (hR : Incognita.StochasticBandits.LimitGame.IsSpider v w R)
    (hmax : ∀ r : unitInterval, 0 < r →
      ∀ R' : MeasureTheory.Measure (Incognita.StochasticBandits.LimitGame.Omega α),
        Incognita.StochasticBandits.LimitGame.IsLimitPolicy α R' →
          Incognita.StochasticBandits.LimitGame.localPayoff v r R' ≤
            Incognita.StochasticBandits.LimitGame.localPayoff v r R) :
    (∀ᵐ p ∂R, MeasureTheory.volume {s : unitInterval | p.1 s ∈ Submodule.span ℝ {w}} = 0) ∧
    ((∀ j : α, 0 ≤ w j) ∧ ∃ j k : α, j ≠ k ∧ 0 < w j ∧ 0 < w k) ∧
    ∀ j : α, 0 < w j → (∀ k : α, ‖v k‖ ≤ ‖v j‖) ∧
      ∀ᵐ p ∂R, ∀ r : unitInterval, 0 < r → 0 < p.2 r j := by
  have hmax1 := hmax 1 zero_lt_one
  have hne := ne_single_of_forall_localPayoff_le hv hw hR hmax1
  obtain ⟨hlaw, hclock, -⟩ := spider_law hv hw hne hR
  obtain ⟨θ, hθ, hpay⟩ := spider_payoff hv hw hne hR
  have hθ2 : θ ^ 2 = 1 := by rcases hθ with rfl | rfl <;> norm_num
  have hmax2 : ∀ R' : Measure (Omega α), IsLimitPolicy α R' → localPayoff v 1 R' ≤
      θ * (∑ a, w a * ‖v a - ∑ b, w b • v b‖ ^ 2) / (∑ a, |w a|) *
        ∫ s in (0 : ℝ)..1, √(2 * s / Real.pi) := fun R' hR' ↦ by
    refine (hmax1 R' hR').trans_eq ?_
    rw [hpay 1, div_mul_eq_mul_div]
    rfl
  -- the optimal payoff is nonnegative: pulling one arm has the payoff `0`
  have hN : 0 < ∑ a, |w a| := by
    refine one_pos.trans_le ?_
    rw [← hw.sum_eq_one]
    exact Finset.sum_le_sum fun a _ ↦ le_abs_self _
  have hpos : 0 ≤ θ * ∑ a, w a * ‖v a - ∑ b, w b • v b‖ ^ 2 := by
    obtain ⟨l⟩ : Nonempty α := inferInstance
    have h := slope_le_of_nonneg hmax2 (ε := fun _ ↦ 1) (fun _ ↦ one_pow 2) (x := Pi.single l 1)
      fun a ↦ by rw [Pi.single_apply]; split_ifs <;> simp
    simp only [one_mul, Pi.single_apply, ite_mul, ite_smul, zero_mul, zero_smul, one_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, real_inner_self_eq_norm_sq, sub_self,
      one_pow] at h
    have h1 := mul_nonneg h hN.le
    rwa [div_mul_cancel₀ _ hN.ne'] at h1
  obtain ⟨hw0, hbig⟩ := nonneg_of_weight_test hv hw hne hθ2 hpos fun l e he hel ↦
    weight_test hw hθ2 hmax2 l he hel
  refine ⟨hlaw, ⟨hw0, ?_⟩, fun j hj ↦ ⟨hbig j hj, hclock.mono fun p hp r hr ↦
    (hp r hr j).1 hj.ne'⟩⟩
  obtain ⟨j, -, hj⟩ := exists_ne_weight_ne_zero hw hne (Classical.arbitrary α)
  obtain ⟨k, hjk, hk⟩ := exists_ne_weight_ne_zero hw hne j
  exact ⟨j, k, hjk, (hw0 j).lt_of_ne' hj, (hw0 k).lt_of_ne' hk⟩

end Incognita.P017
