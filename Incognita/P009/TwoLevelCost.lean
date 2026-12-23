/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.ConstantLevel
public import Incognita.P009.FrozenDecomposition
public import Incognita.P009.TwoLevelCrossing

/-! # P009, `thm:hk-upper`(ii), Steps 1–5: the cost of a two-level Gaussian index

`two_level_cost` bounds `𝒦_inf (E N_a(T) - 1)` for the Gaussian index with the level `H` at the
counts `n ≤ n₁` and `l ≤ H` beyond, at a fixed horizon, by explicit terms [INC-P009, proof of
Theorem `thm:hk-upper`(ii), Step 5]. With `b = √(2H)` and `F = T φ(b) / b³`, the two cases are

* the gaps `Δ > √(l / (2 n₁))` (the paper's `Δ > Δ₁`), which leave at the level `H` and fail with
  the cost `F g(b (1 - η) Δ) / (1 - η)²`, `g(y) = (1 + y + y²/2) e^{-y}` (Step 3);
* the smaller gaps, which leave at the level `l` up to `(l / 4) e^{-l / 4}`
  (`sum_two_level_tail_le`, Step 2b) and fail with the cost `F / (1 - η)²`.

The partial term and the failures at counts above `n₁` are common to both cases.
-/

@[expose] public section

open MeasureTheory Finset Learning Bandits Incognita.StochasticBandits

open Real (exp log exp_pos)

open ProbabilityTheory (gaussianReal gaussianPDFReal gaussianPDFReal_nonneg cdf cdf_nonneg
  cdf_le_one monotone_cdf HasLaw iIndepFun)

namespace Incognita.P009

/-- `Φ̄(√(2l) / 2) ≤ e^{-l / 4}` for `l ≥ 0`: the Gaussian tail bound of LMLExplore at
`√(2l) / 2`. -/
lemma cdf_neg_half_sqrt_le {l : ℝ} (hl : 0 ≤ l) :
    cdf (gaussianReal 0 1) (-(√(2 * l) / 2)) ≤ exp (-l / 4) := by
  have h := LMLExplore.measureReal_Ici_gaussianReal_zero_one_le_exp
    (by positivity : 0 ≤ √(2 * l) / 2)
  rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 one_ne_zero, NNReal.coe_one,
    Real.sqrt_one, div_one, zero_sub, div_pow, Real.sq_sqrt (by positivity),
    show -(2 * l / 2 ^ 2) / 2 = -l / 4 by ring] at h
  linarith [exp_pos (-l / 4)]

/-- [INC-P009, proof of Theorem `thm:hk-upper`(ii), Step 2b] The normal term of a small gap,
`Δ² n₁ ≤ l / 2`, for the level `H` at the counts `n ≤ n₁` and `l` beyond:
`∑_{s < T} Φ̄(√s Δ - b_s) ≤ (2l + 1) / Δ² + n₁ e^{-l / 4}`. -/
lemma sum_two_level_tail_le {H l Δ : ℝ} (hl : 2 ≤ l) (hΔ : 0 < Δ) {n₁ : ℕ}
    (hsmall : Δ ^ 2 * n₁ ≤ l / 2) (T : ℕ) :
    ∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1)
        (-(√(s : ℝ) * Δ - √(2 * if s ≤ n₁ then H else l))) ≤
      (2 * l + 1) / Δ ^ 2 + n₁ * exp (-l / 4) := by
  set β := √(2 * l) with hβ
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have hβ2 : β ^ 2 = 2 * l := Real.sq_sqrt (by linarith)
  have hterm : ∀ s ∈ Ico 1 T, cdf (gaussianReal 0 1)
      (-(√(s : ℝ) * Δ - √(2 * if s ≤ n₁ then H else l))) ≤
        cdf (gaussianReal 0 1) (-(√(s : ℝ) * Δ - β)) +
          if s ≤ n₁ then exp (-l / 4) else 0 := by
    intro s _
    split_ifs with hs
    · -- `√s Δ ≤ β / 2`, so that `Φ̄(√s Δ - β) ≥ 1 - Φ̄(β / 2)`
      have hs' : (s : ℝ) ≤ n₁ := by exact_mod_cast hs
      have h1 : √(s : ℝ) * Δ ≤ β / 2 := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg s), div_pow, hβ2]
        nlinarith [mul_le_mul_of_nonneg_left hs' (sq_nonneg Δ)]
      have h2 : cdf (gaussianReal 0 1) (β / 2) ≤ cdf (gaussianReal 0 1) (-(√(s : ℝ) * Δ - β)) :=
        monotone_cdf _ (by linarith)
      have h3 := TauCeti.Probability.cdf_gaussianReal_zero_one_neg (β / 2)
      have h4 := cdf_neg_half_sqrt_le (by linarith : 0 ≤ l)
      have h5 := cdf_le_one (gaussianReal 0 1) (-(√(s : ℝ) * Δ - √(2 * H)))
      linarith
    · rw [add_zero]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← hβ2]
  refine add_le_add (sum_cdf_normal_le β hΔ T) ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have hsub : (Ico 1 T).filter (· ≤ n₁) ⊆ Ioc 0 n₁ := fun s hs ↦ by
    simp only [mem_filter, mem_Ico, mem_Ioc] at hs ⊢
    omega
  exact_mod_cast (card_le_card hsub).trans_eq (by simp)

/-- [INC-P009, proof of Theorem `thm:hk-upper`(ii), Step 3] The failures at the level `b² / 2`:
`T γ² P(∃ n ≤ m, S_n ≤ -γ n - b √n) ≤ (2 T φ(b) / b³) (1 + y + y²/2) e^{-y}`, `y = b γ`. -/
lemma mul_sq_mul_crossing_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (hξind : iIndepFun ξ P) {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) (T m : ℕ) :
    T * γ ^ 2 * P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧
        ∑ i ∈ range n, ξ i ω ≤ -γ * n - b * √(n : ℝ)} ≤
      2 * T * gaussianPDFReal 0 1 b / b ^ 3 *
        (((b * γ) ^ 2 / 2 + b * γ + 1) * exp (-(b * γ))) := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_tsum_cdf_neg_add_mul_sqrt_le hb hγ (Nat.cast_nonneg T)).2
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_exists_crossing_le_tsum hξind hξ b hγ).trans_eq ?_)
  · rintro ω ⟨n, hn, -, hle⟩
    exact ⟨n, hn, hle⟩
  · simp only [neg_add']

/-- `(1 + y + y²/2) e^{-y} ≤ 16 e^{-3y/4}` for `y ≥ 0`. -/
lemma quadratic_mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) :
    (y ^ 2 / 2 + y + 1) * exp (-y) ≤ 16 * exp (-(3 / 4 * y)) := by
  have h := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ y / 4)
  have h1 : exp (-(3 / 4 * y)) = exp (y / 4) * exp (-y) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (exp_pos _).le

/-- [INC-P009, proof of Theorem `thm:hk-upper`(ii), Steps 1–5] **The cost of a two-level Gaussian
index**, at a fixed horizon `T`: the level is `H` at the counts `n ≤ n₁` and `l ≤ H` beyond, `η` is
the split and `y₀² n₁ ≤ H l`. -/
lemma two_level_cost {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {T n₁ : ℕ} (hT : 1 ≤ T) (hn₁ : 1 ≤ n₁) {H l η y₀ : ℝ}
    (hl : 2 ≤ l) (hlH : l ≤ H) (hη₀ : 0 < η) (hη₁ : η < 1)
    (hy : y₀ ^ 2 * n₁ ≤ H * l) {alg : Algorithm Unit α ℝ}
    (halg : IsIndexPolicy alg (gaussianIndex fun _ n ↦ if n ≤ n₁ then H else l)) (θ : α → ℝ)
    {a : α} (ha : θ a < ⨆ k, θ k) :
    let φ := gaussianPDFReal 0 1 √(2 * H)
    let F := T * φ / √(2 * H) ^ 3
    (expFamilyKinf (gaussianReal 0 1) θ a).toReal *
        (∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure alg
          (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
      max (H + F * (16 * exp (-(3 / 4 * ((1 - η) * y₀)))) / (1 - η) ^ 2)
          (l + l / 4 * exp (-l / 4) + F / (1 - η) ^ 2) + 1 / 2 +
        (H + 1 / 2) / η ^ 2 *
          (2 * √(2 * exp 1) * ((2 * H + 1) * log T + 1) * (φ / √(2 * H)) +
            (Nat.log 2 T + 1) * (exp 1 * (√(2 * l + 1) * exp (-l)))) +
        4 * exp 1 * √(2 * l + 1) * (T * exp (-l)) / (l * (1 - η) ^ 2 * n₁) := by
  intro φ F
  set Δ := (⨆ k, θ k) - θ a with hΔdef
  have hΔ : 0 < Δ := sub_pos.2 ha
  have hn0 : (0 : ℝ) < n₁ := by exact_mod_cast hn₁
  have hη : 0 < 1 - η := by linarith
  have hl0 : 0 < l := by linarith
  have hH0 : 0 < H := by linarith
  set b := √(2 * H) with hbdef
  set β := √(2 * l) with hβdef
  have hb2 : b ^ 2 = 2 * H := Real.sq_sqrt (by linarith)
  have hβ2 : β ^ 2 = 2 * l := Real.sq_sqrt (by linarith)
  have hb1 : 1 ≤ b := Real.one_le_sqrt.2 (by linarith)
  have hb0 : 0 < b := by linarith
  have hβ0 : 0 < β := Real.sqrt_pos.2 (by linarith)
  have hφ0 : 0 ≤ φ := gaussianPDFReal_nonneg 0 1 _
  have hF0 : 0 ≤ F := by positivity
  -- a random walk with `𝒩(0, 1)` steps: the coordinates of the product measure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ x i
  have hξm : ∀ i, Measurable (ξ i) := fun i ↦ measurable_pi_apply i
  have hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P := fun i ↦
    ⟨(hξm i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hξind : iIndepFun ξ P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hdec := frozen_gaussian_decomposition hξm hξ hξind
    (fun n ↦ if n ≤ n₁ then H else l) T halg θ ha η
  simp only [← hΔdef] at hdec
  set p : ℝ → ℝ := fun γ ↦ P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ ∑ i ∈ range n, ξ i ω ≤
    -γ * n - √(2 * if n ≤ n₁ then H else l) * √(n : ℝ)} with hp
  change _ ≤ _ + _ * p 0 + _ * p ((1 - η) * Δ) at hdec
  let ph : ℝ → ℝ := fun γ ↦ P.real {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ ∑ i ∈ range n, ξ i ω ≤
    -γ * n - b * √(n : ℝ)}
  let pl : ℝ → ℝ := fun γ ↦ P.real {ω | ∃ n : ℕ, n₁ < n ∧ n ≤ T ∧ ∑ i ∈ range n, ξ i ω ≤
    -γ * n - β * √(n : ℝ)}
  -- the split of the crossings at the count `n₁`
  have hsplit : ∀ γ, p γ ≤ ph γ + pl γ := by
    intro γ
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    rintro ω ⟨n, hn, hnT, hle⟩
    split_ifs at hle with hs
    · exact Or.inl ⟨n, hn, hnT, hle⟩
    · exact Or.inr ⟨n, not_le.1 hs, hnT, hle⟩
  -- the partial term
  have hp0 : p 0 ≤ 2 * √(2 * exp 1) * ((2 * H + 1) * log T + 1) * (φ / b) +
      (Nat.log 2 T + 1) * (exp 1 * (√(2 * l + 1) * exp (-l))) := by
    refine (hsplit 0).trans (add_le_add ?_
      (measureReal_large_crossing_zero_le hξm hξ hξind hβ0 hβ2 hn₁ T))
    have h1 := (measureReal_exists_le_neg_mul_sqrt_le_iInf hξm hξind hξ hb0.le T).trans
      (pstar_le_two_mul_sqrt_two_mul_exp hb1 hT)
    rw [hb2] at h1
    refine le_trans (le_of_eq ?_) h1
    simp only [ph, neg_zero, zero_mul, zero_sub, neg_mul]
  have hle : ∀ s : ℕ, √(2 * if s ≤ n₁ then H else l) ≤ b := fun s ↦
    Real.sqrt_le_sqrt (by split_ifs <;> linarith)
  have hnormal : ∀ δ, 0 < δ → ∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1)
      (-(√(s : ℝ) * δ - √(2 * if s ≤ n₁ then H else l))) ≤ (2 * H + 1) / δ ^ 2 := fun δ hδ ↦ by
    rw [← hb2]
    exact (sum_le_sum fun s _ ↦ monotone_cdf _ (by linarith [hle s])).trans
      (sum_cdf_normal_le b hδ T)
  have hpartial : Δ ^ 2 / 2 * ((∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1)
      (-(√(s : ℝ) * (η * Δ) - √(2 * if s ≤ n₁ then H else l)))) * p 0) ≤
        (H + 1 / 2) / η ^ 2 * (2 * √(2 * exp 1) * ((2 * H + 1) * log T + 1) * (φ / b) +
          (Nat.log 2 T + 1) * (exp 1 * (√(2 * l + 1) * exp (-l)))) := by
    calc _ ≤ Δ ^ 2 / 2 * ((2 * H + 1) / (η * Δ) ^ 2 * p 0) := by
          have : 0 ≤ p 0 := measureReal_nonneg
          gcongr
          exact hnormal _ (by positivity)
      _ = (H + 1 / 2) / η ^ 2 * p 0 := by field_simp
      _ ≤ _ := by gcongr
  -- the failures at the counts above `n₁`
  have hd : 0 < (1 - η) * Δ := by positivity
  have hlow : Δ ^ 2 / 2 * (T * pl ((1 - η) * Δ)) ≤
      4 * exp 1 * √(2 * l + 1) * (T * exp (-l)) / (l * (1 - η) ^ 2 * n₁) := by
    have h1 := measureReal_large_crossing_le hξm hξ hξind hβ0 hd hβ2 hn₁ T
    rw [hβ2] at h1
    calc _ ≤ Δ ^ 2 / 2 * (T * (16 * exp 1 * (√(2 * l + 1) * exp (-l)) /
          (2 * l * ((1 - η) * Δ) ^ 2 * n₁))) := by gcongr
      _ = _ := by field_simp; ring
  -- the failures at the counts below `n₁`
  set y := b * ((1 - η) * Δ) with hydef
  have hy0 : 0 < y := by positivity
  have hhigh : Δ ^ 2 / 2 * (T * ph ((1 - η) * Δ)) ≤
      F * ((y ^ 2 / 2 + y + 1) * exp (-y)) / (1 - η) ^ 2 := by
    have h1 := mul_sq_mul_crossing_le hξ hξind hb0 hd T T
    rw [le_div_iff₀ (by positivity)]
    calc _ = T * ((1 - η) * Δ) ^ 2 * ph ((1 - η) * Δ) / 2 := by ring
      _ ≤ 2 * T * φ / b ^ 3 * ((y ^ 2 / 2 + y + 1) * exp (-y)) / 2 := by gcongr
      _ = _ := by ring
  -- the two ranges of the gap
  have hmain : Δ ^ 2 / 2 * ∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1)
      (-(√(s : ℝ) * Δ - √(2 * if s ≤ n₁ then H else l))) +
        F * ((y ^ 2 / 2 + y + 1) * exp (-y)) / (1 - η) ^ 2 ≤
      max (H + F * (16 * exp (-(3 / 4 * ((1 - η) * y₀)))) / (1 - η) ^ 2)
          (l + l / 4 * exp (-l / 4) + F / (1 - η) ^ 2) + 1 / 2 := by
    rcases le_or_gt (Δ ^ 2 * n₁) (l / 2) with hs | hs
    · have h1 : Δ ^ 2 / 2 * ∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1)
          (-(√(s : ℝ) * Δ - √(2 * if s ≤ n₁ then H else l))) ≤
            l + 1 / 2 + l / 4 * exp (-l / 4) := by
        calc _ ≤ Δ ^ 2 / 2 * ((2 * l + 1) / Δ ^ 2 + n₁ * exp (-l / 4)) := by
              gcongr
              exact sum_two_level_tail_le hl hΔ hs T
          _ = l + 1 / 2 + Δ ^ 2 * n₁ / 2 * exp (-l / 4) := by field_simp
          _ ≤ l + 1 / 2 + l / 2 / 2 * exp (-l / 4) := by gcongr
          _ = _ := by ring
      have h2 : (y ^ 2 / 2 + y + 1) * exp (-y) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos y)]
        linarith [Real.quadratic_le_exp_of_nonneg hy0.le]
      have h3 : F * ((y ^ 2 / 2 + y + 1) * exp (-y)) / (1 - η) ^ 2 ≤ F / (1 - η) ^ 2 := by
        gcongr
        exact mul_le_of_le_one_right hF0 h2
      linarith [le_max_right (H + F * (16 * exp (-(3 / 4 * ((1 - η) * y₀)))) / (1 - η) ^ 2)
        (l + l / 4 * exp (-l / 4) + F / (1 - η) ^ 2)]
    · have h1 : Δ ^ 2 / 2 * ∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1)
          (-(√(s : ℝ) * Δ - √(2 * if s ≤ n₁ then H else l))) ≤ H + 1 / 2 := by
        calc _ ≤ Δ ^ 2 / 2 * ((2 * H + 1) / Δ ^ 2) := by
              gcongr
              exact hnormal Δ hΔ
          _ = _ := by field_simp
      have h2 : y₀ ≤ b * Δ := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [mul_pow, hb2]
        refine le_of_mul_le_mul_right (hy.trans ?_) hn0
        nlinarith
      have h3 : (1 - η) * y₀ ≤ y := by
        rw [hydef]
        nlinarith
      have h4 : F * ((y ^ 2 / 2 + y + 1) * exp (-y)) / (1 - η) ^ 2 ≤
          F * (16 * exp (-(3 / 4 * ((1 - η) * y₀)))) / (1 - η) ^ 2 := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((quadratic_mul_exp_neg_le hy0.le).trans ?_) hF0) (by positivity)
        gcongr
      linarith [le_max_left (H + F * (16 * exp (-(3 / 4 * ((1 - η) * y₀)))) / (1 - η) ^ 2)
        (l + l / 4 * exp (-l / 4) + F / (1 - η) ^ 2)]
  rw [expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity), ← hΔdef]
  have h1 := mul_le_mul_of_nonneg_left hdec (by positivity : 0 ≤ Δ ^ 2 / 2)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsplit ((1 - η) * Δ))
    (Nat.cast_nonneg T : (0 : ℝ) ≤ T)) (by positivity : 0 ≤ Δ ^ 2 / 2)
  rw [mul_add, mul_add] at h1 h2
  linarith

end Incognita.P009
