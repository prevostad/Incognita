/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.LowerAnytime
public import Incognita.P009.PriceThresholds
public import Incognita.P009.ScEmpty
public import Incognita.P009.WitnessesLower

/-! # P009, `thm:price`(i), (ii): a class with the constant `B Δ^{-p}` needs `c ≥ -3/2 - p`

Proofs of the frozen statements `polyConstClass_eq_empty` and `polyConstClassAnytime_eq_empty`
[INC-P009, Theorem `thm:price`(i), (ii)], with exactly their types, on the Gaussian segment
`[-4, 1]` (`ϑ₀ = 0`, `w₀ = 1`, `v₋ = v₊ = 1`). They share two stages: the optimal arm is abandoned
at the horizon in (i), at the ends of the dyadic blocks of `[√T, T]` in (ii). The bound of the class
at the round `t` is the hypothesis `hcl`, in the product form
`(Δ² / 2) (E N_a(t) - 1) ≤ log t + c log log t + B Δ^{-p}`.

* `half_sq_mul_count_le`: the paper's (`eq:1b-class`), the bound of the class for a gap at most `1`.
* `arm_two_budget_le`, `arm_one_budget_le`, `ghosts_budget_le`: this bound on the instances of the
  proof.
* `price_loss_arith`, `price_prob_arith`: the arithmetic of the assumptions of `lem:explosion`.
* `eventually_price_stage_one`: stage 1, the probability that the optimal arm is abandoned.
* `exists_explosion_gaussian`: `lem:explosion` on this segment.
* `eventually_price_stage_two`: stage 2, an event that costs the arm `2` at least `A L^{q + 2}`
  rounds, `q > p`, contradicts the bound of the class.
-/

@[expose] public section

open MeasureTheory Learning Bandits Set Filter

open ProbabilityTheory (gaussianReal)

namespace Incognita.P009

open StochasticBandits

variable {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {alg : Algorithm Unit α ℝ} {t : ℕ} {c p B : ℝ}

section Budget

variable (hcl : ∀ θ : α → ℝ, ∀ a, θ a < (⨆ k, θ k) → ((⨆ k, θ k) - θ a) ^ 2 / 2 *
  (∫ ω, (pullCount IT.action a t ω : ℝ)
    ∂(trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
      Real.log t + c * Real.log (Real.log t) + B * ((⨆ k, θ k) - θ a) ^ (-p))

include hcl

/-- (`eq:1b-class`) of [INC-P009, proof of Theorem `thm:price`, Step 0]: the bound of the class at a
sub-optimal arm of gap `g ≤ 1`. -/
lemma half_sq_mul_count_le {θ : α → ℝ} {a : α} {g : ℝ} (hg : (⨆ k, θ k) - θ a = g) (hg0 : 0 < g)
    (hg1 : g ≤ 1) :
    g ^ 2 / 2 * ∫ ω, (pullCount IT.action a t ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) ≤
        Real.log t + c * Real.log (Real.log t) + B * g ^ (-p) + 1 / 2 := by
  have h := hcl θ a (by linarith)
  rw [hg] at h
  have h1 : g ^ 2 ≤ 1 := pow_le_one₀ hg0.le hg1
  linarith

/-- The budget of the arm `2` on the instances `(0, -x)`, `x ≥ 1 / (2 e² L)`
[INC-P009, proof of Theorem `thm:price`, (`eq:1b-budget`)]. -/
lemma arm_two_budget_le (hp : 0 ≤ p) (hB : 0 ≤ B) {L x : ℝ} (hL : 0 < L)
    (hl : Real.log t + c * Real.log (Real.log t) ≤ L) {i₁ i₂ : α} (hi : i₁ ≠ i₂)
    (hx : 1 / (2 * Real.exp 2 * L) ≤ x) (hx1 : x ≤ 1) :
    x ^ 2 / 2 * ∫ ω, (pullCount IT.action i₂ t ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) fun k ↦
        if k = i₁ then 0 else if k = i₂ then 0 - x else 0 - 4 * 1))) ≤
      L + B * (2 * Real.exp 2) ^ p * L ^ p + 1 / 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h2 := half_sq_mul_count_le hcl
    (θ := fun k ↦ if k = i₁ then 0 else if k = i₂ then 0 - x else 0 - 4 * 1) (a := i₂) (g := x)
    (by rw [iSup_ite_ite_eq_max hi (by norm_num), max_eq_left (by linarith)]; simp [hi.symm])
    hx0 hx1
  have h3 : x ^ (-p) ≤ (2 * Real.exp 2) ^ p * L ^ p := by
    calc x ^ (-p) ≤ (1 / (2 * Real.exp 2 * L)) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hx (by linarith)
      _ = (2 * Real.exp 2) ^ p * L ^ p := by
          rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
            Real.mul_rpow (by positivity) hL.le]
  have := mul_le_mul_of_nonneg_left h3 hB
  linarith

/-- The bound of the class for the arm `1` of the instance `(0, δ')`, `δ' = 1 / (4 e² L²)`
[INC-P009, proof of Theorem `thm:price`, Step 4]. -/
lemma arm_one_budget_le {L : ℝ} (hL : 1 ≤ L)
    (hl : Real.log t + c * Real.log (Real.log t) ≤ L) {i₁ i₂ : α} (hi : i₁ ≠ i₂) :
    (1 / (4 * Real.exp 2 * L ^ 2)) ^ 2 / 2 * ∫ ω, (pullCount IT.action i₁ t ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) fun k ↦
        if k = i₁ then 0 else if k = i₂ then 0 + 1 / (4 * Real.exp 2 * L ^ 2) else 0 - 4 * 1))) ≤
      L + B * (4 * Real.exp 2) ^ p * L ^ (2 * p) + 1 / 2 := by
  have hL0 : 0 < L := by linarith
  have hδ0 : 0 < 1 / (4 * Real.exp 2 * L ^ 2) := by positivity
  have hδ1 : 1 / (4 * Real.exp 2 * L ^ 2) ≤ 1 := div_le_self zero_le_one (by
    nlinarith [Real.one_le_exp zero_le_two, one_le_pow₀ hL (n := 2)])
  have h5 := half_sq_mul_count_le hcl
    (θ := fun k ↦ if k = i₁ then 0 else if k = i₂ then 0 + 1 / (4 * Real.exp 2 * L ^ 2)
      else 0 - 4 * 1) (a := i₁) (g := 1 / (4 * Real.exp 2 * L ^ 2))
    (by rw [iSup_ite_ite_eq_max hi (by norm_num), max_eq_right (by linarith)]; simp) hδ0 hδ1
  have h6 : (1 / (4 * Real.exp 2 * L ^ 2)) ^ (-p) = (4 * Real.exp 2) ^ p * L ^ (2 * p) := by
    rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  rw [h6] at h5
  linarith

end Budget

/-- The ghosts of the instances `(0, z, -4, …, -4)` cost at most `K (1 + B)` at a gap `g ≤ 1 / L`,
when `log t + c log log t ≤ L` [INC-P009, proof of Theorem `thm:price`, "`K ≥ 3` arms"]. -/
lemma ghosts_budget_le {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {alg : Algorithm Unit α ℝ} (hp : 0 ≤ p) (hB : 0 ≤ B) {L g : ℝ}
    (hL1 : 1 ≤ L) (hg0 : 0 ≤ g) (hgL : g ≤ 1 / L)
    (hcl : ∀ θ : α → ℝ, ∀ a, θ a < (⨆ k, θ k) → ((⨆ k, θ k) - θ a) ^ 2 / 2 *
      (∫ ω, (pullCount IT.action a t ω : ℝ)
        ∂(trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
          Real.log t + c * Real.log (Real.log t) + B * ((⨆ k, θ k) - θ a) ^ (-p))
    (hL : Real.log t + c * Real.log (Real.log t) ≤ L) {i₁ i₂ : α} (hi : i₁ ≠ i₂) (z : ℝ) :
    g ^ 2 / 2 * ∫ ω, ∑ j with j ≠ i₁ ∧ j ≠ i₂, (pullCount IT.action j t ω : ℝ)
      ∂(trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) fun k ↦
        if k = i₁ then 0 else if k = i₂ then z else 0 - 4 * 1))) ≤ Fintype.card α * (1 + B) := by
  have hL0 : 0 < L := by linarith
  rw [integral_finsetSum _ fun j _ ↦ integrable_pullCount IT.measurable_action j t]
  have hj : ∀ j ∈ Finset.univ.filter (fun j : α ↦ j ≠ i₁ ∧ j ≠ i₂),
      ∫ ω, (pullCount IT.action j t ω : ℝ) ∂(trajMeasure alg (Environment.bandit
        (expFamilyBandit (gaussianReal 0 1) fun k ↦
          if k = i₁ then 0 else if k = i₂ then z else 0 - 4 * 1))) ≤ 1 + L + B := by
    intro j hj
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hj).2
    have h := hcl (fun k ↦ if k = i₁ then 0 else if k = i₂ then z else 0 - 4 * 1) j
    rw [iSup_ite_ite_eq_max hi (by norm_num)] at h
    simp only [h1, h2, ite_false] at h
    have hm : 0 ≤ max 0 z := le_max_left _ _
    have h3 := h (by linarith)
    have hg : 3 ≤ max 0 z - (0 - 4 * 1) := by linarith
    generalize max 0 z - (0 - 4 * 1) = g at h3 hg
    have h4 : B * g ^ (-p) ≤ B :=
      mul_le_of_le_one_right hB (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
    by_contra! h5
    have h6 : 1 ≤ g ^ 2 / 2 := by nlinarith
    have h7 := mul_le_mul_of_nonneg_right h6
      (sub_nonneg.2 (le_trans (by linarith : (1 : ℝ) ≤ 1 + L + B) h5.le))
    have h8 := h7.trans h3
    rw [one_mul] at h8
    linarith
  have h1 := (Finset.sum_le_card_nsmul _ _ _ hj).trans (nsmul_le_nsmul_left (by linarith)
    (Finset.card_le_univ _))
  rw [nsmul_eq_mul] at h1
  have h2 : g ^ 2 / 2 ≤ (1 / L) ^ 2 / 2 := by gcongr
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
    ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_)
  rw [show (1 / L) ^ 2 / 2 * (Fintype.card α * (1 + L + B)) =
    Fintype.card α * ((1 + L + B) / (2 * L ^ 2)) by field_simp]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hB (by nlinarith : 0 ≤ 2 * L ^ 2 - 1)]

/-- [INC-P009, proof of Theorem `thm:price`, Steps 1 and 2] The arithmetic of the loss of the arm
`2`: `S` and `S'` are its rounds on an event and off it, `G` those of the ghosts. -/
lemma price_loss_arith {A q L x S S' G D k m : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hx : 1 / (2 * Real.exp 2 * L) ≤ x) (hE : A * L ^ (q + 2) ≤ S + G)
    (h2 : x ^ 2 / 2 * (S + S') ≤ L + D + 1 / 2) (hG : x ^ 2 / 2 * G ≤ k)
    (hloss : D + m + (1 / 2 + k) ≤ A / (8 * Real.exp 4) * L ^ q) :
    x ^ 2 / 2 * S' ≤ L - m := by
  have h4 : Real.exp 4 = Real.exp 2 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have h3 := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ x ^ 2 / 2)
  have h8 : A / (8 * Real.exp 4) * L ^ q ≤ x ^ 2 / 2 * (A * L ^ (q + 2)) := by
    calc A / (8 * Real.exp 4) * L ^ q
        = (1 / (2 * Real.exp 2 * L)) ^ 2 / 2 * (A * L ^ (q + 2)) := by
          rw [Real.rpow_add hL, h4, Real.rpow_two]; field_simp; norm_num
      _ ≤ _ := by gcongr
  linarith

/-- [INC-P009, proof of Theorem `thm:price`, Step 3] The condition (X2) of `lem:explosion`: `P` is
the probability of an event, `s = √T`. -/
lemma price_prob_arith {n s I P N G D k : ℝ} (hn : 0 ≤ n) (hs : 0 < s) (hI : 0 ≤ I) (hP : 0 ≤ P)
    (hE : s / 4 * P ≤ N + G) (h2 : I * N ≤ D) (hG : I * G ≤ k) (hT : 4 * (n + 1) * (D + k) ≤ s) :
    I * (⌊n⌋₊ + 1) * P ≤ 1 := by
  have h3 := (mul_le_mul_of_nonneg_left hE hI).trans_eq (mul_add _ _ _)
  have h9 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add h2 hG))
    (by positivity : 0 ≤ 4 * (n + 1))
  have h10 : I * (n + 1) * P ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ hs
    linarith
  refine le_trans ?_ h10
  gcongr
  exact Nat.floor_le hn

/-- **Stage 1** [INC-P009, proof of Theorem `thm:price`, Step 1]: for `L = log T` large, at every
round `t` with `log t ∈ [L / 2, L]` where the class bound holds, the optimal arm `1` of the
instances `(0, -x)`, `x ≍ 1 / L`, is pulled at most `n₁ = 4 e⁴ L²` times with probability at least
`a L^{-c + 1/2} / t`. -/
lemma eventually_price_stage_one (hc : c < 0) (hp : 0 ≤ p) (hB : 0 ≤ B) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℝ in atTop, ∀ t : ℕ, Real.log t ∈ Icc (L / 2) L →
      ∀ alg : Algorithm Unit α ℝ,
      (∀ θ : α → ℝ, ∀ a, θ a < (⨆ k, θ k) → ((⨆ k, θ k) - θ a) ^ 2 / 2 *
        (∫ ω, (pullCount IT.action a t ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
            Real.log t + c * Real.log (Real.log t) + B * ((⨆ k, θ k) - θ a) ^ (-p)) →
      ∀ i₁ i₂ : α, i₁ ≠ i₂ →
      ∀ x ∈ Icc (1 / (2 * Real.exp 2 * L)) (1 / (2 * Real.exp 1 * L)),
        a * L ^ (-c + 1 / 2) ≤ t * (trajMeasure alg (Environment.bandit
          (expFamilyBandit (gaussianReal 0 1) fun k ↦
            if k = i₁ then 0 else if k = i₂ then 0 - x else 0 - 4 * 1))).real
          {ω | (pullCount IT.action i₁ t ω : ℝ) ≤ 4 * Real.exp 4 * L ^ 2 / (1 * 1 ^ 2)} := by
  obtain ⟨⟨_, _, h𝔪, hA⟩, h1, hseg, hvm, hvp⟩ := gaussian_segment_hyps
  obtain ⟨cE, hcE⟩ : ∃ cE, 0.0526 * Real.exp (-10.98 - 4.2 * (1 : ℝ)) /
    ((1 : ℝ) * (1 + 2 * 1) ^ (1.1 : ℝ)) = cE := ⟨_, rfl⟩
  have hcE0 : 0 < cE := by rw [← hcE]; positivity
  obtain ⟨b, hb⟩ : ∃ b, B * Real.exp (2 * p) + 1 / 2 = b := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [← hb]; positivity
  refine ⟨cE / 2 * (1 / 2 * (Real.exp (-b) * (1 / 2) ^ (-c))), by positivity, ?_⟩
  filter_upwards [eventually_stage_conditions one_pos one_pos one_pos le_rfl
      (sInf {y₀ : ℝ | 4 * 1 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y → 2 * √y ≤ Real.exp (y / (8 * 1))}),
    eventually_ge_atTop 96, eventually_budget_mem_Icc hc hb0.le]
    with L ⟨⟨hC0, hlr, hn₁⟩, ⟨hJn, hC1⟩, _⟩ hL hbud t ht alg hcl i₁ i₂ hi x hx
  have hL0 : 0 < L := by linarith
  -- the cost `β` of the arm `1` on the alternatives is in `[L / 4, L]`
  obtain ⟨⟨hβ1, hβ2⟩, h6⟩ := hbud t ht
  obtain ⟨β, hβ⟩ : ∃ β, Real.log t + c * Real.log (Real.log t) + b = β := ⟨_, rfl⟩
  rw [hβ] at hβ1 hβ2 h6
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
  have hE1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hx1 : x ≤ 1 := hx.2.trans (div_le_self zero_le_one (by nlinarith))
  have hu : Real.exp (-2) ≤ 2 * x * L := by
    have := mul_le_mul_of_nonneg_right hx.1 (by positivity : 0 ≤ 2 * L)
    calc Real.exp (-2) = 1 / (2 * Real.exp 2 * L) * (2 * L) := by
          rw [Real.exp_neg]; field_simp
      _ ≤ 2 * x * L := by linarith
  have hprob := stage_one_prob h𝔪 h1 hvm hvp (subset_univ _ |>.trans hA.subset_interior)
    (i₁ := i₁) (i₂ := i₂) alg t (div_one 1) hx hC0 hlr hn₁ hJn hC1 hβ1 hβ2 fun u hu' ↦ by
      intro ν _
      have hu0 : 0 < u := (Real.exp_pos _).trans_le (hu.trans hu'.1)
      have h4 := half_sq_mul_count_le hcl
        (θ := fun k ↦ if k = i₁ then 0 - x - u else if k = i₂ then 0 - x else 0 - 4 * 1)
        (a := i₁) (g := u) (by
          rw [iSup_ite_ite_eq_max hi (by linarith [hu'.2]), max_eq_right (by linarith)]
          simp) hu0 hu'.2
      have h5 : u ^ (-p) ≤ Real.exp (2 * p) := by
        calc u ^ (-p) ≤ Real.exp (-2) ^ (-p) :=
              Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (hu.trans hu'.1) (by linarith)
          _ = Real.exp (2 * p) := by rw [← Real.exp_mul]; ring_nf
      rw [toReal_klDiv_expFamily_gaussian, show 0 - x - u - (0 - x) = -u by ring, neg_sq]
      refine h4.trans ?_
      have := mul_le_mul_of_nonneg_left h5 hB
      linarith
  rw [hcE] at hprob
  calc _ = cE / 2 * (1 / 2 * (Real.exp (-b) * (1 / 2) ^ (-c)) * L ^ (-c + 1 / 2)) := by ring
    _ ≤ cE / 2 * (t * (√β * Real.exp (-β))) := by gcongr
    _ = t * (cE / 2 * √β * Real.exp (-β)) := by ring
    _ ≤ _ := by gcongr

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- `lem:explosion` on the Gaussian segment `[-4, 1]`, with one event `E` for all the instances
`(0, -x)`: `cX` is its constant `c_X` and `ℓ` its threshold `ℓ_r`, at `r = 1`. -/
lemma exists_explosion_gaussian :
    ∃ cX ℓ : ℝ, 0 < cX ∧ ∀ T : ℕ, 3 ≤ T → ∀ L : ℝ, Real.log T = L → ∀ alg : Algorithm Unit α ℝ,
      ∀ i₁ i₂ : α, i₁ ≠ i₂ → ∀ lam ≤ L - 1, ∀ E : Set (ℕ → Round Unit α ℝ), MeasurableSet E →
      ℓ ≤ L / 2 → 1 ≤ 4 * Real.exp 4 * L ^ 2 / (1 * 1 ^ 2) →
      16 * Real.exp 4 * L ^ 4 / (1 * 1 ^ 2) + 1 ≤ T / 2 →
      (∀ x ∈ Icc (1 / (2 * Real.exp 2 * L)) (1 / (2 * Real.exp 1 * L)),
        let P := trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) fun k ↦
          if k = i₁ then 0 else if k = i₂ then 0 - x else 0 - 4 * 1))
        x ^ 2 / 2 * ∫ ω in Eᶜ, (pullCount IT.action i₂ T ω : ℝ) ∂P ≤ lam ∧
          x ^ 2 / 2 * (⌊16 * Real.exp 4 * L ^ 4 / (1 * 1 ^ 2)⌋₊ + 1) * P.real E ≤ 1) →
      let P := trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) fun k ↦
        if k = i₁ then 0 else if k = i₂ then 0 + 1 / (4 * Real.exp 2 * L ^ 2) else 0 - 4 * 1))
      cX / (16 * Real.exp 4 *
          ((⌊Real.logb 2 (16 * Real.exp 4 * L ^ 4 / (1 * 1 ^ 2))⌋₊ : ℝ) + 1) ^ 4) *
          L ^ (-7 / 2 : ℝ) * min (T * Real.exp (-lam - 1)) √(T : ℝ) ≤
        (1 / (4 * Real.exp 2 * L ^ 2)) ^ 2 / 2 * ∫ ω, (pullCount IT.action i₁ T ω : ℝ) ∂P +
          (1 / (4 * Real.exp 2 * L ^ 2)) ^ 2 / 2 *
            ∫ ω, ∑ j with j ≠ i₁ ∧ j ≠ i₂, (pullCount IT.action j T ω : ℝ) ∂P := by
  obtain ⟨⟨_, _, h𝔪, hAs⟩, h1, hseg, hvm, hvp⟩ := gaussian_segment_hyps
  refine ⟨(1 : ℝ) * 1 ^ 2 * (3 * Real.exp (-3.5) / (4 * 2.4 * √(2 * Real.pi)) *
    Real.exp (-(5 * (1 / 1 : ℝ))) / √(1 / 1 : ℝ)) / (64 * √2 * Real.exp 4),
    sInf {y₀ : ℝ | 4 * (1 / 1) ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y → 2 * √y ≤ Real.exp (y / (8 * (1 / 1)))},
    by positivity, ?_⟩
  rintro T hT L rfl alg i₁ i₂ hi lam hlam E hEm hℓ hn₁ hn₂ hE
  have : Nontrivial α := ⟨i₁, i₂, hi⟩
  have h := explosion _ h𝔪 hAs h1 hseg hvm hvp hi hT alg hlam (fun _ ↦ E) hℓ hn₁ hn₂
    (fun _ _ ↦ hEm)
    (fun x hx _ ↦ by
      beta_reduce
      rw [toReal_klDiv_expFamily_gaussian, show (0 - x - 0) ^ 2 = x ^ 2 by ring]
      exact (hE x hx).1)
    (fun x hx _ ↦ by
      beta_reduce
      rw [toReal_klDiv_expFamily_gaussian, show (0 - x - 0) ^ 2 = x ^ 2 by ring]
      exact (hE x hx).2)
  beta_reduce at h
  rw [toReal_klDiv_expFamily_gaussian, show (0 - (0 + 1 / (4 * Real.exp 2 * Real.log T ^ 2))) ^ 2 =
    (1 / (4 * Real.exp 2 * Real.log T ^ 2)) ^ 2 by ring] at h
  exact sub_le_iff_le_add.1 h

/-- **Stage 2** [INC-P009, proof of Theorem `thm:price`, Steps 2 to 4]: for `L = log T` large, if
the class bound holds at the horizon `T`, there is no event `E` that costs the arm `2` and the
ghosts at least `A L^{q + 2}` rounds, `q > p`, on every instance `(0, -x)`, `x ≍ 1 / L`, with a
probability `P(E) ≤ 4 (E N₂ + ghosts) / √T`: the loss `A L^q / (8 e⁴)` of the arm `2` exceeds the
constant `B x^{-p}` of the class, and `lem:explosion` contradicts the class at the gap
`1 / (4 e² L²)`. -/
lemma eventually_price_stage_two {c p B A q : ℝ} (hc : c < 0) (hp : 0 ≤ p) (hB : 0 ≤ B)
    (hA : 0 < A) (hq : p < q) :
    ∀ᶠ L : ℝ in atTop, ∀ T : ℕ, Real.log T = L → ∀ alg : Algorithm Unit α ℝ,
      (∀ θ : α → ℝ, ∀ a, θ a < (⨆ k, θ k) → ((⨆ k, θ k) - θ a) ^ 2 / 2 *
        (∫ ω, (pullCount IT.action a T ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
            Real.log T + c * Real.log (Real.log T) + B * ((⨆ k, θ k) - θ a) ^ (-p)) →
      ∀ i₁ i₂ : α, i₁ ≠ i₂ → ∀ E : Set (ℕ → Round Unit α ℝ), MeasurableSet E →
      ¬ ∀ x ∈ Icc (1 / (2 * Real.exp 2 * L)) (1 / (2 * Real.exp 1 * L)),
        let P := trajMeasure alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) fun k ↦
          if k = i₁ then 0 else if k = i₂ then 0 - x else 0 - 4 * 1))
        let G : (ℕ → Round Unit α ℝ) → ℝ :=
          fun ω ↦ ∑ j with j ≠ i₁ ∧ j ≠ i₂, (pullCount IT.action j T ω : ℝ)
        A * L ^ (q + 2) ≤ ∫ ω in E, (pullCount IT.action i₂ T ω : ℝ) ∂P + ∫ ω, G ω ∂P ∧
          √(T : ℝ) / 4 * P.real E ≤ ∫ ω, (pullCount IT.action i₂ T ω : ℝ) ∂P + ∫ ω, G ω ∂P := by
  obtain ⟨cX, ℓ, hcX0, hexpl⟩ := exists_explosion_gaussian (α := α)
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * p + 8)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, Fintype.card α * (1 + B) = k := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := hk ▸ by positivity
  have hE1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hE2 : 1 ≤ Real.exp 2 := Real.one_le_exp zero_le_two
  filter_upwards [eventually_ge_atTop 96,
    eventually_stage_conditions one_pos one_pos one_pos le_rfl ℓ,
    eventually_loss_ge (by linarith) hq (by positivity : 0 < A / (8 * Real.exp 4))
      (B * (2 * Real.exp 2) ^ p) M (1 / 2 + k),
    eventually_price_threshold_le (by positivity : 0 < 16 * Real.exp 4 / (1 * 1 ^ 2)) hp
      (B * (2 * Real.exp 2) ^ p) (1 / 2 + k),
    eventually_price_explosion_gt (by positivity : 0 < 16 * Real.exp 4 / (1 * 1 ^ 2)) hcX0 hp
      (B * (4 * Real.exp 2) ^ p) (1 / 2 + k) hM]
    with L hL ⟨⟨_, hlr, hn₁⟩, _⟩ hloss hn₂ hexp T hLT alg hcl i₁ i₂ hi E hEm hE
  have hL0 : 0 < L := by linarith
  have hT0 : (0 : ℝ) < T :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h ↦ by simp [h] at hLT; linarith)
  have hTexp : Real.exp L = T := by rw [← hLT, Real.exp_log hT0]
  have hT3 : 3 ≤ T := by
    have h1 := Real.add_one_le_exp L
    rw [hTexp] at h1
    exact_mod_cast (by linarith : (3 : ℝ) ≤ T)
  have hTT : √(T : ℝ) ≤ T := Real.sqrt_le_self_iff.2 (.inr (by exact_mod_cast (by omega : 1 ≤ T)))
  have hll1 : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; linarith [Real.exp_one_lt_d9]
  have hl : Real.log T + c * Real.log (Real.log T) ≤ L := by rw [hLT]; nlinarith
  rw [show 16 * Real.exp 4 / (1 * 1 ^ 2) * L ^ 4 = 16 * Real.exp 4 * L ^ 4 / (1 * 1 ^ 2) by ring]
    at hn₂ hexp
  rw [Real.exp_half, hTexp] at hn₂
  rw [hTexp] at hexp
  have hn₂0 : 0 ≤ 16 * Real.exp 4 * L ^ 4 / (1 * 1 ^ 2) := by positivity
  have hn₂T : 16 * Real.exp 4 * L ^ 4 / (1 * 1 ^ 2) + 1 ≤ T / 2 := by
    have : 0 ≤ B * (2 * Real.exp 2) ^ p * L ^ p := by positivity
    nlinarith
  -- the explosion with the budget `L - M log L`
  have h2 := hexpl T hT3 L hLT alg i₁ i₂ hi (L - M * Real.log L) (by nlinarith) E hEm
    (hlr.trans (by linarith)) (le_trans (by linarith) hn₁) hn₂T fun x hx ↦ by
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
      have hxL : x ≤ 1 / L := hx.2.trans (one_div_le_one_div_of_le hL0 (by nlinarith))
      have hx1 : x ≤ 1 := hxL.trans (div_le_self zero_le_one (by linarith))
      have h6 := arm_two_budget_le hcl hp hB hL0 hl hi hx.1 hx1
      have h7 := ghosts_budget_le hp hB (by linarith) hx0.le hxL hcl hl hi (0 - x)
      rw [hk] at h7
      refine ⟨?_, price_prob_arith hn₂0 (Real.sqrt_pos.2 hT0) (by positivity) measureReal_nonneg
        (hE x hx).2 h6 h7 (by linarith)⟩
      rw [← integral_add_compl hEm (integrable_pullCount IT.measurable_action i₂ T)] at h6
      exact price_loss_arith hA hL0 hx.1 (hE x hx).1 h6 h7 hloss
  -- the contradiction on the instance of gap `1 / (4 e² L²)`
  have h3 := ghosts_budget_le hp hB (by linarith) (by positivity)
    (one_div_le_one_div_of_le hL0 (by nlinarith : L ≤ 4 * Real.exp 2 * L ^ 2)) hcl hl hi
    (0 + 1 / (4 * Real.exp 2 * L ^ 2))
  have h5 := arm_one_budget_le hcl (by linarith) hl hi
  have h7 : (T : ℝ) * Real.exp (-(L - M * Real.log L) - 1) = Real.exp (-1) * L ^ M := by
    rw [← hTexp, ← Real.exp_add, show L + (-(L - M * Real.log L) - 1) = -1 + M * Real.log L by ring,
      Real.exp_add, Real.exp_natCast_mul, Real.exp_log hL0]
  rw [h7] at h2
  rw [hk] at h3
  linarith

/-- The bound of a class `𝒞_{T₀}(c, p, B)` in product form, with `Δ = θ⋆ - θ_a`. -/
lemma half_sq_mul_le_of_polyConst {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {θ : α → ℝ} {a : α} (ha : θ a < ⨆ k, θ k) {l p B N : ℝ}
    (h : N ≤ (l + B * gap (expFamilyBandit (gaussianReal 0 1) θ) a ^ (-p)) /
      (expFamilyKinf (gaussianReal 0 1) θ a).toReal + 1) :
    ((⨆ k, θ k) - θ a) ^ 2 / 2 * (N - 1) ≤ l + B * ((⨆ k, θ k) - θ a) ^ (-p) := by
  have h0 : 0 < (⨆ k, θ k) - θ a := by linarith
  rwa [gap_expFamilyBandit_gaussian, expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity),
    ← sub_le_iff_le_add, le_div_iff₀' (by positivity)] at h

end Incognita.P009

/-- [INC-P009, Theorem `thm:price`(i)] Proof of the frozen statement
`Incognita.Statements.P009.polyConstClass_eq_empty`: the optimal arm of the instances `(0, -x)`,
`x ≍ 1 / log T`, is abandoned at the horizon `T` with probability `≳ (log T)^{-c + 1/2} / T`, which
costs the arm `2` more than its constant `B x^{-p}`. -/
theorem Incognita.P009.polyConstClass_eq_empty :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ p : ℝ, 0 ≤ p → ∀ c : ℝ, c < -3 / 2 - p →
      ∀ B : ℝ, 0 ≤ B → ∀ T₀ : ℕ, 3 ≤ T₀ →
        Incognita.StochasticBandits.polyConstClass (α := α) T₀ c p B = ∅ := by
  intro α _ _ _ _ _ p hp c hc B hB T₀ _
  obtain ⟨_⟩ := nonempty_fintype α
  obtain ⟨i₁, i₂, hi⟩ := exists_pair_ne α
  refine eq_empty_of_forall_notMem fun π hπ ↦ ?_
  obtain ⟨a, ha, h1⟩ := eventually_price_stage_one (α := α) (by linarith : c < 0) hp hB
  have h2 := eventually_price_stage_two (α := α) (by linarith : c < 0) hp hB (half_pos ha)
    (by linarith : p < -c - 3 / 2)
  have h3 := eventually_mul_pow_add_one_le_exp one_half_pos (16 * Real.exp 4) 2
  obtain ⟨T, ⟨⟨h1, h2⟩, h3, hL⟩, hT⟩ := (((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually ((h1.and h2).and (h3.and
      (eventually_ge_atTop 1)))).and (eventually_ge_atTop T₀)).exists
  simp only [Function.comp_apply] at h1 h2 h3 hL
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hTT : √(T : ℝ) ≤ T := Real.sqrt_le_self_iff.2 (.inr (by exact_mod_cast (by omega : 1 ≤ T)))
  have hcl := fun θ a (ha : θ a < ⨆ k, θ k) ↦ half_sq_mul_le_of_polyConst ha (hπ T hT θ a ha)
  rw [one_div_mul_eq_div, Real.exp_half, Real.exp_log hT0] at h3
  have hn₁ : 4 * Real.exp 4 * Real.log T ^ 2 / (1 * 1 ^ 2) ≤ √(T : ℝ) / 4 := by
    rw [one_pow, mul_one, div_one]; linarith [Real.exp_pos 4]
  refine h2 T rfl (π T) hcl i₁ i₂ hi _ (measurableSet_pullCount_le_real i₁ T
    (4 * Real.exp 4 * Real.log T ^ 2 / (1 * 1 ^ 2))) fun x hx ↦ ?_
  have h4 := h1 T ⟨by linarith, le_rfl⟩ (π T) hcl i₁ i₂ hi x hx
  have h5 := half_mul_prob_le hi (π T) (StochasticBandits.expFamilyBandit (gaussianReal 0 1)
    fun k ↦ if k = i₁ then 0 else if k = i₂ then 0 - x else 0 - 4 * 1) (t := T)
    (hn₁.trans (by linarith))
  refine ⟨?_, (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg).trans (h5.trans
    (add_le_add_left (setIntegral_le_integral (integrable_pullCount IT.measurable_action i₂ T)
      (.of_forall fun ω ↦ Nat.cast_nonneg _)) _))⟩
  rw [show -c - 3 / 2 + 2 = -c + 1 / 2 by ring]
  linarith

/-- [INC-P009, Theorem `thm:price`(ii)] Proof of the frozen statement
`Incognita.Statements.P009.polyConstClassAnytime_eq_empty`: the optimal arm of the instances
`(0, -x)` is abandoned at the end of each dyadic block of `[√T, T]`; the costs of the blocks add
up, which gains a factor `log T` on part (i). -/
theorem Incognita.P009.polyConstClassAnytime_eq_empty :
    ∀ (α : Type*) [Finite α] [Nontrivial α] [DecidableEq α] [MeasurableSpace α]
      [MeasurableSingletonClass α], ∀ p : ℝ, 0 ≤ p → ∀ c : ℝ, c < -1 / 2 - p →
      ∀ B : ℝ, 0 ≤ B → ∀ T₀ : ℕ, 3 ≤ T₀ →
        Incognita.StochasticBandits.polyConstClassAnytime (α := α) T₀ c p B = ∅ := by
  intro α _ _ _ _ _ p hp c hc B hB T₀ _
  obtain ⟨_⟩ := nonempty_fintype α
  obtain ⟨i₁, i₂, hi⟩ := exists_pair_ne α
  refine eq_empty_of_forall_notMem fun alg halg ↦ ?_
  obtain ⟨a, ha, h1⟩ := eventually_price_stage_one (α := α) (by linarith : c < 0) hp hB
  have h2 := eventually_price_stage_two (α := α) (by linarith : c < 0) hp hB
    (by positivity : 0 < a / 8) (by linarith : p < -c - 1 / 2)
  have h3 := eventually_mul_pow_add_one_le_exp one_half_pos (16 * Real.exp 4) 2
  obtain ⟨T, ⟨⟨h1, h2⟩, h3, hL⟩, hT⟩ := (((Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually ((h1.and h2).and (h3.and
      (eventually_ge_atTop 96)))).and (eventually_ge_atTop (T₀ ^ 2))).exists
  simp only [Function.comp_apply] at h1 h2 h3 hL
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by nlinarith : 0 < T)
  have hsT : (T₀ : ℝ) ≤ √(T : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hT)
  have hTT : √(T : ℝ) ≤ T :=
    Real.sqrt_le_self_iff.2 (.inr (by exact_mod_cast (by nlinarith : 1 ≤ T)))
  have hcl := fun (t : ℕ) (ht : √(T : ℝ) ≤ t) θ a (ha : θ a < ⨆ k, θ k) ↦
    half_sq_mul_le_of_polyConst ha (halg t (by exact_mod_cast hsT.trans ht) θ a ha)
  rw [one_div_mul_eq_div, Real.exp_half, Real.exp_log hT0] at h3
  have hn₁ : 4 * Real.exp 4 * Real.log T ^ 2 / (1 * 1 ^ 2) ≤ √(T : ℝ) / 4 := by
    rw [one_pow, mul_one, div_one]; linarith [Real.exp_pos 4]
  obtain ⟨E, hEm, hE⟩ := exists_blocks_event hi alg hL hn₁
  have hL0 : 0 < Real.log T := by linarith
  refine h2 T rfl alg (hcl T hTT) i₁ i₂ hi E hEm fun x hx ↦ ?_
  have h4 := hE (StochasticBandits.expFamilyBandit (gaussianReal 0 1)
    fun k ↦ if k = i₁ then 0 else if k = i₂ then 0 - x else 0 - 4 * 1)
    (a * Real.log T ^ (-c + 1 / 2)) (by positivity) fun t ht htT ↦
      h1 t ⟨half_log_le_log (by exact_mod_cast hT0) ht, Real.log_le_log
        ((Real.sqrt_pos.2 hT0).trans_le ht) (by exact_mod_cast htT)⟩ alg (hcl t ht) i₁ i₂ hi x hx
  refine ⟨le_trans (le_of_eq ?_) h4.1, h4.2⟩
  rw [show -c - 1 / 2 + 2 = -c + 1 / 2 + 1 by ring, Real.rpow_add_one hL0.ne']
  ring
