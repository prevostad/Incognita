/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P004.KeyExplicitTools

/-! # P004, Proposition `prop:key`: the explicit bound (`eq:gammabound`)

* `devWeight_le_split_explicit`: the pointwise split of Steps 2–4 of the proof of
  [INC-P004, Proposition `prop:key`] with the paper's events. Write `Z_l = x_l - μ`,
  `Y_l = (μ - x_l)⁺`, the big jumps `B_s = {l < s : Y_l > βs}`, `K_s = |B_s|` and the good part
  `G_s = ∑_{l < s, l ∉ B_s} Z_l`. Then
  `w_s ≤ A_s 1{K_s ≥ k₀} + A_s 1{G_s < sδ/2}`
  `  + ∑_{2 ≤ k < k₀} ∑_{|B| = k} s ∏_{l ∈ B} (C₁/s) Y_l 1{Y_l > βs}`
  `  + (2/δ) ∑_{l ≥ 0} Y_l 1{Y_l > β(l+1)}`, with `A_s = s e ∑_{k ≤ 2s} ∏_{l<s} (1 - λ_k Z_l)` the
  grid bound ([INC-P004, Lemma `lem:grid`]): the first two terms cover the paper's `E1_s` and
  `E2_s`, the third `E3_s` and the last `E4_s` ([INC-P004, Lemma `lem:goodpart`]); on `E5_s`,
  `w_s = 0`.
* `Incognita.P004.gamma_le_bound` ([INC-P004, Proposition `prop:key`, `eq:gammabound`]).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset

open scoped ENNReal

namespace Incognita.P004

open Incognita.StochasticBandits

/-- **The pointwise split with the paper's events** [INC-P004, proof of Proposition `prop:key`,
Steps 2–4]; see the module docstring. With `k` big jumps, `2 ≤ k < k₀` and a large good part,
each `Y_l > βs` gives `max {1, 2k Y_l/(sδ)} ≤ (1/β + 2k₀/δ) Y_l/s ≤ C₁ Y_l/s`; with one big jump
`l⋆` and `w_s > 0`, `Y_{l⋆} ≥ G_s ≥ sδ/2`, so `w_s ≤ s · 2Y_{l⋆}/(sδ) = 2Y_{l⋆}/δ`, and
`β(l⋆ + 1) ≤ βs < Y_{l⋆}`. -/
lemma devWeight_le_split_explicit {μ δ β C₁ : ℝ} {k₀ : ℕ} (hμ : μ < 1) (hδ : 0 < δ)
    (hβ : 0 < β) (hC₁ : 1 / β + 2 * k₀ / δ ≤ C₁) {s : ℕ} (hs : 1 ≤ s) {x : ℕ → ℝ}
    (hx : ∀ l, x l ≤ 1) :
    devWeight μ s x ≤
      (if k₀ ≤ ((range s).filter fun l ↦ β * s < μ - x l).card then
          ENNReal.ofReal (s * Real.exp 1) * ∑ k ∈ range (2 * s + 1),
            ∏ l ∈ range s, ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (x l - μ))
        else 0) +
      (if ∑ l ∈ range s, (if β * s < μ - x l then 0 else x l - μ) < s * δ / 2 then
          ENNReal.ofReal (s * Real.exp 1) * ∑ k ∈ range (2 * s + 1),
            ∏ l ∈ range s, ENNReal.ofReal (1 - k / (2 * (1 - μ) * s) * (x l - μ))
        else 0) +
      ∑ k ∈ Ico 2 k₀, ∑ B ∈ powersetCard k (range s), ENNReal.ofReal s *
        ∏ l ∈ B, ENNReal.ofReal (C₁ / s * (if β * s < μ - x l then μ - x l else 0)) +
      ENNReal.ofReal (2 / δ) *
        ∑' l : ℕ, ENNReal.ofReal (if β * (l + 1) < μ - x l then μ - x l else 0) := by
  set c := 1 - μ with hcdef
  have hc : 0 < c := by linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  by_cases hmean : (∑ l ∈ range s, x l) / s ≤ μ
  swap
  · simp only [devWeight, hmean, ↓reduceIte]
    exact zero_le
  obtain ⟨hfin, hgr⟩ := kinf_empirical_dual hμ hs (x := x) fun l _ ↦ hx l
  obtain ⟨lam, hlam, hlamPr0⟩ := hgr.1
  simp only [devWeight, hmean, hfin, ↓reduceIte]
  rw [← hlamPr0]
  set Pr0 := ∏ l ∈ range s, (1 - lam * (x l - μ)) with hPr0
  set A := ENNReal.ofReal (s * Real.exp 1) * ∑ k ∈ range (2 * s + 1),
    ∏ l ∈ range s, ENNReal.ofReal (1 - k / (2 * c * s) * (x l - μ)) with hA
  -- the grid bound
  have hgridA : (s : ℝ≥0∞) * ENNReal.ofReal Pr0 ≤ A := by
    obtain ⟨k, hk, hgrid⟩ := grid_max_le hc hs (z := fun l : Fin s ↦ x l - μ)
      (fun l ↦ by linarith [hx l]) lam hlam
    rw [Fin.prod_univ_eq_prod_range (fun l ↦ 1 - lam * (x l - μ)),
      Fin.prod_univ_eq_prod_range (fun l ↦ 1 - k / (2 * c * s) * (x l - μ))] at hgrid
    have hnn : ∀ l, 0 ≤ 1 - k / (2 * c * s) * (x l - μ) := fun l ↦
      one_sub_mul_sub_nonneg (hx l) hμ (grid_mem_Icc hc hk)
    calc (s : ℝ≥0∞) * ENNReal.ofReal Pr0
        ≤ (s : ℝ≥0∞) * ENNReal.ofReal (Real.exp 1 *
            ∏ l ∈ range s, (1 - k / (2 * c * s) * (x l - μ))) := by gcongr
      _ = ENNReal.ofReal (s * Real.exp 1) *
            ∏ l ∈ range s, ENNReal.ofReal (1 - k / (2 * c * s) * (x l - μ)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_prod_of_nonneg fun l _ ↦ hnn l, ENNReal.ofReal_natCast]
          ring
      _ ≤ A := by
          rw [hA]
          gcongr
          exact single_le_sum (f := fun k : ℕ ↦ ∏ l ∈ range s,
            ENNReal.ofReal (1 - k / (2 * c * s) * (x l - μ))) (fun _ _ ↦ by positivity)
            (mem_range.2 (by omega))
  set p : ℕ → Prop := fun l ↦ β * s < μ - x l with hp
  set B := (range s).filter p with hB
  set k := B.card with hk
  set G := ∑ l ∈ range s, (if β * s < μ - x l then 0 else x l - μ) with hG
  -- many big jumps
  by_cases hK : k₀ ≤ k
  · simp only [hK, ↓reduceIte]
    rw [add_assoc, add_assoc]
    exact le_add_right hgridA
  simp only [hK, ↓reduceIte, zero_add]
  push Not at hK
  -- a small good part
  by_cases hGs : G < s * δ / 2
  · simp only [hGs, ↓reduceIte]
    rw [add_assoc]
    exact le_add_right hgridA
  simp only [hGs, ↓reduceIte, zero_add]
  replace hGs := not_lt.1 hGs
  -- the big jumps
  have hsplitS : ∑ l ∈ range s, (x l - μ) = ∑ l ∈ B, (x l - μ) + G := by
    rw [hB, sum_filter, hG, ← sum_add_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    by_cases h : β * s < μ - x l <;> simp [h]
  have hsum : ∑ l ∈ range s, (x l - μ) ≤ 0 := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [div_le_iff₀ hs0] at hmean
    linarith
  have hBne : B.Nonempty := by
    by_contra hBe
    rw [Finset.not_nonempty_iff_eq_empty] at hBe
    rw [hBe, sum_empty, zero_add] at hsplitS
    nlinarith
  have hk1 : 1 ≤ k := card_pos.2 hBne
  -- Lemma `lem:goodpart`
  have hgood := goodpart_prod_le hc hs (z := fun l : Fin s ↦ x l - μ)
    (fun l ↦ by linarith [hx l]) (B := (univ : Finset (Fin s)).filter fun l : Fin s ↦ p (l : ℕ))
    (by
      obtain ⟨l, hl⟩ := hBne
      rw [mem_filter, Finset.mem_range] at hl
      exact ⟨⟨l, hl.1⟩, mem_filter.2 ⟨mem_univ _, hl.2⟩⟩)
    (fun l hl ↦ by
      have := (mem_filter.1 hl).2
      simp only [hp] at this
      have : 0 ≤ β * s := by positivity
      linarith)
    (h := s * δ / 2) (by positivity)
    (by
      rw [compl_filter]
      rw [sum_filter_fin_eq (fun l ↦ ¬ p l) (fun l ↦ x l - μ), sum_filter]
      refine hGs.trans (le_of_eq ?_)
      refine sum_congr rfl fun l _ ↦ ?_
      by_cases h : β * s < μ - x l
      · have h' : p l := h
        simp [h, h']
      · have h' : ¬ p l := h
        simp [h, h'])
    lam hlam
  rw [Fin.prod_univ_eq_prod_range (fun l ↦ 1 - lam * (x l - μ)),
    prod_filter_fin_eq p (fun l ↦ max 1
      (((univ : Finset (Fin s)).filter fun l : Fin s ↦ p (l : ℕ)).card * |x l - μ| /
        (s * δ / 2)))] at hgood
  have hcard : ((univ : Finset (Fin s)).filter fun l : Fin s ↦ p (l : ℕ)).card = k := by
    rw [hk, hB, card_filter, card_filter,
      Fin.sum_univ_eq_sum_range (fun l ↦ if p l then 1 else 0)]
  rw [hcard, ← hB] at hgood
  have hYpos : ∀ l ∈ B, 0 < μ - x l := fun l hl ↦
    lt_trans (by positivity) (mem_filter.1 hl).2
  rcases (Nat.lt_or_ge 1 k) with hk2 | hk2
  · -- two to `k₀ - 1` big jumps: one term of the middle sum
    have hfac : ∀ l ∈ B, max 1 (k * |x l - μ| / (s * δ / 2)) ≤
        C₁ / s * (if β * s < μ - x l then μ - x l else 0) := by
      intro l hl
      have hpl : β * s < μ - x l := (mem_filter.1 hl).2
      have hy := hYpos l hl
      simp only [hpl, ↓reduceIte]
      rw [abs_of_neg (by linarith : x l - μ < 0), neg_sub]
      have hkk : (k : ℝ) ≤ k₀ := by exact_mod_cast hK.le
      have h1 : 1 ≤ (μ - x l) / (β * s) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h2 : k * (μ - x l) / (s * δ / 2) ≤ 2 * k₀ / δ * (μ - x l) / s := by
        rw [div_le_div_iff₀ (by positivity) hs0]
        have : (k : ℝ) * (μ - x l) * s * δ ≤ k₀ * (μ - x l) * s * δ := by gcongr
        field_simp
        nlinarith
      have h3 : (μ - x l) / (β * s) = 1 / β * (μ - x l) / s := by field_simp
      have h4 : C₁ / s * (μ - x l) = C₁ * (μ - x l) / s := by ring
      have h5 : (1 / β + 2 * k₀ / δ) * (μ - x l) / s ≤ C₁ * (μ - x l) / s := by
        gcongr
      have h6 : 1 / β * (μ - x l) / s + 2 * k₀ / δ * (μ - x l) / s =
          (1 / β + 2 * k₀ / δ) * (μ - x l) / s := by ring
      have hpos : 0 ≤ 2 * k₀ / δ * (μ - x l) / s := by positivity
      have hpos' : 0 ≤ 1 / β * (μ - x l) / s := by positivity
      refine max_le ?_ ?_ <;> rw [h4] <;> linarith
    have hPr0le : Pr0 ≤ ∏ l ∈ B, (C₁ / s * (if β * s < μ - x l then μ - x l else 0)) :=
      hgood.trans (Finset.prod_le_prod₀ (fun l _ ↦ zero_le_one.trans (le_max_left _ _)) hfac)
    have hnn : ∀ l ∈ B, 0 ≤ C₁ / s * (if β * s < μ - x l then μ - x l else 0) := fun l hl ↦
      zero_le_one.trans ((le_max_left _ _).trans (hfac l hl))
    have hsPr0 : (s : ℝ≥0∞) * ENNReal.ofReal Pr0 ≤ ENNReal.ofReal s *
        ∏ l ∈ B, ENNReal.ofReal (C₁ / s * (if β * s < μ - x l then μ - x l else 0)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg hnn, ENNReal.ofReal_natCast]
      gcongr
    refine le_add_right (hsPr0.trans ?_)
    refine le_trans ?_ (single_le_sum (f := fun k : ℕ ↦ ∑ B ∈ powersetCard k (range s),
      ENNReal.ofReal s * ∏ l ∈ B, ENNReal.ofReal (C₁ / s *
        (if β * s < μ - x l then μ - x l else 0))) (fun _ _ ↦ zero_le)
      (mem_Ico.2 ⟨hk2, hK⟩))
    exact single_le_sum (f := fun B : Finset ℕ ↦ ENNReal.ofReal s * ∏ l ∈ B, ENNReal.ofReal
      (C₁ / s * (if β * s < μ - x l then μ - x l else 0))) (fun _ _ ↦ zero_le)
      (mem_powersetCard.2 ⟨filter_subset _ _, rfl⟩)
  · -- one big jump `l⋆`: `Y_{l⋆} ≥ G_s ≥ sδ/2`, and `β (l⋆ + 1) ≤ β s < Y_{l⋆}`
    have hk1e : k = 1 := le_antisymm hk2 hk1
    obtain ⟨l₀, hl₀⟩ := card_eq_one.1 hk1e
    have hl₀B : l₀ ∈ B := by rw [hl₀]; exact mem_singleton_self l₀
    have hl₀s : l₀ < s := Finset.mem_range.1 (mem_filter.1 hl₀B).1
    have hpl : β * s < μ - x l₀ := (mem_filter.1 hl₀B).2
    have hpl' : β * (l₀ + 1) < μ - x l₀ := by
      have : (l₀ : ℝ) + 1 ≤ s := by exact_mod_cast hl₀s
      nlinarith
    have hYG : s * δ / 2 ≤ μ - x l₀ := by
      rw [hl₀, sum_singleton] at hsplitS
      linarith
    rw [hl₀, Finset.prod_singleton, hk1e, Nat.cast_one, one_mul,
      abs_of_neg (by linarith [hYpos l₀ hl₀B] : x l₀ - μ < 0), neg_sub,
      max_eq_right ((one_le_div (by positivity)).2 hYG)] at hgood
    refine le_add_left ?_
    calc (s : ℝ≥0∞) * ENNReal.ofReal Pr0
        ≤ (s : ℝ≥0∞) * ENNReal.ofReal ((μ - x l₀) / (s * δ / 2)) := by gcongr
      _ = ENNReal.ofReal (2 / δ) * ENNReal.ofReal (μ - x l₀) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hs0.le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
      _ ≤ _ := by
          gcongr
          refine le_trans (le_of_eq ?_) (le_tsum (fun l : ℕ ↦ ENNReal.ofReal
            (if β * (l + 1) < μ - x l then μ - x l else 0)) l₀)
          simp only [hpl', ↓reduceIte]

variable {P : Measure ℝ} {μ : ℝ}

/-- Under a second moment, `((μ - X)⁺)²` is integrable. -/
lemma integrable_max_sub_sq (hP : P ∈ semiBoundedMomentLaws 2) :
    Integrable (fun y ↦ max (μ - y) 0 ^ 2) P :=
  (integrable_sub_sq hP μ).mono' (by fun_prop) (ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases le_total (μ - y) 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (y - μ)]
    · rw [max_eq_left h]; nlinarith)

/-- **Step 3** [INC-P004, proof of Proposition `prop:key`], `(3)` of `eq:es`:
`∑_{l ≥ 0} E[Y 1{Y > β(l+1)}] ≤ w/β` for `Y = (μ - X)⁺` and `w = E Y²`
(`tsum_ofReal_ite_le_max` under the integral). -/
lemma tsum_lintegral_ite_le_max (h2 : Integrable (fun y ↦ max (μ - y) 0 ^ 2) P) {β : ℝ}
    (hβ : 0 < β) :
    ∑' l : ℕ, ∫⁻ y, ENNReal.ofReal (if β * (l + 1) < μ - y then μ - y else 0) ∂P ≤
      ENNReal.ofReal ((∫ y, max (μ - y) 0 ^ 2 ∂P) / β) := by
  rw [← lintegral_tsum (f := fun (l : ℕ) y ↦
    ENNReal.ofReal (if β * (l + 1) < μ - y then μ - y else 0)) fun l ↦
    (ENNReal.measurable_ofReal.comp (measurable_ite_sub _ μ)).aemeasurable]
  refine (lintegral_mono fun y ↦ tsum_ofReal_ite_le_max hβ (μ - y)).trans (le_of_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (h2.div_const β)
    (ae_of_all _ fun y ↦ by positivity), integral_div]

/-- **Step 4** [INC-P004, proof of Proposition `prop:key`]: the terms with `2 ≤ k < k₀` big jumps
sum to at most `C₂ w²/β²`. With `e_s = E[Y 1{Y > βs}]`, the `s`-th expectation is
`s ∑_{2 ≤ k < k₀} C(s, k) (C₁ e_s/s)^k ≤ C₂ s e_s²` (`lintegral_bigJumps_Ico_eq`,
`sum_choose_mul_pow_le_C₂`, with `e_s ≤ y₁`), then `s e_s ≤ w/β` and `∑_s e_s ≤ w/β`. -/
lemma tsum_lintegral_bigJumps_Ico_le (hP : P ∈ semiBoundedMomentLaws 2) {β C₁ C₂ y₁ : ℝ}
    {k₀ : ℕ} (hβ : 0 < β) (hC₁ : 0 ≤ C₁) (hk₀ : 3 ≤ k₀) (hy₁ : y₁ = ∫ y, max (μ - y) 0 ∂P)
    (hC₂ : C₂ = C₁ ^ 2 / 2 + ∑ k ∈ Finset.Ico 3 k₀, C₁ ^ k * y₁ ^ (k - 2) / k.factorial) :
    ∑' s : ℕ, ∫⁻ x, ∑ k ∈ Ico 2 k₀, ∑ B ∈ powersetCard k (range (s + 1)),
        ENNReal.ofReal ((s + 1 : ℕ) : ℝ) * ∏ l ∈ B, ENNReal.ofReal (C₁ / ((s + 1 : ℕ) : ℝ) *
          (if β * ((s + 1 : ℕ) : ℝ) < μ - x l then μ - x l else 0))
        ∂(Measure.infinitePi fun _ : ℕ ↦ P) ≤
      ENNReal.ofReal (C₂ * (∫ y, max (μ - y) 0 ^ 2 ∂P) ^ 2 / β ^ 2) := by
  have := hP.1.1
  set w := ∫ y, max (μ - y) 0 ^ 2 ∂P with hw
  have h2 := integrable_max_sub_sq hP (μ := μ)
  have hint1 : Integrable (fun y ↦ μ - y) P := (integrable_const μ).sub hP.1.2.2
  have h1 : Integrable (fun y ↦ max (μ - y) 0) P :=
    hint1.abs.mono' (by fun_prop) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
  have hw0 : 0 ≤ w := integral_nonneg fun y ↦ sq_nonneg _
  have hy0 : 0 ≤ y₁ := hy₁ ▸ integral_nonneg fun y ↦ le_max_right _ _
  have hC₂0 : 0 ≤ C₂ := by
    rw [hC₂]
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity)
  set a : ℕ → ℝ → ℝ := fun n y ↦ if β * n < μ - y then μ - y else 0 with ha
  have ham : ∀ n, Measurable (a n) := fun n ↦ measurable_ite_sub _ μ
  have ha0 : ∀ n y, 0 ≤ a n y := fun n y ↦ by
    simp only [ha]; split_ifs with h
    · exact le_trans (by positivity) h.le
    · exact le_rfl
  have hamax : ∀ n y, a n y ≤ max (μ - y) 0 := fun n y ↦ by
    simp only [ha]; split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have haint : ∀ n, Integrable (a n) P := fun n ↦
    h1.mono' (ham n).aestronglyMeasurable (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ha0 n y)]; exact hamax n y)
  set ε : ℕ → ℝ := fun n ↦ ∫ y, a n y ∂P with hε
  have hε0 : ∀ n, 0 ≤ ε n := fun n ↦ integral_nonneg (ha0 n)
  have hεl : ∀ n, ∫⁻ y, ENNReal.ofReal (a n y) ∂P = ENNReal.ofReal (ε n) := fun n ↦
    (ofReal_integral_eq_lintegral_ofReal (haint n) (ae_of_all _ (ha0 n))).symm
  have hεy : ∀ n, ε n ≤ y₁ := fun n ↦ hy₁ ▸ integral_mono (haint n) h1 (hamax n)
  have hεw : ∀ n : ℕ, 1 ≤ n → n * ε n ≤ w / β := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : ∀ y, a n y ≤ max (μ - y) 0 ^ 2 / (β * n) := fun y ↦ by
      simp only [ha]
      split_ifs with h
      · rw [le_div_iff₀ (by positivity)]
        have hpos : 0 < μ - y := lt_trans (by positivity) h
        rw [max_eq_left hpos.le]
        nlinarith [mul_lt_mul_of_pos_left h hpos]
      · positivity
    have := integral_mono (haint n) (h2.div_const (β * n)) hle
    rw [integral_div] at this
    calc n * ε n ≤ n * (w / (β * n)) := mul_le_mul_of_nonneg_left this hn0.le
      _ = w / β := by field_simp
  have hterm : ∀ s : ℕ, ∫⁻ x, ∑ k ∈ Ico 2 k₀, ∑ B ∈ powersetCard k (range (s + 1)),
      ENNReal.ofReal ((s + 1 : ℕ) : ℝ) * ∏ l ∈ B, ENNReal.ofReal (C₁ / ((s + 1 : ℕ) : ℝ) *
        a (s + 1) (x l)) ∂(Measure.infinitePi fun _ : ℕ ↦ P) ≤
      ENNReal.ofReal (C₂ * (w / β)) * ∫⁻ y, ENNReal.ofReal
        (if β * ((s : ℝ) + 1) < μ - y then μ - y else 0) ∂P := by
    intro s
    have hn1 : 1 ≤ s + 1 := Nat.le_add_left 1 s
    rw [lintegral_bigJumps_Ico_eq hC₁ (ham (s + 1)) (hε0 (s + 1)) (hεl (s + 1))]
    have hcast : ∫⁻ y, ENNReal.ofReal (if β * ((s : ℝ) + 1) < μ - y then μ - y else 0) ∂P =
        ENNReal.ofReal (ε (s + 1)) := by
      rw [← hεl (s + 1)]
      simp only [ha, Nat.cast_add, Nat.cast_one]
    rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((sum_choose_mul_pow_le_C₂ hn1 hk₀ hC₁ (hε0 _)
      (hεy _)).trans ?_)
    rw [← hC₂]
    have := hεw (s + 1) hn1
    calc C₂ * ((s + 1 : ℕ) : ℝ) * ε (s + 1) ^ 2 = C₂ * (((s + 1 : ℕ) : ℝ) * ε (s + 1)) *
          ε (s + 1) := by ring
      _ ≤ C₂ * (w / β) * ε (s + 1) := by gcongr; exact hε0 _
  refine (tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left]
  calc ENNReal.ofReal (C₂ * (w / β)) * ∑' s : ℕ, ∫⁻ y, ENNReal.ofReal
        (if β * ((s : ℝ) + 1) < μ - y then μ - y else 0) ∂P
      ≤ ENNReal.ofReal (C₂ * (w / β)) * ENNReal.ofReal (w / β) := by
        gcongr; exact tsum_lintegral_ite_le_max h2 hβ
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- [INC-P004, Proposition `prop:key`, explicit bound (`eq:gammabound`)] Let `P ∈ 𝒮_2`,
`μ < m(P)` and `γ ∈ (1, 2]` with `φ(γ) ≤ 1`; with the constants `δ, c, v, w, y₁, k₀, β, C₁, C₂,
s₁, s₃` of the paper,
`Γ(P, μ) ≤ 2w/(βδ) + C₂ w²/β² + e ∑_{1 ≤ s < s₁} s(2s + 1) + 6e s₁³ + e ∑_{1 ≤ s < s₃} s(2s + 1)`
`+ 6e s₃³`.

The supremum over `s` of `w_s` is at most the one-jump term plus the sum over `s` of the other
terms of `devWeight_le_split_explicit` (almost surely every sample is at most `1`). The one-jump
term has expectation at most `2w/(βδ)` (`tsum_lintegral_ite_le_max`), the terms with
`2 ≤ k < k₀` big jumps sum to at most `C₂ w²/β²` (`tsum_lintegral_bigJumps_Ico_le`), and the grid
terms on `{K_s ≥ k₀}` and `{G_s < sδ/2}` are bounded by `lintegral_indicator_gridSum_le_bound` and
summed by `tsum_bound_le`, with `ℙ(K_s ≥ k₀) ≤ (s₃/s)^{k₀}` (`measure_card_bigJumps_le`) and, for
`s ≥ s₁`, `ℙ(G_s < sδ/2) ≤ (s₁/s)^{k₀}` (Bennett, `measure_goodPart_lt_le_of_le`, with
`δ/(4β) ≥ k₀`); `k₀(1 - 1/γ) ≥ 4` by the choice of `k₀`. The hypothesis `γ ≤ 2` is not used
(`nolint unusedArguments`: the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem gamma_le_bound {P : MeasureTheory.Measure ℝ}
    (hP : P ∈ Incognita.StochasticBandits.semiBoundedMomentLaws 2)
    {μ : ℝ} (hμ : μ < ∫ x, id x ∂P) {γ : ℝ} (hγ1 : 1 < γ) (_hγ2 : γ ≤ 2)
    (hφ : ∫⁻ x, ENNReal.ofReal ((1 - x) / (1 - μ)) ^ γ ∂P ≤ 1)
    {δ c v w y₁ β C₁ C₂ s₁ s₃ : ℝ} {k₀ : ℕ}
    (hδ : δ = ∫ x, id x ∂P - μ) (hc : c = 1 - μ)
    (hv : v = ∫ x, (x - μ) ^ 2 ∂P) (hw : w = ∫ x, max (μ - x) 0 ^ 2 ∂P)
    (hy₁ : y₁ = ∫ x, max (μ - x) 0 ∂P)
    (hk₀ : k₀ = ⌈4 * γ / (γ - 1)⌉₊) (hβ : β = min 1 (δ / (4 * k₀)))
    (hC₁ : C₁ = 1 / β + 2 * k₀ / δ)
    (hC₂ : C₂ = C₁ ^ 2 / 2 + ∑ k ∈ Finset.Ico 3 k₀, C₁ ^ k * y₁ ^ (k - 2) / k.factorial)
    (hs₁ : s₁ = max (c / β) (2 * Real.exp 1 * v / (δ * β))) (hs₃ : s₃ = w / β ^ 2) :
    Incognita.StochasticBandits.devFunctional P μ ≤
      ENNReal.ofReal (2 * w / (β * δ) + C₂ * w ^ 2 / β ^ 2 +
        Real.exp 1 * ∑ s ∈ Finset.Ico 1 ⌈s₁⌉₊, (s : ℝ) * (2 * s + 1) +
        6 * Real.exp 1 * s₁ ^ 3 +
        Real.exp 1 * ∑ s ∈ Finset.Ico 1 ⌈s₃⌉₊, (s : ℝ) * (2 * s + 1) +
        6 * Real.exp 1 * s₃ ^ 3) := by
  have hS := hP.1
  have := hS.1
  set Q := Measure.infinitePi fun _ : ℕ ↦ P with hQ
  have hμ1 : μ < 1 := hμ.trans_le (integral_id_le_one hS)
  have hc0 : 0 < c := by rw [hc]; linarith
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  -- `k₀`, `β`, `C₁`
  have hγ0 : 0 < γ - 1 := by linarith
  have hk₀r : 4 * γ / (γ - 1) ≤ k₀ := hk₀ ▸ Nat.le_ceil _
  have hk₀4 : 4 ≤ (k₀ : ℝ) * (1 - 1 / γ) := by
    have h4 : 4 * γ / (γ - 1) * (1 - 1 / γ) = 4 := by field_simp
    have hθ : 0 ≤ 1 - 1 / γ := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hγ1.le
    rw [← h4]
    exact mul_le_mul_of_nonneg_right hk₀r hθ
  have hk₀3 : 3 ≤ k₀ := by
    have h3 : (3 : ℝ) < 4 * γ / (γ - 1) := by
      rw [lt_div_iff₀ hγ0]; linarith
    exact_mod_cast (h3.trans_le hk₀r).le
  have hk₀0 : (0 : ℝ) < k₀ := by exact_mod_cast (show 0 < k₀ by omega)
  have hβ0 : 0 < β := by rw [hβ]; exact lt_min one_pos (by positivity)
  have hβk : (k₀ : ℝ) ≤ δ / (4 * β) := by
    have : β ≤ δ / (4 * k₀) := hβ ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  -- the moments
  have h2 : Integrable (fun y ↦ (y - μ) ^ 2) P := integrable_sub_sq hP μ
  have h2w : Integrable (fun y ↦ max (μ - y) 0 ^ 2) P := integrable_max_sub_sq hP
  have hw0 : 0 ≤ w := hw ▸ integral_nonneg fun y ↦ sq_nonneg _
  have hv0 : 0 < v := by
    -- `v ≥ δ²`, from `(y - μ)² ≥ 2δ(y - μ) - δ²`
    have hint1 : Integrable (fun y ↦ y - μ) P := hS.2.2.sub (integrable_const μ)
    have hlin : Integrable (fun y ↦ 2 * δ * (y - μ) - δ ^ 2) P :=
      (hint1.const_mul _).sub (integrable_const _)
    have hle := integral_mono hlin h2 fun y ↦ by
      simp only; nlinarith [sq_nonneg (y - μ - δ)]
    have e := integral_sub (μ := P) hS.2.2 (integrable_const μ)
    simp only [id] at e hδ
    rw [integral_sub (hint1.const_mul _) (integrable_const _), integral_const_mul, e,
      ← hv] at hle
    simp only [integral_const, probReal_univ, one_smul] at hle
    rw [← hδ] at hle
    nlinarith
  have hs₃0 : 0 ≤ s₃ := by rw [hs₃]; positivity
  have hs₁0 : 0 ≤ s₁ := by rw [hs₁]; exact le_max_of_le_left (by positivity)
  -- almost surely, every sample is at most `1`
  have hae : ∀ᵐ x ∂Q, ∀ l, x l ≤ 1 := ae_all_iff.2 fun l ↦ ae_of_ae_map
    (measurable_pi_apply l).aemeasurable
    (by rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) l).map_eq]; exact hS.2.1)
  -- the terms
  set A : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (n * Real.exp 1) *
    ∑ k ∈ range (2 * n + 1), ∏ l ∈ range n, ENNReal.ofReal (1 - k / (2 * (1 - μ) * n) * (x l - μ))
    with hA
  set E1 : ℕ → Set (ℕ → ℝ) := fun n ↦
    {x | k₀ ≤ ((range n).filter fun l ↦ β * n < μ - x l).card} with hE1
  set E2 : ℕ → Set (ℕ → ℝ) := fun n ↦
    {x | ∑ l ∈ range n, (if β * n < μ - x l then 0 else x l - μ) < n * δ / 2} with hE2
  set M : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun n x ↦ ∑ k ∈ Ico 2 k₀, ∑ B ∈ powersetCard k (range n),
    ENNReal.ofReal n * ∏ l ∈ B, ENNReal.ofReal (C₁ / n * (if β * n < μ - x l then μ - x l else 0))
    with hM
  set F : (ℕ → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (2 / δ) *
    ∑' l : ℕ, ENNReal.ofReal (if β * (l + 1) < μ - x l then μ - x l else 0) with hF
  have hite : ∀ t : ℝ, Measurable fun y : ℝ ↦ if t < μ - y then 0 else y - μ := fun t ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
      measurable_const (measurable_id.sub_const μ)
  have hAm : ∀ n, Measurable (A n) := fun n ↦ by
    have hpr : ∀ k : ℕ, Measurable fun x : ℕ → ℝ ↦ ∏ l ∈ range n,
        ENNReal.ofReal (1 - k / (2 * (1 - μ) * n) * (x l - μ)) := fun k ↦
      Finset.measurable_prod _ fun l _ ↦ (by fun_prop : Measurable fun y : ℝ ↦
        ENNReal.ofReal (1 - k / (2 * (1 - μ) * n) * (y - μ))).comp (measurable_pi_apply l)
    exact (Finset.measurable_sum _ fun k _ ↦ hpr k).const_mul _
  have hE1m : ∀ n, MeasurableSet (E1 n) := fun n ↦ by
    have hf : Measurable fun x : ℕ → ℝ ↦
        ∑ l ∈ range n, (if β * n < μ - x l then 1 else 0 : ℕ) :=
      Finset.measurable_sum _ fun l _ ↦ Measurable.ite
        ((measurableSet_lt measurable_const (measurable_const.sub measurable_id)).preimage
          (measurable_pi_apply l)) measurable_const measurable_const
    have : E1 n = (fun x : ℕ → ℝ ↦ ∑ l ∈ range n, (if β * n < μ - x l then 1 else 0 : ℕ)) ⁻¹'
        Set.Ici k₀ := by
      ext x
      simp only [hE1, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
      rw [Finset.card_filter]
    rw [this]
    exact hf measurableSet_Ici
  have hE2m : ∀ n, MeasurableSet (E2 n) := fun n ↦
    measurableSet_lt (Finset.measurable_sum _ fun l _ ↦ (hite _).comp (measurable_pi_apply l))
      measurable_const
  have hMm : ∀ n, Measurable (M n) := fun n ↦
    Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun B _ ↦
      (Finset.measurable_prod _ fun l _ ↦ (ENNReal.measurable_ofReal.comp (measurable_const.mul
        (measurable_ite_sub _ μ))).comp (measurable_pi_apply l)).const_mul _
  have hbm : ∀ l : ℕ, Measurable fun x : ℕ → ℝ ↦
      ENNReal.ofReal (if β * (l + 1) < μ - x l then μ - x l else 0) := fun l ↦
    (ENNReal.measurable_ofReal.comp (measurable_ite_sub _ μ)).comp (measurable_pi_apply l)
  have hFm : Measurable F := (Measurable.tsum hbm).const_mul _
  set T : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun s x ↦
    (E1 (s + 1)).indicator (A (s + 1)) x + (E2 (s + 1)).indicator (A (s + 1)) x + M (s + 1) x
    with hT
  have hTm : ∀ s, Measurable (T s) := fun s ↦
    (((hAm _).indicator (hE1m _)).add ((hAm _).indicator (hE2m _))).add (hMm _)
  -- the pointwise bound
  have hpt : ∀ x : ℕ → ℝ, (∀ l, x l ≤ 1) → ∀ s, devWeight μ (s + 1) x ≤ T s x + F x := by
    intro x hx s
    refine (devWeight_le_split_explicit hμ1 hδ0 hβ0 hC₁.ge (Nat.le_add_left 1 s) hx).trans
      (le_of_eq ?_)
    simp only [hT, hA, hE1, hE2, hM, hF, Set.indicator_apply, Set.mem_ofPred_eq]
  -- the one-jump term
  have hFint : ∫⁻ x, F x ∂Q ≤ ENNReal.ofReal (2 * w / (β * δ)) := by
    have hcoord : ∀ l : ℕ,
        ∫⁻ x, ENNReal.ofReal (if β * (l + 1) < μ - x l then μ - x l else 0) ∂Q =
          ∫⁻ y, ENNReal.ofReal (if β * (l + 1) < μ - y then μ - y else 0) ∂P := fun l ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) l).lintegral_comp
        (ENNReal.measurable_ofReal.comp (measurable_ite_sub _ μ))
    rw [hF, lintegral_const_mul _ (Measurable.tsum hbm),
      lintegral_tsum fun l ↦ (hbm l).aemeasurable, tsum_congr hcoord]
    calc ENNReal.ofReal (2 / δ) * ∑' l : ℕ,
          ∫⁻ y, ENNReal.ofReal (if β * (l + 1) < μ - y then μ - y else 0) ∂P
        ≤ ENNReal.ofReal (2 / δ) * ENNReal.ofReal (w / β) := by
          gcongr; rw [hw]; exact tsum_lintegral_ite_le_max h2w hβ0
      _ = ENNReal.ofReal (2 * w / (β * δ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  -- many big jumps
  have hT1 : ∑' s : ℕ, ∫⁻ x, (E1 (s + 1)).indicator (A (s + 1)) x ∂Q ≤
      ENNReal.ofReal (Real.exp 1 * ∑ s ∈ Finset.Ico 1 ⌈s₃⌉₊, (s : ℝ) * (2 * s + 1) +
        6 * Real.exp 1 * s₃ ^ 3) := by
    refine le_trans (tsum_le_tsum fun s ↦ ?_) (tsum_bound_le hs₃0)
    refine lintegral_indicator_gridSum_le_bound hS hμ1 hγ1 hφ hk₀4 hs₃0 (Nat.le_add_left 1 s)
      (hE1m _) fun _ ↦ ?_
    have hn0 : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
    refine (measure_card_bigJumps_le h2w (t := β * ((s + 1 : ℕ) : ℝ)) (by positivity) (s + 1)
      k₀).trans (le_of_eq ?_)
    rw [← hw, hs₃]
    congr 2
    field_simp
  -- a small good part
  have hT2 : ∑' s : ℕ, ∫⁻ x, (E2 (s + 1)).indicator (A (s + 1)) x ∂Q ≤
      ENNReal.ofReal (Real.exp 1 * ∑ s ∈ Finset.Ico 1 ⌈s₁⌉₊, (s : ℝ) * (2 * s + 1) +
        6 * Real.exp 1 * s₁ ^ 3) := by
    refine le_trans (tsum_le_tsum fun s ↦ ?_) (tsum_bound_le hs₁0)
    refine lintegral_indicator_gridSum_le_bound hS hμ1 hγ1 hφ hk₀4 hs₁0 (Nat.le_add_left 1 s)
      (hE2m _) fun hsn ↦ ?_
    set n : ℝ := ((s + 1 : ℕ) : ℝ) with hn
    have hn0 : 0 < n := by positivity
    have hcs : 1 - μ ≤ β * n := by
      have : c / β ≤ n := (hs₁ ▸ le_max_left _ _ : c / β ≤ s₁).trans hsn
      rw [div_le_iff₀ hβ0] at this
      rw [← hc]; linarith
    set ρ := 2 * Real.exp 1 * v / (δ * β * n) with hρ
    have hρs : ρ ≤ s₁ / n := by
      have : 2 * Real.exp 1 * v / (δ * β) ≤ s₁ := hs₁ ▸ le_max_right _ _
      rw [hρ, show δ * β * n = (δ * β) * n by ring, ← div_div]
      exact div_le_div_of_nonneg_right this hn0.le
    have hρ1 : ρ ≤ 1 := hρs.trans ((div_le_one hn0).2 hsn)
    have hρ0 : 0 ≤ ρ := by positivity
    have hb := measure_goodPart_lt_le_of_le hS h2 hμ hδ hv.ge hv0 hβ0 (Nat.le_add_left 1 s)
      hcs hρ1
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    calc ρ ^ (δ / (4 * β)) ≤ ρ ^ (k₀ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' hρ0 hρ1 (by positivity) hβk
      _ = ρ ^ k₀ := Real.rpow_natCast _ _
      _ ≤ (s₁ / n) ^ k₀ := pow_le_pow_left₀ hρ0 hρs _
  -- two to `k₀ - 1` big jumps
  have hT3 : ∑' s : ℕ, ∫⁻ x, M (s + 1) x ∂Q ≤ ENNReal.ofReal (C₂ * w ^ 2 / β ^ 2) := by
    rw [hw]
    exact tsum_lintegral_bigJumps_Ico_le hP hβ0 hC₁0 hk₀3 hy₁ hC₂
  -- the sum
  have hC₂0 : 0 ≤ C₂ := by
    have hy0 : 0 ≤ y₁ := hy₁ ▸ integral_nonneg fun y ↦ le_max_right _ _
    rw [hC₂]
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by positivity)
  have hsum0 : ∀ m : ℝ, 0 ≤ Real.exp 1 * ∑ s ∈ Finset.Ico 1 ⌈m⌉₊, (s : ℝ) * (2 * s + 1) :=
    fun m ↦ mul_nonneg (Real.exp_pos 1).le (Finset.sum_nonneg fun s _ ↦ by positivity)
  calc devFunctional P μ = ∫⁻ x, ⨆ s : ℕ, devWeight μ (s + 1) x ∂Q := rfl
    _ ≤ ∫⁻ x, F x + ∑' s, T s x ∂Q := by
        refine lintegral_mono_ae (hae.mono fun x hx ↦ iSup_le fun s ↦ ?_)
        refine (hpt x hx s).trans ?_
        rw [add_comm]
        exact add_le_add le_rfl (le_tsum (fun s ↦ T s x) s)
    _ = ∫⁻ x, F x ∂Q + (∑' s : ℕ, ∫⁻ x, (E1 (s + 1)).indicator (A (s + 1)) x ∂Q +
          ∑' s : ℕ, ∫⁻ x, (E2 (s + 1)).indicator (A (s + 1)) x ∂Q +
          ∑' s : ℕ, ∫⁻ x, M (s + 1) x ∂Q) := by
        rw [lintegral_add_left hFm, lintegral_tsum fun s ↦ (hTm s).aemeasurable,
          ← tsum_add, ← tsum_add]
        congr 2
        ext s
        rw [hT]
        dsimp only
        rw [lintegral_add_right _ (hMm _), lintegral_add_right _ ((hAm _).indicator (hE2m _))]
    _ ≤ ENNReal.ofReal (2 * w / (β * δ)) +
          (ENNReal.ofReal (Real.exp 1 * ∑ s ∈ Finset.Ico 1 ⌈s₃⌉₊, (s : ℝ) * (2 * s + 1) +
            6 * Real.exp 1 * s₃ ^ 3) +
          ENNReal.ofReal (Real.exp 1 * ∑ s ∈ Finset.Ico 1 ⌈s₁⌉₊, (s : ℝ) * (2 * s + 1) +
            6 * Real.exp 1 * s₁ ^ 3) +
          ENNReal.ofReal (C₂ * w ^ 2 / β ^ 2)) := by gcongr
    _ = _ := by
        have h3 := add_nonneg (hsum0 s₃) (by positivity : 0 ≤ 6 * Real.exp 1 * s₃ ^ 3)
        have h1 := add_nonneg (hsum0 s₁) (by positivity : 0 ≤ 6 * Real.exp 1 * s₁ ^ 3)
        have h4 : 0 ≤ C₂ * w ^ 2 / β ^ 2 := by positivity
        rw [← ENNReal.ofReal_add h3 h1, ← ENNReal.ofReal_add (add_nonneg h3 h1) h4,
          ← ENNReal.ofReal_add (by positivity) (add_nonneg (add_nonneg h3 h1) h4)]
        congr 1
        ring

end Incognita.P004
