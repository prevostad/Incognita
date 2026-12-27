/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P015.Recursion

/-! # P015, `thm:upper`(ii): the last noisy rank

The part of the proof of [INC-P015, Theorem `thm:upper`(ii)] that does not depend on the learner. In
the proof of Theorem `thm:boundary` the parameters, and so the noisy events, change with the rank;
the lemmas are stated for arbitrary events `B j` for this reason.

* `calm_or_last_noisy` (Step 3): a bound on the count along one run, from its last noisy rank.
* `tendsto_integral_div_of_noisy` (Steps 4 and 5): the limit of the expected count, from its value
  on the runs without noisy rank and a small bound on the noisy ranks.
* `exists_rec_abs_sub_le` (Step 2): Lemma `lem:recursion` with one more step.
-/

@[expose] public section

open MeasureTheory Filter Incognita.BatchedBandits

open scoped Topology

namespace Incognita.P015

/-- [INC-P015, proof of Theorem `thm:upper`(ii), Step 3] Along one run with the counts `n j`, either
no rank of `{j₀, …, ℓ - 1}` is noisy, or the count at `ℓ` is bounded by the count just after the
last noisy rank `j`. -/
lemma calm_or_last_noisy {n L : ℕ → ℝ} {B : ℕ → Prop} {D : ℝ} {j₀ : ℕ} (hn : ∀ i, 0 ≤ n i)
    (hD : 0 ≤ D) (hL0 : ∀ i, 0 ≤ L i) (hL : Monotone L)
    (h : ∀ j, j₀ ≤ j → ¬ B j → n (j + 1) ≤ max (n j) (D * L (j + 1)) + 1) {ℓ : ℕ} (hℓ : j₀ ≤ ℓ) :
    (∀ j, j₀ ≤ j → j < ℓ → ¬ B j) ∨
      ∃ j, j₀ ≤ j ∧ j < ℓ ∧ B j ∧ n ℓ ≤ n (j + 1) + (D * L ℓ + ℓ) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => exact Or.inl fun j h1 h2 ↦ absurd h1 (by omega)
  | succ ℓ hℓ ih =>
    have hDL : 0 ≤ D * L (ℓ + 1) := mul_nonneg hD (hL0 _)
    by_cases hB : B ℓ
    · refine Or.inr ⟨ℓ, hℓ, by omega, hB, ?_⟩
      have : (0 : ℝ) ≤ (ℓ + 1 : ℕ) := Nat.cast_nonneg _
      linarith
    · rcases ih with h1 | ⟨j, hj, hjℓ, hBj, h1⟩
      · refine Or.inl fun j hj hjℓ ↦ ?_
        rcases Nat.lt_succ_iff_lt_or_eq.1 hjℓ with h2 | rfl
        · exact h1 j hj h2
        · exact hB
      · refine Or.inr ⟨j, hj, by omega, hBj, (h ℓ hℓ hB).trans ?_⟩
        have h2 := mul_le_mul_of_nonneg_left (hL (Nat.le_succ ℓ)) hD
        have h3 := hn (j + 1)
        have h4 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
        push_cast
        have : max (n ℓ) (D * L (ℓ + 1)) ≤ n (j + 1) + (D * L (ℓ + 1) + ℓ) :=
          max_le (by linarith) (by linarith)
        linarith

/-- [INC-P015, proof of Theorem `thm:upper`(ii), Steps 4 and 5] Let `N ℓ` be the count at the rank
`ℓ` and `L ℓ` the logarithm of the round. Suppose that, for every `ε > 0`, there are events `B j`
(the rank `j` is noisy) and a rank `j₀` such that a calm batch does not raise the count above
`max (N j) (D L (j + 1)) + 1`, the count is `(κ ± ε) L ℓ` when no rank from `j₀` on is noisy, and
the noisy ranks from `j₀` on contribute at most `ε`. Then `E[N ℓ] / L ℓ → κ`. -/
lemma tendsto_integral_div_of_noisy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ → Ω → ℝ} (hN0 : ∀ ℓ y, 0 ≤ N ℓ y)
    (hNi : ∀ ℓ, Integrable (N ℓ) P) {L : ℕ → ℝ} (hL0 : ∀ i, 0 ≤ L i) (hLm : Monotone L)
    (hL : Tendsto L atTop atTop) {A : ℝ} (hA : ∀ᶠ ℓ : ℕ in atTop, (ℓ : ℝ) ≤ A * L ℓ)
    {D κ : ℝ} (hD : 0 ≤ D) (hκ : 0 ≤ κ)
    (H : ∀ ε, 0 < ε → ∃ (B : ℕ → Set Ω) (j₀ : ℕ), (∀ j, MeasurableSet (B j)) ∧
      (∀ j, j₀ ≤ j → ∀ᵐ y ∂P, y ∉ B j → N (j + 1) y ≤ max (N j y) (D * L (j + 1)) + 1) ∧
      (∀ᶠ ℓ in atTop, ∀ᵐ y ∂P, (∀ j, j₀ ≤ j → j < ℓ → y ∉ B j) →
        |N ℓ y - κ * L ℓ| ≤ ε * L ℓ) ∧
      ∀ ℓ, ∑ j ∈ Finset.Ico j₀ ℓ, (P.real (B j) + ∫ y, (B j).indicator (N (j + 1)) y ∂P) ≤ ε) :
    Tendsto (fun ℓ ↦ (∫ y, N ℓ y ∂P) / L ℓ) atTop (𝓝 κ) := by
  have hM : 0 < 2 + D + |A| + κ := by positivity
  rw [Metric.tendsto_nhds]
  intro ε' hε'
  set ε := ε' / (2 * (2 + D + |A| + κ)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨B, j₀, hB, hcalm, hlim, hsum⟩ := H ε hε
  filter_upwards [hA, hlim, eventually_ge_atTop j₀, hL.eventually_ge_atTop 1] with ℓ hℓA hℓ hj hL1
  have hae : ∀ᵐ y ∂P, ∀ j, j₀ ≤ j → y ∉ B j → N (j + 1) y ≤ max (N j y) (D * L (j + 1)) + 1 :=
    ae_all_iff.2 fun j ↦ by
      by_cases h : j₀ ≤ j
      · exact (hcalm j h).mono fun _ h1 _ ↦ h1
      · exact ae_of_all _ fun _ h1 ↦ absurd h1 h
  -- the contributions of the noisy ranks
  let S : Ω → ℝ := fun y ↦ ∑ j ∈ Finset.Ico j₀ ℓ, (B j).indicator (N (j + 1)) y
  let T : Ω → ℝ := fun y ↦ ∑ j ∈ Finset.Ico j₀ ℓ, (B j).indicator 1 y
  have hind : ∀ j, Integrable ((B j).indicator (N (j + 1))) P := fun j ↦ (hNi _).indicator (hB j)
  have hind1 : ∀ j, Integrable ((B j).indicator (1 : Ω → ℝ)) P := fun j ↦
    (integrable_const 1).indicator (hB j)
  have hSi : Integrable S P := integrable_finsetSum _ fun j _ ↦ hind j
  have hTi : Integrable T P := integrable_finsetSum _ fun j _ ↦ hind1 j
  have hS0 : ∀ y, 0 ≤ S y := fun y ↦
    Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun y _ ↦ hN0 _ y) y
  have hT0 : ∀ y, 0 ≤ T y := fun y ↦
    Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
  have hST : ∫ y, T y ∂P + ∫ y, S y ∂P ≤ ε := by
    refine le_of_eq_of_le ?_ (hsum ℓ)
    rw [integral_finsetSum _ fun j _ ↦ hind1 j, integral_finsetSum _ fun j _ ↦ hind j,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_indicator_one (hB j)]
  have hS1 : 0 ≤ ∫ y, S y ∂P := integral_nonneg hS0
  have hT1 : 0 ≤ ∫ y, T y ∂P := integral_nonneg hT0
  set M := D * L ℓ + ℓ
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg hD (hL0 ℓ)) (Nat.cast_nonneg _)
  have hκL : 0 ≤ κ * L ℓ := mul_nonneg hκ (hL0 ℓ)
  have hεL : 0 ≤ ε * L ℓ := mul_nonneg hε.le (hL0 ℓ)
  have hpt : ∀ᵐ y ∂P, N ℓ y ≤ (κ * L ℓ + ε * L ℓ) + (S y + M * T y) ∧
      (κ * L ℓ - ε * L ℓ) - κ * L ℓ * T y ≤ N ℓ y := by
    filter_upwards [hae, hℓ] with y h1 h2
    have hMT := mul_nonneg hM0 (hT0 y)
    have hκT := mul_nonneg hκL (hT0 y)
    rcases calm_or_last_noisy (n := fun j ↦ N j y) (B := fun j ↦ y ∈ B j) (fun j ↦ hN0 j y) hD hL0
      hLm h1 hj with h3 | ⟨j, hj1, hj2, hBj, h3⟩
    · have h4 := abs_le.1 (h2 h3)
      exact ⟨by linarith [hS0 y], by linarith⟩
    · have hmem : j ∈ Finset.Ico j₀ ℓ := Finset.mem_Ico.2 ⟨hj1, hj2⟩
      have h4 : N (j + 1) y ≤ S y := by
        have := Finset.single_le_sum (f := fun j ↦ (B j).indicator (N (j + 1)) y)
          (fun j _ ↦ Set.indicator_nonneg (fun y _ ↦ hN0 _ y) y) hmem
        simpa [Set.indicator_of_mem hBj] using this
      have h5 : 1 ≤ T y := by
        have := Finset.single_le_sum (f := fun j ↦ (B j).indicator (1 : Ω → ℝ) y)
          (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y) hmem
        simpa [Set.indicator_of_mem hBj] using this
      have h6 := le_mul_of_one_le_right hM0 h5
      have h7 := le_mul_of_one_le_right hκL h5
      exact ⟨by linarith, by linarith [hN0 ℓ y]⟩
  have hup : ∫ y, N ℓ y ∂P ≤ (κ * L ℓ + ε * L ℓ) + (∫ y, S y ∂P + M * ∫ y, T y ∂P) := by
    refine (integral_mono_ae (hNi ℓ) ((integrable_const _).add (hSi.add (hTi.const_mul M)))
      (hpt.mono fun _ h ↦ h.1)).trans_eq ?_
    rw [integral_add' (integrable_const _) (hSi.add (hTi.const_mul M)),
      integral_add' hSi (hTi.const_mul M), integral_const_mul]
    simp
  have hlow : (κ * L ℓ - ε * L ℓ) - κ * L ℓ * ∫ y, T y ∂P ≤ ∫ y, N ℓ y ∂P := by
    refine le_of_eq_of_le ?_ (integral_mono_ae ((integrable_const _).sub (hTi.const_mul (κ * L ℓ)))
      (hNi ℓ) (hpt.mono fun _ h ↦ h.2))
    rw [integral_sub' (integrable_const _) (hTi.const_mul _), integral_const_mul]
    simp
  have hLpos : 0 < L ℓ := by linarith
  have hML : M ≤ (D + |A|) * L ℓ := by
    have := mul_le_mul_of_nonneg_right (le_abs_self A) (hL0 ℓ)
    simp only [M]
    linarith
  have h1 : M * ∫ y, T y ∂P ≤ (D + |A|) * L ℓ * ε :=
    mul_le_mul hML (by linarith) hT1 (hM0.trans hML)
  have h2 : κ * L ℓ * ∫ y, T y ∂P ≤ κ * L ℓ * ε := mul_le_mul_of_nonneg_left (by linarith) hκL
  have h3 : ε ≤ ε * L ℓ := le_mul_of_one_le_right hε.le hL1
  have h4 : 0 ≤ (D + |A|) * L ℓ * ε := by positivity
  have h5 : 0 ≤ κ * L ℓ * ε := by positivity
  have h6 : ε * (2 + D + |A| + κ) = ε' / 2 := by
    rw [hεdef]
    field_simp
  have h7 : |∫ y, N ℓ y ∂P - κ * L ℓ| ≤ ε' / 2 * L ℓ := by
    rw [← h6, abs_le]
    constructor <;> linarith
  rw [Real.dist_eq, show (∫ y, N ℓ y ∂P) / L ℓ - κ = (∫ y, N ℓ y ∂P - κ * L ℓ) / L ℓ by
    field_simp, abs_div, abs_of_pos hLpos, div_lt_iff₀ hLpos]
  exact h7.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε') hLpos)

/-- [INC-P015, proof of Theorem `thm:upper`(ii), Step 2] Lemma `lem:recursion` followed by one more
step, whose value is not known to be in `(0, 1/x²]`. -/
lemma exists_rec_abs_sub_le {x : ℝ} (hx : 1 < x) {β : ENNReal} (hβ : ENNReal.ofReal x < β) {w : ℝ}
    (hw : w ∈ Set.Icc 0 1) (hwβ : ENNReal.ofReal ((1 + w) * x) ≤ β) :
    ∃ ϱ₀ : ℝ, 0 < ϱ₀ ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ ϱ ∈ Set.Ioc 0 ϱ₀, ∀ b : ℝ, 0 < b →
      ∃ k₀ : ℕ, ∀ k₁, k₀ ≤ k₁ → ∀ z : ℕ → ℝ, (∀ k ≤ k₁, z k ∈ Set.Ioc 0 (1 / x ^ 2)) → b ≤ z 0 →
        (∀ k ≤ k₁, min ((1 - ϱ) * x * z k) (NAP.recMap x β w (z k) - ϱ) ≤ z (k + 1) ∧
          z (k + 1) ≤ NAP.recMap x β w (z k) + ϱ) →
        |z (k₁ + 1) - NAP.recPoint x β w| ≤ C * ϱ := by
  obtain ⟨ϱ₀, hϱ₀, C, hC, hrec⟩ := rec_converges hx hβ hw hwβ
  have hx0 : 0 < x := by linarith
  refine ⟨min ϱ₀ (1 - 1 / x), lt_min hϱ₀ (sub_pos.2 ((div_lt_one hx0).2 hx)), C + 1, by linarith,
    fun ϱ hϱ b hb ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := hrec ϱ ⟨hϱ.1, hϱ.2.trans (min_le_left _ _)⟩ b hb
  refine ⟨k₀, fun k₁ hk z hz hbz hstep ↦ ?_⟩
  have h1 := hk₀ k₁ hk z hz hbz (fun k hk ↦ hstep k hk.le) k₁ hk le_rfl
  obtain ⟨h2, h3⟩ := hstep k₁ le_rfl
  have h4 := (rec_fixed_point hx hβ hw hwβ (z k₁)).1
  set q := (ENNReal.ofReal x / β).toReal
  set zs := NAP.recPoint x β w
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by rw [ENNReal.ofReal_one]; exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hβ.le))
  have h5 : |NAP.recMap x β w (z k₁) - zs| ≤ C * ϱ := by
    rw [h4, abs_mul, abs_neg, abs_of_nonneg hq0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq1).trans h1
  have h6 : z k₁ ≤ (1 - ϱ) * x * z k₁ := by
    refine le_mul_of_one_le_left (hz k₁ le_rfl).1.le ?_
    have h7 := mul_le_mul_of_nonneg_right (hϱ.2.trans (min_le_right _ _)) hx0.le
    rw [sub_mul, one_div_mul_cancel hx0.ne'] at h7
    linarith
  have h8 := abs_le.1 h1
  have h9 := abs_le.1 h5
  have hϱ0 := hϱ.1
  rw [abs_le]
  refine ⟨?_, by linarith⟩
  rcases min_le_iff.1 h2 with h | h <;> linarith

end Incognita.P015
