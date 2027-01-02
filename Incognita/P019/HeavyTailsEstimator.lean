/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P019.FamiliesTransfer
public import Incognita.P019.GuardGaussian

/-! # P019, `prop:guards`(a), heavy tails: clamped means and an upper estimator of the mean

For a law `L` with `∫ |y|^{1+γ} dL ≤ D`, the rewards are clamped at a level `t > 0`:
`χ_t(y) = max (-t) (min y t)`. A sample of size `n` is read at the level `τ_n = n^{1/(8(1+γ))}`, so
that `χ_τ` and `|χ_τ|^{1+γ}` are at most `n^{1/8}`.

* `abs_mean_clamp_sub_le`: for `t ≤ τ` and every sample, the means of `χ_t` and of `χ_τ` differ by
  at most the mean of `|χ_τ|^{1+γ}` divided by `t^γ`. So two events at the level `τ_n` control all
  the levels below, without a union bound.
* `measureReal_abs_mean_sub_ge_le_sqrt`: Hoeffding's inequality at this level.
* `exists_upperEstimator`: the estimator `U = inf_t (mean of χ_t + (2D + 2) / t^γ)`, over the levels
  `t ≤ τ_n` of a sequence. It is at least `m(Q)` except with probability `O(e^{-√n/2})`, and at most
  `m(Q) + δ` except with an exponentially small probability. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Incognita.BatchedBandits Incognita.StochasticBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P019

variable {γ D : ℝ}

/-! ### Clamped rewards -/

/-- The absolute value of a clamped real. -/
lemma abs_clamp {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : |max (-t) (min y t)| = min |y| t := by
  rcases le_total y t with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total (-t) y with h2 | h2
    · rw [max_eq_right h2, min_eq_left (abs_le.2 ⟨h2, h1⟩)]
    · rw [max_eq_left h2, abs_neg, abs_of_nonneg ht, min_eq_right]
      exact (le_neg.1 h2).trans (neg_le_abs y)
  · rw [min_eq_right h1, max_eq_right (by linarith), abs_of_nonneg ht,
      min_eq_right (h1.trans (le_abs_self y))]

/-- `|y - χ_t(y)| ≤ |y|^{1+γ} / t^γ`. -/
lemma abs_sub_clamp_le (hγ : 0 < γ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    |y - max (-t) (min y t)| ≤ |y| ^ (1 + γ) / t ^ γ := by
  rcases le_or_gt |y| t with h | h
  · rw [min_eq_left (abs_le.1 h).2, max_eq_right (abs_le.1 h).1, sub_self, abs_zero]
    positivity
  · have h1 : |y - max (-t) (min y t)| ≤ |y| := by
      rcases le_total 0 y with h0 | h0
      · rw [abs_of_nonneg h0] at h ⊢
        rw [min_eq_right h.le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [abs_of_nonpos h0] at h ⊢
        rw [min_eq_left (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
        linarith
    rw [le_div_iff₀ (by positivity), Real.rpow_add (ht.trans h), Real.rpow_one]
    gcongr

/-- Clamping at `τ` and then at `t ≤ τ` is clamping at `t`. -/
lemma clamp_clamp {t τ : ℝ} (ht : 0 ≤ t) (h : t ≤ τ) (y : ℝ) :
    max (-t) (min (max (-τ) (min y τ)) t) = max (-t) (min y t) := by
  rcases le_total y τ with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total (-τ) y with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, min_eq_left (by linarith), min_eq_left (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [min_eq_right h1, max_eq_right (show -τ ≤ τ by linarith), min_eq_right h,
      min_eq_right (h.trans h1)]

/-- For every sample and `0 < t ≤ τ`, the means of `χ_t` and `χ_τ` differ by at most the mean of
`|χ_τ|^{1+γ}` divided by `t^γ`. -/
lemma abs_mean_clamp_sub_le (hγ : 0 < γ) {t τ : ℝ} (ht : 0 < t) (h : t ≤ τ) {n : ℕ}
    (y : Fin n → ℝ) :
    |(∑ i, max (-τ) (min (y i) τ)) / n - (∑ i, max (-t) (min (y i) t)) / n| ≤
      (∑ i, |max (-τ) (min (y i) τ)| ^ (1 + γ)) / n / t ^ γ := by
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, Nat.abs_cast, div_right_comm, Finset.sum_div]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)) n.cast_nonneg
  have h1 := abs_sub_clamp_le hγ ht (max (-τ) (min (y i) τ))
  rwa [clamp_clamp ht.le h] at h1

/-! ### The laws with a bounded moment -/

section Moment

variable {L : Measure ℝ}

/-- The moment of a law of the class, as a Bochner integral. -/
lemma integrable_moment (hD : 0 < D) (hL : L ∈ momentLaws γ D) :
    Integrable (fun y ↦ |y| ^ (1 + γ)) L ∧ ∫ y, |y| ^ (1 + γ) ∂L ≤ D := by
  have h0 : 0 ≤ᵐ[L] fun y ↦ |y| ^ (1 + γ) := .of_forall fun y ↦ by positivity
  have hm : AEStronglyMeasurable (fun y : ℝ ↦ |y| ^ (1 + γ)) L :=
    (Measurable.pow_const (by fun_prop) _).aestronglyMeasurable
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 (hL.2.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact ENNReal.toReal_le_of_le_ofReal hD.le hL.2

/-- A clamped reward is bounded, so it is integrable. -/
lemma integrable_clamp [IsFiniteMeasure L] {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun y ↦ max (-t) (min y t)) L :=
  .of_bound (by fun_prop) t (.of_forall fun y ↦ by
    rw [Real.norm_eq_abs, abs_clamp ht]
    exact min_le_right _ _)

/-- The clamped moment is at most the moment. -/
lemma clamp_rpow_le (hγ : 0 < γ) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    |max (-t) (min y t)| ^ (1 + γ) ≤ |y| ^ (1 + γ) := by
  rw [abs_clamp ht]
  exact Real.rpow_le_rpow (le_min (abs_nonneg y) ht) (min_le_left _ _) (by linarith)

/-- The clamped moment is at most `t^{1+γ}`. -/
lemma clamp_rpow_le' (hγ : 0 < γ) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    |max (-t) (min y t)| ^ (1 + γ) ≤ t ^ (1 + γ) := by
  rw [abs_clamp ht]
  exact Real.rpow_le_rpow (le_min (abs_nonneg y) ht) (min_le_right _ _) (by linarith)

/-- The clamped moment is bounded, so it is integrable. -/
lemma integrable_clamp_rpow [IsFiniteMeasure L] (hγ : 0 < γ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun y ↦ |max (-t) (min y t)| ^ (1 + γ)) L :=
  .of_bound (Measurable.pow_const (by fun_prop) _).aestronglyMeasurable (t ^ (1 + γ))
    (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact clamp_rpow_le' hγ ht y)

/-- For a law of the class, the clamped moment is at most `D`. -/
lemma integral_clamp_rpow_le (hγ : 0 < γ) (hD : 0 < D) (hL : L ∈ momentLaws γ D) {t : ℝ}
    (ht : 0 ≤ t) : ∫ y, |max (-t) (min y t)| ^ (1 + γ) ∂L ≤ D := by
  have := hL.1
  have h := integrable_moment hD hL
  exact (integral_mono (integrable_clamp_rpow hγ ht) h.1 (clamp_rpow_le hγ ht)).trans h.2

/-- [INC-P019, proof of Proposition `prop:guards`(a), (`eq:trunc`)] For a law of the class, the
clamped mean is at distance at most `D / t^γ` of the mean. -/
lemma abs_integral_sub_clamp_le (hγ : 0 < γ) (hD : 0 < D) (hL : L ∈ momentLaws γ D) {t : ℝ}
    (ht : 0 < t) : |L[id] - ∫ y, max (-t) (min y t) ∂L| ≤ D / t ^ γ := by
  have := hL.1
  have h := integrable_moment hD hL
  have hid := (isLawClass_momentLaws hγ hD).integrable L hL
  rw [← integral_sub hid (integrable_clamp ht.le)]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (hid.sub (integrable_clamp ht.le)).abs (h.1.div_const _) (abs_sub_clamp_le hγ ht)).trans ?_)
  rw [integral_div]
  exact div_le_div_of_nonneg_right h.2 (by positivity)

end Moment

/-! ### Concentration -/

/-- Hoeffding's inequality for the mean of a bounded function over an i.i.d. sample. -/
lemma measureReal_abs_mean_sub_ge_le {P : Measure ℝ} [IsProbabilityMeasure P] {g : ℝ → ℝ}
    (hg : Measurable g) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ y, |g y| ≤ b) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin n ↦ P).real {y | δ ≤ |(∑ i, g (y i)) / n - ∫ x, g x ∂P|} ≤
      2 * Real.exp (-(δ ^ 2 / (2 * b ^ 2) * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (((‖b - -b‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = b ^ 2 := by
    push_cast
    rw [Real.norm_of_nonneg (by linarith)]
    ring
  have hX := hasSubgaussianMGF_of_mem_Icc (μ := P) hg.aemeasurable (a := -b) (b := b)
    (.of_forall fun y ↦ abs_le.1 (hb y))
  have h1 := measureReal_pi_sum_ge_le hX n hδ
  have h2 := measureReal_pi_sum_ge_le hX.neg n hδ
  rw [hc] at h1 h2
  rw [two_mul (Real.exp _)]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add h1 h2))
  intro y hy
  have h3 : ∑ i, (g (y i) - ∫ x, g x ∂P) = n * ((∑ i, g (y i)) / n - ∫ x, g x ∂P) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rcases le_abs.1 (show δ ≤ |(∑ i, g (y i)) / n - ∫ x, g x ∂P| from hy) with h | h
  · left
    change n * δ ≤ ∑ i, (g (y i) - ∫ x, g x ∂P)
    rw [h3]
    gcongr
  · right
    change n * δ ≤ ∑ i, -(g (y i) - ∫ x, g x ∂P)
    rw [Finset.sum_neg_distrib, h3, ← mul_neg]
    gcongr

/-- Hoeffding's inequality for a function bounded by `w = n^{1/8}`, at the deviation `1 / w`. -/
lemma measureReal_abs_mean_sub_ge_le_sqrt {P : Measure ℝ} [IsProbabilityMeasure P] {g : ℝ → ℝ}
    (hg : Measurable g) {n : ℕ} (hn : 1 ≤ n) (hb : ∀ y, |g y| ≤ (n : ℝ) ^ (1 / 8 : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ P).real
      {y | ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹ ≤ |(∑ i, g (y i)) / n - ∫ x, g x ∂P|} ≤
        2 * Real.exp (-(√n / 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : 0 < (n : ℝ) ^ (1 / 8 : ℝ) := by positivity
  refine (measureReal_abs_mean_sub_ge_le hg hw.le hb hn (inv_nonneg.2 hw.le)).trans_eq ?_
  have h4 : ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 4 = √n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le, Real.sqrt_eq_rpow]
    norm_num
  have h5 : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn0.le
  have h6 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have h7 : ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹ ^ 2 / (2 * ((n : ℝ) ^ (1 / 8 : ℝ)) ^ 2) = 1 / (2 * √n) := by
    rw [← h4]
    field_simp
  have h8 : 1 / (2 * √(n : ℝ)) * n = √n / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_div_iff (by positivity) two_ne_zero]
    linarith
  rw [h7, h8]

/-! ### The levels and the estimator -/

/-- The level `τ_n = n^{1/(8(1+γ))}` of a sample of size `n ≥ 1`. -/
lemma clampLevel_spec (hγ : 0 < γ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (n : ℝ) ^ (1 / (8 * (1 + γ))) ∧
      ((n : ℝ) ^ (1 / (8 * (1 + γ)))) ^ (1 + γ) = (n : ℝ) ^ (1 / 8 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨Real.one_le_rpow hn1 (by positivity), ?_⟩
  rw [← Real.rpow_mul (by linarith)]
  congr 1
  field_simp

/-- The levels tend to infinity. -/
lemma tendsto_clampLevel (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (8 * (1 + γ)))) atTop atTop :=
  (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop

/-- The two events of a sample of size `n`, at its level: the means of `χ_τ` and of `|χ_τ|^{1+γ}`
are at distance less than `n^{-1/8}` of their expectations, except with probability
`4 e^{-√n/2}`. -/
lemma measureReal_atypical_le (hγ : 0 < γ) {P : Measure ℝ} [IsProbabilityMeasure P] {n : ℕ}
    (hn : 1 ≤ n) {τ : ℝ} (hτ : τ = (n : ℝ) ^ (1 / (8 * (1 + γ)))) {S : Set (Fin n → ℝ)}
    (hS : ∀ y, |(∑ i, max (-τ) (min (y i) τ)) / n - ∫ x, max (-τ) (min x τ) ∂P| <
        ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹ →
      |(∑ i, |max (-τ) (min (y i) τ)| ^ (1 + γ)) / n - ∫ x, |max (-τ) (min x τ)| ^ (1 + γ) ∂P| <
        ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹ → y ∉ S) :
    (Measure.pi fun _ : Fin n ↦ P).real S ≤ 4 * Real.exp (-(√n / 2)) := by
  obtain ⟨h1, h2⟩ := clampLevel_spec hγ hn
  rw [← hτ] at h1 h2
  have h0 : 0 ≤ τ := by linarith
  have hA := measureReal_abs_mean_sub_ge_le_sqrt (P := P) (g := fun y ↦ max (-τ) (min y τ))
    (by fun_prop) hn fun y ↦ by
      rw [abs_clamp h0, ← h2]
      exact (min_le_right _ _).trans (Real.self_le_rpow_of_one_le h1 (by linarith))
  have hB := measureReal_abs_mean_sub_ge_le_sqrt (P := P)
    (g := fun y ↦ |max (-τ) (min y τ)| ^ (1 + γ)) (Measurable.pow_const (by fun_prop) _) hn
    fun y ↦ by
      rw [abs_of_nonneg (by positivity), ← h2]
      exact clamp_rpow_le' hγ h0 y
  refine (measureReal_mono fun y hy ↦ ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hA hB).trans_eq (by ring)))
  by_contra hout
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hout
  exact hS y hout.1 hout.2 hy

/-- **The upper estimator of the mean** [INC-P019, proof of Proposition `prop:guards`(a), heavy
tails, Steps 1, 2 and 4]: a measurable function `U` of a sample such that, for every law `Q` with
`∫ |y|^{1+γ} dQ ≤ D` and samples of size `n ≥ 1`, `U ≥ m(Q)` except with probability `4 e^{-√n/2}`,
and, for every `δ > 0`, `U ≤ m(Q) + δ` except with an exponentially small probability. -/
lemma exists_upperEstimator (hγ : 0 < γ) (hD : 0 < D) :
    ∃ U : (n : ℕ) → (Fin n → ℝ) → ℝ, (∀ n, Measurable (U n)) ∧ ∀ Q ∈ momentLaws γ D,
      (∀ n : ℕ, 1 ≤ n → (Measure.pi fun _ : Fin n ↦ Q).real {z | U n z < Q[id]} ≤
        4 * Real.exp (-(√n / 2))) ∧
      ∀ δ : ℝ, 0 < δ → ∃ b : ℝ, 0 < b ∧ ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, 1 ≤ n →
        (Measure.pi fun _ : Fin n ↦ Q).real {z | Q[id] + δ < U n z} ≤ L * Real.exp (-(b * n)) := by
  set τ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / (8 * (1 + γ))) with hτ
  set t : ℕ → ℕ → ℝ := fun n j ↦ min (j + 1) (τ n) with ht
  set X : ℝ → (n : ℕ) → (Fin n → ℝ) → ℝ := fun s n z ↦ (∑ i, max (-s) (min (z i) s)) / n with hX
  have ht0 {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : 0 < t n j :=
    lt_min (by positivity) (one_pos.trans_le (clampLevel_spec hγ hn).1)
  have hbdd {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℝ) :
      BddBelow (Set.range fun j ↦ X (t n j) n z + (2 * D + 2) / t n j ^ γ) := by
    refine ⟨-τ n, ?_⟩
    rintro _ ⟨j, rfl⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : -τ n ≤ X (t n j) n z := by
      rw [hX, le_div_iff₀ hn0]
      calc -τ n * n = ∑ _i : Fin n, -τ n := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦
          (neg_le_neg (min_le_right _ _)).trans (le_max_left _ _)
    have h2 : 0 ≤ (2 * D + 2) / t n j ^ γ :=
      div_nonneg (by linarith) (Real.rpow_nonneg (ht0 hn j).le _)
    dsimp only
    linarith
  refine ⟨fun n z ↦ ⨅ j, (X (t n j) n z + (2 * D + 2) / t n j ^ γ),
    fun n ↦ Measurable.iInf fun j ↦ by fun_prop, fun Q hQ ↦ ?_⟩
  have := hQ.1
  refine ⟨fun n hn ↦ measureReal_atypical_le hγ hn rfl fun z h1 h2 ↦ ?_, fun δ hδ ↦ ?_⟩
  · -- two events at the level `τ_n`
    obtain ⟨h3, h4⟩ := clampLevel_spec hγ hn
    intro hz
    refine (lt_of_lt_of_le hz (?_ : Q[id] ≤ ⨅ j, (X (t n j) n z + (2 * D + 2) / t n j ^ γ))).false
    refine le_ciInf fun j ↦ ?_
    have h5 := abs_integral_sub_clamp_le hγ hD hQ (one_pos.trans_le h3)
    have h6 := integral_clamp_rpow_le hγ hD hQ (zero_le_one.trans h3)
    have h7 := abs_mean_clamp_sub_le hγ (ht0 hn j) (min_le_right _ _) z
    have h8 : t n j ^ γ ≤ τ n ^ γ := Real.rpow_le_rpow (ht0 hn j).le (min_le_right _ _) hγ.le
    have h9 : 0 < t n j ^ γ := Real.rpow_pos_of_pos (ht0 hn j) _
    have h10 : ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹ ≤ (t n j ^ γ)⁻¹ := by
      rw [← h4]
      exact inv_anti₀ h9 (h8.trans (Real.rpow_le_rpow_of_exponent_le h3 (by linarith)))
    have h11 : ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹ ≤ 1 := by
      rw [← h4]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow h3 (by linarith))
    have h12 : D / τ n ^ γ ≤ D / t n j ^ γ := div_le_div_of_nonneg_left hD.le h9 h8
    have h13 : (∑ i, |max (-τ n) (min (z i) (τ n))| ^ (1 + γ)) / n / t n j ^ γ ≤
        (D + 1) / t n j ^ γ :=
      div_le_div_of_nonneg_right (by linarith [(abs_lt.1 h2).2]) h9.le
    have h14 : (2 * D + 2) / t n j ^ γ =
        D / t n j ^ γ + (t n j ^ γ)⁻¹ + (D + 1) / t n j ^ γ := by
      field_simp
      ring
    have h15 := (abs_lt.1 h1).1
    have h16 := (abs_le.1 h5).2
    have h17 := (abs_le.1 h7).2
    dsimp only [X]
    linarith
  · -- a fixed level
    have hlim : Tendsto (fun j : ℕ ↦ (3 * D + 2) / ((j : ℝ) + 1) ^ γ) atTop (𝓝 0) :=
      ((tendsto_rpow_atTop hγ).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_div_atTop _
    obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds (half_pos hδ))).exists
    obtain ⟨n₀, hn₀⟩ :=
      eventually_atTop.1 ((tendsto_clampLevel hγ).eventually_ge_atTop ((j : ℝ) + 1))
    have hs : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    set b := (δ / 2) ^ 2 / (2 * ((j : ℝ) + 1) ^ 2) with hb
    have hb0 : 0 < b := by positivity
    refine ⟨b, hb0, max 2 (Real.exp (b * n₀)), by positivity, fun n hn ↦ ?_⟩
    rcases lt_or_ge n n₀ with hnn | hnn
    · refine measureReal_le_one.trans ?_
      calc (1 : ℝ) ≤ Real.exp (b * n₀) * Real.exp (-(b * n)) := by
            rw [← Real.exp_add]
            refine Real.one_le_exp ?_
            have : (n : ℝ) ≤ n₀ := by exact_mod_cast hnn.le
            nlinarith
        _ ≤ _ := by
            gcongr
            exact le_max_right _ _
    · refine le_trans ((measureReal_mono ?_).trans (measureReal_abs_mean_sub_ge_le (P := Q)
        (g := fun y ↦ max (-((j : ℝ) + 1)) (min y (j + 1))) (by fun_prop) hs.le
        (fun y ↦ by rw [abs_clamp hs.le]; exact min_le_right _ _) hn (half_pos hδ).le)) ?_
      · intro z hz
        have h1 : Q[id] + δ < X (t n j) n z + (2 * D + 2) / t n j ^ γ :=
          lt_of_lt_of_le hz (ciInf_le (hbdd hn z) j)
        have h2 : t n j = j + 1 := min_eq_left (hn₀ n hnn)
        rw [h2] at h1
        have h3 := (abs_le.1 (abs_integral_sub_clamp_le hγ hD hQ hs)).1
        have h4 : (3 * D + 2) / ((j : ℝ) + 1) ^ γ =
            D / ((j : ℝ) + 1) ^ γ + (2 * D + 2) / ((j : ℝ) + 1) ^ γ := by ring
        dsimp only [X] at h1
        exact (by linarith : δ / 2 ≤ _).trans (le_abs_self _)
      · rw [← hb]
        gcongr
        exact le_max_left _ _

end Incognita.P019
