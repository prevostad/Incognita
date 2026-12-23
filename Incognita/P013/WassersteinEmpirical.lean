/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Moments.Hoeffding
public import Incognita.P000.Deviations
public import Incognita.P005.TermC
public import Incognita.P013.HatFunctions

/-! # P013: empirical laws in the Wasserstein distance

[INC-P013, Lemma `lem:w1-emp`] (`w1_empirical`). (a) is pointwise: the rounding moves each point by
at most `1/M`. For (b), the paper bounds `W₁` by the integral of the difference of the distribution
functions, and this integral by its values on a grid of `[0, 1]`. Here both steps are one finite
computation (`unitIpm_unitW1Class_le_of_forall_Iic`): a `1`-Lipschitz function is within `1/(2k)` of
a step function with jumps of at most `1/k` at the `k - 1` interior points of the grid, so
`W₁(P, Q) ≤ Δ + 1/k` with `Δ` the largest difference of the distribution functions at these points.
Then Hoeffding's inequality and a union bound over the points, as in the paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open LMLExplore.Identification Incognita.TransferBandits

open scoped ENNReal Topology

namespace Incognita.P013

/-- The rounding moves a point of `[0, 1]` by at most `1/M`, for every `w ∈ [0, 1]`:
`abs_roundPoint_sub_le`, and the case `w = 1`, where the point is rounded down. -/
lemma abs_roundPoint_sub_le_of_mem_Icc {M : ℕ} (hM : 1 ≤ M) {x w : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    |roundPoint M x w - x| ≤ 1 / (M : ℝ) := by
  rcases hw.2.lt_or_eq with hw1 | rfl
  · exact abs_roundPoint_sub_le hM hx ⟨hw.1, hw1⟩
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hMx : 0 ≤ (M : ℝ) * x := mul_nonneg hM'.le hx.1
  unfold roundPoint
  set j := min ⌊(M : ℝ) * x⌋₊ (M - 1) with hj
  have hj0 : (j : ℝ) ≤ M * x := (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le hMx)
  have hj1 : (M : ℝ) * x ≤ j + 1 := by
    rcases min_choice ⌊(M : ℝ) * x⌋₊ (M - 1) with h | h
    · rw [hj, h]; exact (Nat.lt_floor_add_one _).le
    · rw [hj, h, Nat.cast_sub hM, Nat.cast_one, sub_add_cancel]
      exact mul_le_of_le_one_right hM'.le hx.2
  rw [ite_eq_right (by linarith), add_zero, div_sub' hM'.ne', abs_div, abs_of_pos hM']
  gcongr
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **`W₁` and the distribution functions on a grid** [INC-P013, proof of Lemma `lem:w1-emp`(b),
Steps 1 and 2]: if the distribution functions of two laws on `[0, 1]` differ by at most `δ` at the
points `(j + 1)/k`, `j < k - 1`, then `W₁(P, Q) ≤ δ + 1/k`. -/
lemma unitIpm_unitW1Class_le_of_forall_Iic {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1)
    (hQ : ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ j < k - 1, |P.real (Set.Iic (((j : ℝ) + 1) / k)) -
      Q.real (Set.Iic (((j : ℝ) + 1) / k))| ≤ δ) :
    unitIpm unitW1Class P Q ≤ δ + 1 / k := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  refine Real.iSup_le (fun ⟨f, hf⟩ ↦ ?_) (by positivity)
  -- the midpoints of the cells, and the values of `f` there
  set a : ℕ → ℝ := fun i ↦ f (((i : ℝ) + 1 / 2) / k) with ha
  have hmid : ∀ i < k, ((i : ℝ) + 1 / 2) / k ∈ Set.Icc (0 : ℝ) 1 := fun i hi ↦ by
    have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    exact ⟨by positivity, (div_le_one hk').2 (by linarith)⟩
  have hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ |x - y| :=
    fun x hx y hy ↦ by simpa [Real.dist_eq] using hf.2.2.dist_le_mul x hx y hy
  -- the step function `g`
  set g : ℝ → ℝ := fun x ↦ a (k - 1) - ∑ j ∈ Finset.range (k - 1),
    (a (j + 1) - a j) * (Set.Iic (((j : ℝ) + 1) / k)).indicator 1 x with hg
  have hfg : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - g x| ≤ 1 / (2 * k) := by
    intro x hx
    -- the cell `(i/k, (i + 1)/k]` of `x`
    obtain ⟨i, hi, hix, hxi⟩ : ∃ i < k, (i : ℝ) ≤ k * x ∧ k * x ≤ i + 1 ∧
        ∀ j < k - 1, x ≤ ((j : ℝ) + 1) / k ↔ i ≤ j := by
      refine ⟨⌈(k : ℝ) * x⌉₊ - 1, ?_, ?_, ?_, ?_⟩
      · have : ⌈(k : ℝ) * x⌉₊ ≤ k := Nat.ceil_le.2 (mul_le_of_le_one_right hk'.le hx.2)
        omega
      · rcases Nat.eq_zero_or_pos ⌈(k : ℝ) * x⌉₊ with h0 | h0
        · rw [h0]; simpa using mul_nonneg hk'.le hx.1
        · rw [Nat.cast_sub h0, Nat.cast_one]
          linarith [Nat.ceil_lt_add_one (mul_nonneg hk'.le hx.1)]
      · refine (Nat.le_ceil _).trans ?_
        exact_mod_cast (by omega : ⌈(k : ℝ) * x⌉₊ ≤ ⌈(k : ℝ) * x⌉₊ - 1 + 1)
      · intro j _
        rw [le_div_iff₀' hk', ← Nat.cast_add_one, ← Nat.ceil_le]
        omega
    have hgx : g x = a i := by
      have h1 : ∑ j ∈ Finset.range (k - 1), (a (j + 1) - a j) *
          (Set.Iic (((j : ℝ) + 1) / k)).indicator 1 x =
          ∑ j ∈ Finset.Ico i (k - 1), (a (j + 1) - a j) := by
        rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le i) (by omega),
          Finset.sum_eq_zero fun j hj ↦ ?_, zero_add]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
          rw [Set.indicator_of_mem (Set.mem_Iic.2 ((hxi.2 j hj2).2 hj1)), Pi.one_apply, mul_one]
        · have hj2 := (Finset.mem_Ico.1 hj).2
          rw [Set.indicator_of_notMem, mul_zero]
          exact fun hmem ↦ hj2.not_ge ((hxi.2 j (by omega)).1 hmem)
      simp only [hg]
      rw [h1, Finset.sum_Ico_sub a (by omega), sub_sub_cancel]
    rw [hgx]
    refine (hlip x hx _ (hmid i hi)).trans ?_
    rw [sub_div' hk'.ne', abs_div, abs_of_pos hk', div_le_div_iff₀ hk' (by positivity)]
    have : |x * k - (i + 1 / 2)| ≤ 1 / 2 :=
      abs_le.2 ⟨by linarith, by linarith [hxi.1]⟩
    nlinarith
  -- the integrals of `f` and `g`
  have hind (R : Measure ℝ) [IsProbabilityMeasure R] (j : ℕ) :
      Integrable (fun x ↦ (a (j + 1) - a j) *
        (Set.Iic (((j : ℝ) + 1) / k)).indicator (1 : ℝ → ℝ) x) R :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).const_mul _
  have hgint (R : Measure ℝ) [IsProbabilityMeasure R] : Integrable g R :=
    (integrable_const _).sub (integrable_finsetSum _ fun j _ ↦ hind R j)
  have hgR (R : Measure ℝ) [IsProbabilityMeasure R] : ∫ x, g x ∂R =
      a (k - 1) - ∑ j ∈ Finset.range (k - 1), (a (j + 1) - a j) *
        R.real (Set.Iic (((j : ℝ) + 1) / k)) := by
    simp only [hg]
    rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun j _ ↦ hind R j),
      integral_const, probReal_univ, one_smul, integral_finsetSum _ fun j _ ↦ hind R j]
    simp only [integral_const_mul, integral_indicator_one measurableSet_Iic]
  have hdist (R : Measure ℝ) [IsProbabilityMeasure R] (hR : ∀ᵐ x ∂R, x ∈ Set.Icc (0 : ℝ) 1) :
      |∫ x, f x ∂R - ∫ x, g x ∂R| ≤ 1 / (2 * k) := by
    rw [← integral_sub (.of_mem_Icc 0 1 hf.1.aemeasurable (hR.mono hf.2.1)) (hgint R),
      ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (hR.mono hfg)).trans_eq
      (by rw [probReal_univ, mul_one])
  have hgPQ : |∫ x, g x ∂P - ∫ x, g x ∂Q| ≤ δ := by
    rw [hgR P, hgR Q, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ 1 / (k : ℝ) * δ) fun j hj ↦ ?_).trans ?_)
    · have hj' : j < k - 1 := Finset.mem_range.1 hj
      rw [← mul_sub, abs_mul, abs_sub_comm (Q.real _)]
      refine mul_le_mul ((hlip _ (hmid (j + 1) (by omega)) _ (hmid j (by omega))).trans_eq ?_)
        (h j hj') (abs_nonneg _) (by positivity)
      rw [← sub_div, abs_div, abs_of_pos hk']
      push_cast
      rw [show (j : ℝ) + 1 + 1 / 2 - (j + 1 / 2) = 1 by ring, abs_one]
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, mul_one_div]
      refine mul_le_of_le_one_left hδ ((div_le_one hk').2 ?_)
      exact_mod_cast Nat.sub_le k 1
  have hsum : (1 : ℝ) / (2 * k) + 1 / (2 * k) = 1 / k := by field_simp; ring
  have hP' := abs_le.1 (hdist P hP)
  have hQ' := abs_le.1 (hdist Q hQ)
  have hPQ' := abs_le.1 hgPQ
  exact abs_le.2 ⟨by linarith [hP'.1, hQ'.2, hPQ'.1], by linarith [hP'.2, hQ'.1, hPQ'.2]⟩

section Concentration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {P : ProbabilityMeasure ℝ}
  {X : ℕ → Ω → ℝ}

/-- [INC-P013, proof of Lemma `lem:w1-emp`(b), Step 3] With `k = ⌈2/ϱ⌉`, the empirical law of
`n ≥ 1` i.i.d. draws is at distance at least `ϱ` in `W₁` with probability at most
`2 (k - 1) e^{-n ϱ²/2}`. -/
lemma measure_le_unitIpm_empirical_le [IsProbabilityMeasure μ] (hP : P ∈ unitIntervalLaws)
    (hX : ∀ i, Measurable (X i)) (hlaw : ∀ i, μ.map (X i) = P) (hind : iIndepFun X μ) {ϱ : ℝ}
    (hϱ : 0 < ϱ) {n : ℕ} (hn : 1 ≤ n) :
    μ {ω | ϱ ≤ unitIpm unitW1Class
        ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (X i ω)) P} ≤
      ENNReal.ofReal (2 * ((⌈2 / ϱ⌉₊ - 1 : ℕ) : ℝ) *
        Real.exp (-(2 * (n : ℝ) * (ϱ / 2) ^ 2))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set k := ⌈2 / ϱ⌉₊
  have hk : 1 ≤ k := Nat.ceil_pos.2 (by positivity)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hkϱ : 1 / (k : ℝ) ≤ ϱ / 2 := by
    rw [one_div_le hk' (by positivity), one_div_div]
    exact Nat.le_ceil _
  set u : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1) / k
  set Z : ℕ → ℕ → Ω → ℝ := fun j i ω ↦ (Set.Iic (u j)).indicator 1 (X i ω)
  have hφ (j : ℕ) : Measurable ((Set.Iic (u j)).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator measurableSet_Iic
  -- Hoeffding's inequality at each point of the grid
  have hhoeff (j : ℕ) : μ {ω | n * (ϱ / 2) ≤
      |∑ i ∈ Finset.range n, (Z j i ω - (P : Measure ℝ).real (Set.Iic (u j)))|} ≤
      ENNReal.ofReal (2 * Real.exp (-(2 * (n : ℝ) * (ϱ / 2) ^ 2))) := by
    refine (measure_mul_le_abs_sum_range_sub_le (Z := Z j)
      (hind.comp (fun _ ↦ (Set.Iic (u j)).indicator 1) fun _ ↦ hφ j)
      (fun i ↦ ((hφ j).comp (hX i)).aemeasurable)
      (fun i ↦ .of_forall fun ω ↦ ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _,
        Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _⟩) (fun i ↦ ?_) hn
      (by positivity)).trans_eq ?_
    · rw [← integral_indicator_one measurableSet_Iic, ← hlaw i,
        integral_map (hX i).aemeasurable (hφ j).aestronglyMeasurable]
    · rw [← Real.exp_natCast_mul]
      ring_nf
  have hIcc : ∀ᵐ ω ∂μ, ∀ i, X i ω ∈ Set.Icc (0 : ℝ) 1 := ae_all_iff.2 fun i ↦
    ae_of_ae_map (hX i).aemeasurable (by rw [hlaw i]; exact mem_unitIntervalLaws_iff.1 hP)
  calc _ ≤ μ (⋃ j ∈ Finset.range (k - 1), {ω | n * (ϱ / 2) ≤
        |∑ i ∈ Finset.range n, (Z j i ω - (P : Measure ℝ).real (Set.Iic (u j)))|}) := by
        refine measure_mono_ae (hIcc.mono fun ω hω hle ↦ ?_)
        by_contra hcon
        simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and,
          Set.mem_ofPred_eq, not_le] at hcon
        obtain ⟨hprob, hsupp⟩ := P000.empirical_mem_unitLaws hn fun i _ ↦ hω i
        -- the largest difference at the points of the grid is less than `ϱ / 2`
        have hF (j : ℕ) (hj : j < k - 1) :
            |((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (X i ω)).real (Set.Iic (u j)) -
              (P : Measure ℝ).real (Set.Iic (u j))| < ϱ / 2 := by
          have h := hcon j hj
          rw [← integral_indicator_one measurableSet_Iic, P000.integral_empirical]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
          rw [show (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Set.Iic (u j)).indicator 1 (X i ω) -
              (P : Measure ℝ).real (Set.Iic (u j)) = (∑ i ∈ Finset.range n, Z j i ω -
                n * (P : Measure ℝ).real (Set.Iic (u j))) / n by
            simp only [Z]; field_simp, abs_div, abs_of_pos hn', div_lt_iff₀' hn']
          exact h
        -- so is some `δ < ϱ / 2`
        obtain ⟨δ, hδ0, hδ, hFδ⟩ : ∃ δ, 0 ≤ δ ∧ δ < ϱ / 2 ∧ ∀ j < k - 1,
            |((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (X i ω)).real (Set.Iic (u j)) -
              (P : Measure ℝ).real (Set.Iic (u j))| ≤ δ := by
          rcases (Finset.range (k - 1)).eq_empty_or_nonempty with h0 | hne
          · refine ⟨0, le_rfl, by positivity, fun j hj ↦ ?_⟩
            rw [← Finset.mem_range, h0] at hj
            exact absurd hj (Finset.notMem_empty j)
          · obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.range (k - 1)) (fun j ↦
              |((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (X i ω)).real
                (Set.Iic (u j)) - (P : Measure ℝ).real (Set.Iic (u j))|) hne
            exact ⟨_, abs_nonneg _, hF j₀ (Finset.mem_range.1 hj₀), fun j hj ↦
              hmax j (Finset.mem_range.2 hj)⟩
        have hW := unitIpm_unitW1Class_le_of_forall_Iic hsupp (mem_unitIntervalLaws_iff.1 hP) hk
          hδ0 hFδ
        have hle' : ϱ ≤ _ := hle
        linarith
    _ ≤ ∑ j ∈ Finset.range (k - 1), ENNReal.ofReal
          (2 * Real.exp (-(2 * (n : ℝ) * (ϱ / 2) ^ 2))) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hhoeff j)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        ring_nf

end Concentration

/-- [INC-P013, Lemma `lem:w1-emp`(a); Lemma `lem:w1-emp`(b)] Rounding a sample moves its empirical
law by at most `1/M` in `W₁`, and the empirical law of an i.i.d. sample concentrates around its law
in `W₁`. -/
theorem w1_empirical :
    (∀ (x w : ℕ → ℝ), (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → (∀ i, w i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ M n : ℕ, 1 ≤ M → 1 ≤ n →
        unitIpm unitW1Class
          ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (roundPoint M (x i) (w i)))
          ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (x i)) ≤ 1 / (M : ℝ)) ∧
    ∀ {Ω : Type*} {_mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
      {P : ProbabilityMeasure ℝ}, P ∈ unitIntervalLaws →
      ∀ {X : ℕ → Ω → ℝ}, (∀ i, Measurable (X i)) → (∀ i, μ.map (X i) = P) → iIndepFun X μ →
      ∀ ϱ ∈ Set.Ioc (0 : ℝ) 1,
        (∀ n : ℕ, 1 ≤ n →
          μ {ω | ϱ ≤ unitIpm unitW1Class
              ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, Measure.dirac (X i ω)) P} ≤
            ENNReal.ofReal (8 / ϱ * Real.exp (-(n * ϱ ^ 2 / 2)))) ∧
        ∑' n : ℕ, μ {ω | ϱ ≤ unitIpm unitW1Class
            (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), Measure.dirac (X i ω)) P} ≤
          ENNReal.ofReal (16 / ϱ ^ 3) := by
  refine ⟨fun x w hx hw M n hM hn ↦ ?_, fun hP X hX hlaw hind ϱ hϱ ↦ ?_⟩
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    refine Real.iSup_le (fun ⟨f, hf⟩ ↦ ?_) (by positivity)
    dsimp only
    rw [P000.integral_empirical n (fun i ↦ roundPoint M (x i) (w i)), P000.integral_empirical,
      ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hn'),
      inv_mul_le_iff₀ hn']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    have h := hf.2.2.dist_le_mul _
      (mem_Icc_of_mem_unitGrid M (roundPoint_mem_unitGrid M (x i) (w i))) _ (hx i)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
    exact h.trans (abs_roundPoint_sub_le_of_mem_Icc hM (hx i) (hw i))
  have hϱ0 : 0 < ϱ := hϱ.1
  have hk : ((⌈2 / ϱ⌉₊ - 1 : ℕ) : ℝ) ≤ 2 / ϱ := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2 / ϱ by positivity)
    rw [Nat.cast_sub (Nat.ceil_pos.2 (by positivity)), Nat.cast_one]
    linarith
  refine ⟨fun n hn ↦ (measure_le_unitIpm_empirical_le hP hX hlaw hind hϱ0 hn).trans
    (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have h1 : 2 * ((⌈2 / ϱ⌉₊ - 1 : ℕ) : ℝ) ≤ 8 / ϱ := by
      have : 8 / ϱ = 4 * (2 / ϱ) := by ring
      have : 0 < 2 / ϱ := by positivity
      linarith
    rw [show -(2 * (n : ℝ) * (ϱ / 2) ^ 2) = -(n * ϱ ^ 2 / 2) by ring]
    gcongr
  · refine (tsum_le_tsum fun n ↦
      measure_le_unitIpm_empirical_le hP hX hlaw hind hϱ0 (Nat.le_add_left 1 n)).trans ?_
    rw [P005.tsum_two_mul_exp_le (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : ϱ ^ 2 / 2 ≤ Real.exp (2 * (ϱ / 2) ^ 2) - 1 := by
      linarith [Real.add_one_le_exp (2 * (ϱ / 2) ^ 2)]
    calc 2 * ((⌈2 / ϱ⌉₊ - 1 : ℕ) : ℝ) / (Real.exp (2 * (ϱ / 2) ^ 2) - 1)
        ≤ 2 * (2 / ϱ) / (ϱ ^ 2 / 2) := by gcongr
      _ = 8 / ϱ ^ 3 := by field_simp; ring
      _ ≤ 16 / ϱ ^ 3 := by gcongr; norm_num

end Incognita.P013
