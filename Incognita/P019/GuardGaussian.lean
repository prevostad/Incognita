/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Moments.SubGaussianPi
public import Incognita.P019.RegularPairs
public import Incognita.StochasticBandits.LocalFamily
public import Incognita.StochasticBandits.Minimax

/-! # P019, `prop:guards`(b): the Gaussian laws have a guard and are fragile

* The guard is `Ψ(y; z) = n` if the mean of `y` is smaller than the mean of `z`, and `0` otherwise
  (`exists_meanStatistic`). (G1) and the event of (G2) are Hoeffding's inequality for the Gaussian
  laws (`measureReal_pi_gaussian_le`).
* In (G2), `R' = 𝒩(r', s)` for `R = 𝒩(r, s)`, with `r'` the middle of `m(Q)` and `r`
  (`reserve_gaussian`).
* The class is fragile because of the laws `P_i = 𝒩(-1, e^{-2i})` (`isFragile_gaussianLaws`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter LMLExplore.Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

open scoped ENNReal NNReal Topology

namespace Incognita.P019

/-- The statistic of the proof of [INC-P019, Proposition `prop:guards`(b)]: the size `n` of the
first sample if its mean is smaller than that of the second one, and `0` otherwise. -/
lemma exists_meanStatistic : ∃ Ψ : TwoSampleStatistic, ∀ (n n' : ℕ) (y : Fin n → ℝ)
    (z : Fin n' → ℝ), Ψ n n' y z = if (∑ i, y i) / n < (∑ i, z i) / n' then (n : ℝ≥0) else 0 :=
  ⟨⟨fun n n' y z ↦ if (∑ i, y i) / n < (∑ i, z i) / n' then (n : ℝ≥0) else 0, fun n n' ↦
    Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) measurable_const
      measurable_const⟩, fun _ _ _ _ ↦ rfl⟩

/-- Hoeffding's inequality for the mean of `n` independent variables of law `𝒩(m, v)`, on each side
(`s = 1` and `s = -1`). -/
lemma measureReal_pi_gaussian_le (m : ℝ) (v : ℝ≥0) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal m v).real {y | δ ≤ s * ((∑ i, y i) / n - m)} ≤
      Real.exp (-(δ ^ 2 / (2 * v) * n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := hasSubgaussianMGF_gaussianReal m v
  rw [integral_id_gaussianReal] at h
  have hX : HasSubgaussianMGF (fun x : ℝ ↦ s * (x - m)) v (gaussianReal m v) := by
    rcases hs with rfl | rfl
    · simpa only [one_mul] using h
    · refine h.neg.congr (.of_forall fun x ↦ ?_)
      simp
  convert measureReal_pi_sum_ge_le hX n hδ using 2
  ext y
  have : ∑ i, s * (y i - m) = n * (s * ((∑ i, y i) / n - m)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
    field_simp
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, this, mul_le_mul_iff_right₀ hn0]

/-- The exponential bounds are of the form asked by (G1): for `b > 0` there is `C > 0` with
`2 e^{-b n} ≤ C exp(-n^{1/C})` for every `n ≥ 1`. -/
lemma exists_two_mul_exp_neg_le {b : ℝ} (hb : 0 < b) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    2 * Real.exp (-(b * n)) ≤ C * Real.exp (-(n : ℝ) ^ (1 / C)) := by
  have he := Real.add_one_le_exp (1 : ℝ)
  have hb' : 0 < 1 / b := by positivity
  set C := 1 / b + 2 * Real.exp 1 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun n hn ↦ ?_⟩
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ (1 / C) ≤ 1 + b * n := by
    have h1 := rpow_one_add_le_one_add_mul_self (s := (n : ℝ) - 1) (by linarith)
      (p := 1 / C) (by positivity) (by rw [div_le_one hC0]; linarith)
    have h2 : 1 / C ≤ b := by
      rw [one_div_le hC0 hb]
      linarith
    have h3 : 1 / C * ((n : ℝ) - 1) ≤ b * n :=
      mul_le_mul h2 (by linarith) (by linarith) hb.le
    rw [add_sub_cancel] at h1
    linarith
  calc 2 * Real.exp (-(b * n)) = 2 * Real.exp 1 * Real.exp (-(1 + b * n)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ C * Real.exp (-(n : ℝ) ^ (1 / C)) := by
      gcongr
      linarith

/-- **(G1)** for the Gaussian laws, with the constant `1` [INC-P019, proof of Proposition
`prop:guards`(b)]. -/
lemma detects_gaussian {Ψ : TwoSampleStatistic} (hΨ : ∀ (n n' : ℕ) (y : Fin n → ℝ)
    (z : Fin n' → ℝ), Ψ n n' y z = if (∑ i, y i) / n < (∑ i, z i) / n' then (n : ℝ≥0) else 0)
    {m u : ℝ} {v w : ℝ≥0} (hv : 0 < v) (hw : 0 < w) (hmu : m < u) :
    Ψ.Detects (gaussianReal m v) (gaussianReal u w) 1 := by
  set δ := (u - m) / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  have hv0 : (0 : ℝ) < v := hv
  have hw0 : (0 : ℝ) < w := hw
  set b := min (δ ^ 2 / (2 * v)) (δ ^ 2 / (2 * w)) with hb
  have hb0 : 0 < b := lt_min (by positivity) (by positivity)
  obtain ⟨C, hC0, hC⟩ := exists_two_mul_exp_neg_le hb0
  refine ⟨one_pos, C, hC0, fun n n' hn hnn' ↦ ?_⟩
  have hnn : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
  have hsub : {x : (Fin n → ℝ) × (Fin n' → ℝ) | (Ψ n n' x.1 x.2 : ℝ) < 1 * n} ⊆
      {y | δ ≤ 1 * ((∑ i, y i) / n - m)} ×ˢ Set.univ ∪
        Set.univ ×ˢ {z | δ ≤ -1 * ((∑ i, z i) / n' - u)} := by
    rintro ⟨y, z⟩ h
    by_contra hout
    simp only [Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, true_and,
      not_or, not_le] at hout
    have h : (Ψ n n' y z : ℝ) < 1 * n := h
    rw [hΨ, ite_eq_left (by linarith [hout.1, hout.2])] at h
    simp at h
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (le_trans ?_ (hC n hn)))
  rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ, mul_one, one_mul,
    two_mul]
  refine add_le_add ((measureReal_pi_gaussian_le m v hn hδ0.le (Or.inl rfl)).trans ?_)
    ((measureReal_pi_gaussian_le u w (hn.trans hnn') hδ0.le (Or.inr rfl)).trans ?_)
  · gcongr
    exact min_le_left _ _
  · gcongr
    exact min_le_right _ _

/-- **(G2)** for the Gaussian laws [INC-P019, proof of Proposition `prop:guards`(b)]: for
`R = 𝒩(r, s)` and `Q = 𝒩(u, w)` with `u < r`, the law `R'` is `𝒩((r + u) / 2, s)`. -/
lemma reserve_gaussian {Ψ : TwoSampleStatistic} (hΨ : ∀ (n n' : ℕ) (y : Fin n → ℝ)
    (z : Fin n' → ℝ), Ψ n n' y z = if (∑ i, y i) / n < (∑ i, z i) / n' then (n : ℝ≥0) else 0)
    {r u : ℝ} {s w : ℝ≥0} (hs : 0 < s) (hw : 0 < w) (hur : u < r) :
    ∃ R' ∈ gaussianLaws, u < R'[id] ∧ ∃ f : ℝ → ℝ, Measurable f ∧ (∀ y, 0 < f y) ∧
      R' = (gaussianReal r s).withDensity (fun y ↦ ENNReal.ofReal (f y)) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ n' : ℕ, 1 ≤ n' → ∃ A : Set (Fin n' → ℝ), MeasurableSet A ∧
        1 - η⁻¹ * Real.exp (-(η * n')) ≤ (Measure.pi fun _ : Fin n' ↦ gaussianReal u w).real A ∧
        ∀ z ∈ A, ∀ n : ℕ, 1 ≤ n → ∀ y : Fin n → ℝ,
          η * Real.exp (η * Ψ n n' y z) ≤ ∏ i, f (y i) ∨ Ψ n n' y z = 0 := by
  have hs0 : (0 : ℝ) < s := hs
  have hw0 : (0 : ℝ) < w := hw
  have hd : 0 < r - u := sub_pos.2 hur
  set t := (r + u) / 2 with ht
  -- `δ` is half the distance from `u` to `t`
  set δ := (r - u) / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  set κ := (r - u) ^ 2 / (4 * s) with hκ
  have hκ0 : 0 < κ := by positivity
  set η := min (1 / 4) (min (δ ^ 2 / (2 * w)) κ) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (lt_min (by positivity) hκ0)
  have hη1 : η ≤ 1 / 4 := min_le_left _ _
  have hη2 : η ≤ δ ^ 2 / (2 * w) := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ κ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨gaussianReal t s, gaussianReal_mem_gaussianLaws t hs, ?_,
    fun y ↦ Real.exp ((t - r) * (y - (r + t) / 2) / s), by fun_prop, fun _ ↦ Real.exp_pos _,
    (LMLExplore.withDensity_ofReal_exp_gaussianReal r t hs.ne').symm, η, hη0, hη1, fun n' hn' ↦
    ⟨{z | δ ≤ 1 * ((∑ i, z i) / n' - u)}ᶜ,
      (measurableSet_le measurable_const (by fun_prop)).compl, ?_, fun z hz n hn y ↦ ?_⟩⟩
  · have h : (gaussianReal t s)[id] = t := integral_id_gaussianReal
    rw [h]
    linarith
  · rw [probReal_compl_eq_one_sub (measurableSet_le measurable_const (by fun_prop))]
    refine sub_le_sub_left ((measureReal_pi_gaussian_le u w hn' hδ0.le (Or.inl rfl)).trans ?_) 1
    have h1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη0).2 (by linarith)
    calc Real.exp (-(δ ^ 2 / (2 * w) * n')) ≤ 1 * Real.exp (-(η * n')) := by
          rw [one_mul]
          gcongr
      _ ≤ η⁻¹ * Real.exp (-(η * n')) := by gcongr
  · rw [hΨ]
    split_ifs with hyz
    · left
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hz : (∑ i, z i) / n' < u + δ := by
        have : 1 * ((∑ i, z i) / n' - u) < δ := not_le.1 hz
        linarith
      have hy : ∑ i, y i ≤ (u + δ) * n := ((div_lt_iff₀ hn0).1 (hyz.trans hz)).le
      have hsum : ∑ i, (t - r) * (y i - (r + t) / 2) / s =
          (r - t) / s * ((r + t) / 2 * n - ∑ i, y i) := by
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib]
        simp
        ring
      have hκn : κ * n ≤ (r - t) / s * ((r + t) / 2 * n - ∑ i, y i) := by
        have h1 : κ * n = (r - t) / s * ((r + t) / 2 * n - (u + δ) * n) := by
          rw [hκ, ht, hδ]
          field_simp
          ring
        rw [h1]
        have h2 : 0 ≤ (r - t) / s := div_nonneg (by linarith) hs0.le
        gcongr
      rw [← Real.exp_sum, hsum]
      calc η * Real.exp (η * ((n : ℝ≥0) : ℝ)) ≤ 1 * Real.exp (κ * n) := by
            rw [NNReal.coe_natCast]
            gcongr
            linarith
        _ ≤ _ := by
          rw [one_mul]
          exact Real.exp_le_exp.2 hκn
    · exact Or.inr rfl

/-- The Gaussian laws of positive variance are a fragile class [INC-P019, proof of Proposition
`prop:guards`(b)]: `Q = G = 𝒩(0, 1)`, `P^± = 𝒩(±1, 1)` and `P_i = 𝒩(-1, e^{-2i})`, for which
`𝒦(P_i, 0) ≥ i` and `KL(P_i, P^±) ≤ i + 2`. -/
lemma isFragile_gaussianLaws : IsFragile gaussianLaws := by
  have hmean (x : ℝ) (v : ℝ≥0) : (gaussianReal x v)[id] = x := integral_id_gaussianReal
  set v : ℕ → ℝ≥0 := fun i ↦ ⟨Real.exp (-(2 * i)), (Real.exp_pos _).le⟩ with hv
  have hv0 (i : ℕ) : 0 < v i := Real.exp_pos _
  have hvr (i : ℕ) : (v i : ℝ) = Real.exp (-(2 * i)) := rfl
  have hlow (i : ℕ) : ENNReal.ofReal i ≤ dInf gaussianLaws (gaussianReal (-1) (v i)) 0 := by
    rw [(regular_gaussian (hv0 i) (by norm_num : (-1 : ℝ) < 0)).2, hvr]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 2 * (i : ℝ) ≤ Real.log (1 + (0 - -1) ^ 2 / Real.exp (-(2 * i))) := by
      rw [Real.le_log_iff_exp_le (by positivity), Real.exp_neg]
      norm_num
    linarith
  have hup (i : ℕ) {x : ℝ} (hx : (-1 - x) ^ 2 ≤ 4) :
      klDiv (gaussianReal (-1) (v i)) (gaussianReal x 1) ≤ ENNReal.ofReal (i + 2) := by
    rw [LMLExplore.klDiv_gaussianReal_gaussianReal (hv0 i).ne' one_ne_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.exp (-(2 * (i : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    rw [NNReal.coe_one, one_div, Real.log_inv, hvr, Real.log_exp, div_one]
    linarith
  have hratio {x : ℝ} (hx : (-1 - x) ^ 2 ≤ 4) :
      limsup (fun i ↦ klDiv (gaussianReal (-1) (v i)) (gaussianReal x 1) /
        dInf gaussianLaws (gaussianReal (-1) (v i)) 0) atTop ≤ 1 := by
    have hlim : Tendsto (fun i : ℕ ↦ ENNReal.ofReal (((i : ℝ) + 2) / i)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun i : ℕ ↦ 1 + 2 / (i : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 2)
      have h2 := ENNReal.tendsto_ofReal h1
      rw [add_zero, ENNReal.ofReal_one] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with i hi
      have : (i : ℝ) ≠ 0 := by positivity
      congr 1
      field_simp
    rw [← hlim.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.div_le_div (hup i hx) (hlow i)
  refine ⟨gaussianReal 0 1, gaussianReal_mem_gaussianLaws 0 one_pos, gaussianReal (-1) 1,
    gaussianReal_mem_gaussianLaws _ one_pos, gaussianReal 1 1,
    gaussianReal_mem_gaussianLaws _ one_pos, by rw [hmean, hmean]; norm_num,
    by rw [hmean, hmean]; norm_num, ⟨gaussianReal 0 1, inferInstance,
      LMLExplore.klDiv_gaussianReal_gaussianReal_ne_top one_ne_zero one_ne_zero,
      LMLExplore.klDiv_gaussianReal_gaussianReal_ne_top one_ne_zero one_ne_zero⟩,
    fun i ↦ gaussianReal (-1) (v i), fun i ↦ ⟨gaussianReal_mem_gaussianLaws _ (hv0 i), ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · rw [hmean, hmean]
    norm_num
  · rw [hmean]
    exact (regular_gaussian (hv0 i) (by norm_num)).1.dInf_ne_top
  · rw [hmean]
    exact tendsto_nhds_top_mono
      (ENNReal.tendsto_ofReal_atTop.comp tendsto_natCast_atTop_atTop) (.of_forall hlow)
  · rw [hmean]
    exact hratio (by norm_num)
  · rw [hmean]
    exact hratio (by norm_num)

/-- [INC-P019, Proposition `prop:guards`(b)] The Gaussian laws of positive variance have a guard,
and form a fragile class. -/
theorem guard_gaussian :
    (∃ Ψ : TwoSampleStatistic, IsGuard gaussianLaws Ψ) ∧ IsFragile gaussianLaws := by
  obtain ⟨Ψ, hΨ⟩ := exists_meanStatistic
  have hmean (x : ℝ) (v : ℝ≥0) : (gaussianReal x v)[id] = x := integral_id_gaussianReal
  refine ⟨⟨Ψ, ?_, ?_, ?_⟩, isFragile_gaussianLaws⟩
  · rintro _ ⟨m, v, hv, rfl⟩ _ ⟨u, w, hw, rfl⟩ h
    rw [hmean, hmean] at h
    rw [hmean]
    exact (regular_gaussian hv h).1.dInf_ne_top
  · rintro _ ⟨m, v, hv, rfl⟩ _ ⟨u, w, hw, rfl⟩ h
    rw [hmean, hmean] at h
    exact ⟨1, detects_gaussian hΨ hv hw h⟩
  · rintro _ ⟨r, s, hs, rfl⟩ _ ⟨u, w, hw, rfl⟩ h
    rw [hmean, hmean] at h
    rw [hmean]
    exact reserve_gaussian hΨ hs hw h

end Incognita.P019
