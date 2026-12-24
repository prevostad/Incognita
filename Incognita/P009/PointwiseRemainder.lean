/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.RoundLevel

/-! # P009, `lem:3-pointwise`: the pointwise remainder of `UCB-A`

The proof of the frozen statement [INC-P009, Lemma `lem:3-pointwise`] from `lem:decomposition`, as
in the paper:

* `cdf_neg_add_le_mul_exp`: (F1), `Φ̄(b + x) ≤ Φ̄(b) e^{-bx}`, by a shift of the Gaussian density;
* `lintegral_crossing_margin_le`: Steps 2 and 3 for one count `s`. The anytime failure (boundary
  `b_s`, walk up to `s`) and the final failure (boundary `b_T`, walk up to `T - 1`) are the same
  bound, for a boundary `b ≤ B = b_T` and a walk up to `m`: the margin `Δ - (Z + b) / √s` is at
  least `Δ / 2`, or `Z > √s Δ / 2 - b`;
* `ucba_pointwise_remainder`: the frozen statement.
-/

@[expose] public section

open MeasureTheory Finset

open ProbabilityTheory (gaussianReal gaussianPDF gaussianPDFReal cdf HasLaw iIndepFun)

open scoped ENNReal

namespace Incognita.P009

/-- [INC-P009, proof of Lemma `lem:3-pointwise`, (F1)] `Φ̄(b + x) ≤ Φ̄(b) e^{-bx}` for `x ≥ 0`: the
density of `𝒩(-x, 1)` at `z ≥ b` is at most `e^{-bx} φ(z)`. The paper's `b ≥ 0` is not used. -/
lemma cdf_neg_add_le_mul_exp (b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    cdf (gaussianReal 0 1) (-(b + x)) ≤ cdf (gaussianReal 0 1) (-b) * Real.exp (-(b * x)) := by
  have hcdf : ∀ μ y : ℝ, (gaussianReal μ 1).real (Set.Ici y) = cdf (gaussianReal 0 1) (μ - y) := by
    intro μ y
    rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf μ one_ne_zero]
    simp
  have hle : gaussianReal (-x) 1 (Set.Ici b) ≤
      ENNReal.ofReal (Real.exp (-(b * x))) * gaussianReal 0 1 (Set.Ici b) := by
    rw [ProbabilityTheory.gaussianReal_apply _ one_ne_zero,
      ProbabilityTheory.gaussianReal_apply _ one_ne_zero,
      ← lintegral_const_mul _ (ProbabilityTheory.measurable_gaussianPDF 0 1)]
    refine setLIntegral_mono (by fun_prop) fun z hz ↦ ?_
    have hz : b ≤ z := hz
    rw [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDF,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one]
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_right hz hx, sq_nonneg x]
  have h := ENNReal.toReal_mono (by finiteness) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ← measureReal_def,
    ← measureReal_def, hcdf, hcdf, mul_comm] at h
  rwa [neg_add', ← neg_add_eq_sub, add_comm, ← sub_eq_add_neg, ← zero_sub b, sub_right_comm,
    zero_sub]

/-- [INC-P009, proof of Lemma `lem:3-pointwise`, Steps 2 and 3] The failure of the optimal arm at
the count `s`, for a boundary `0 < b ≤ B` and a walk up to `m ≥ 1`: with `Z ∼ 𝒩(0, 1)`,
`E[1{Z < √s Δ - B} P(∃ n ≤ m, S_n ≤ -(Δ - (Z + b) / √s) n - b √n)]` is at most
`Φ̄(b) e^{-bΔ/2} h₁(bΔ) + Φ̄(√s Δ / 2 - b) p*(b, m)`, `h₁(x) = 1 + 4/x + 8/x²`. -/
lemma lintegral_crossing_margin_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (hξind : iIndepFun ξ P) {b B Δ : ℝ} (hb : 0 < b)
    (hbB : b ≤ B) (hΔ : 0 < Δ) {s m : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) :
    ∫⁻ z, (Set.Iio (√(s : ℝ) * Δ - B)).indicator (fun z ↦
        P {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ ∑ i ∈ range n, ξ i ω ≤
          -(Δ - (z + b) / √(s : ℝ)) * n - b * √(n : ℝ)}) z ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (cdf (gaussianReal 0 1) (-b) * Real.exp (-(b * Δ / 2)) *
          (1 + 4 / (b * Δ) + 8 / (b * Δ) ^ 2) +
        cdf (gaussianReal 0 1) (-(√(s : ℝ) * Δ / 2 - b)) *
          ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
            cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))) := by
  set p := ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
    cdf (gaussianReal 0 1) (-(b / √(1 + (η : ℝ))))
  set A := cdf (gaussianReal 0 1) (-b) * Real.exp (-(b * Δ / 2)) *
    (1 + 4 / (b * Δ) + 8 / (b * Δ) ^ 2)
  have hp0 : 0 ≤ p := pstar_nonneg b m
  have hΦ0 := ProbabilityTheory.cdf_nonneg (gaussianReal 0 1) (-b)
  have hA0 : 0 ≤ A := by positivity
  have hrs : 0 < √(s : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hs)
  have hw : 0 < b * (Δ / 2) := by positivity
  -- the union bound at the margin `Δ / 2`
  have hunion : P {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ ∑ i ∈ range n, ξ i ω ≤
      -(Δ / 2) * n - b * √(n : ℝ)} ≤ ENNReal.ofReal A := by
    obtain ⟨hsum, h1, -⟩ := crossing_drift hξ hξind hb (half_pos hΔ) hm
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    obtain ⟨hs2, h2⟩ := tsum_exp_neg_mul_sqrt_le hw
    have hterm : ∀ n : ℕ, cdf (gaussianReal 0 1) (-(b + Δ / 2 * √((n : ℝ) + 1))) ≤
        cdf (gaussianReal 0 1) (-b) * Real.exp (-(b * (Δ / 2) * √((n : ℝ) + 1))) := fun n ↦ by
      rw [mul_assoc]
      exact cdf_neg_add_le_mul_exp b (by positivity)
    calc _ ≤ ∑' n : ℕ, cdf (gaussianReal 0 1) (-b) *
          Real.exp (-(b * (Δ / 2) * √((n : ℝ) + 1))) := hsum.tsum_le_tsum hterm (hs2.mul_left _)
      _ ≤ cdf (gaussianReal 0 1) (-b) * (Real.exp (-(b * (Δ / 2))) *
          (1 + 2 * (1 + b * (Δ / 2)) / (b * (Δ / 2)) ^ 2)) := by
          rw [tsum_mul_left]; gcongr
      _ = A := by
          simp only [A]
          rw [mul_div_assoc b Δ 2, mul_assoc]
          congr 2
          field_simp
          ring
  have htail : gaussianReal 0 1 (Set.Ioi (√(s : ℝ) * Δ / 2 - b)) =
      ENNReal.ofReal (cdf (gaussianReal 0 1) (-(√(s : ℝ) * Δ / 2 - b))) := by
    rw [← ofReal_measureReal (measure_ne_top _ _),
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
    congr 2
    simp
  calc _ ≤ ∫⁻ z, (ENNReal.ofReal A + (Set.Ioi (√(s : ℝ) * Δ / 2 - b)).indicator
          (fun _ ↦ ENNReal.ofReal p) z) ∂gaussianReal 0 1 := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : z ∈ Set.Iio (√(s : ℝ) * Δ - B)
        swap
        · rw [Set.indicator_of_notMem hz]; exact zero_le
        rw [Set.indicator_of_mem hz]
        have hzB := Set.mem_Iio.1 hz
        by_cases hlarge : z ∈ Set.Ioi (√(s : ℝ) * Δ / 2 - b)
        · -- `Z` is large: the maximal bound `p*`, the margin being positive
          rw [Set.indicator_of_mem hlarge]
          refine le_add_left ((measure_mono ?_).trans (crossing_sqrt hξm hξ hξind hb hm))
          rintro ω ⟨n, hn, hnm, hle⟩
          refine ⟨n, hn, hnm, hle.trans ?_⟩
          have hγ : 0 ≤ Δ - (z + b) / √(s : ℝ) := by
            rw [sub_nonneg, div_le_iff₀ hrs]; linarith
          have := mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) n)
          linarith
        · -- the margin is at least `Δ / 2`
          refine le_add_right ((measure_mono ?_).trans hunion)
          rintro ω ⟨n, hn, hnm, hle⟩
          refine ⟨n, hn, hnm, hle.trans ?_⟩
          have hγ : Δ / 2 ≤ Δ - (z + b) / √(s : ℝ) := by
            have : (z + b) / √(s : ℝ) ≤ Δ / 2 := by
              rw [div_le_iff₀ hrs]
              have := not_lt.1 hlarge
              linarith
            linarith
          have := mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) n)
          linarith
    _ = ENNReal.ofReal A +
          ENNReal.ofReal p * gaussianReal 0 1 (Set.Ioi (√(s : ℝ) * Δ / 2 - b)) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_const measurableSet_Ioi]
    _ = _ := by
        rw [htail, ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_add hA0
          (mul_nonneg hp0 (ProbabilityTheory.cdf_nonneg _ _)), mul_comm p]

/-- [INC-P009, Lemma `lem:3-pointwise`] `UCB-A` with a non-decreasing level `ℓ(t) > 0`,
`b_t = √(2 ℓ(t))`: for every Gaussian instance, every sub-optimal arm `a` of gap `Δ` and every
`T ≥ 2`, `𝒦_inf (E N_a(T) - 1) ≤ ℓ(T) + 1/2 + R_T(Δ)`, where the remainder `R_T(Δ)` keeps the
factor `e^{-b_s Δ / 2}` of the failures at a fixed gap. -/
theorem ucba_pointwise_remainder {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (ℓ : ℕ → ℝ) (hℓ : ∀ t, 1 ≤ t → 0 < ℓ t) (hmono : ∀ t t', 1 ≤ t → t ≤ t' → ℓ t ≤ ℓ t')
    (alg : Learning.Algorithm Unit α ℝ)
    (halg : Incognita.StochasticBandits.IsIndexPolicy alg
      (Incognita.StochasticBandits.gaussianIndex fun t _ ↦ ℓ t))
    (θ : α → ℝ) (a : α) (ha : θ a < ⨆ k, θ k) {T : ℕ} (hT : 2 ≤ T) :
    let Δ := (⨆ k, θ k) - θ a
    let b : ℕ → ℝ := fun t ↦ √(2 * ℓ t)
    let h₁ : ℝ → ℝ := fun x ↦ 1 + 4 / x + 8 / x ^ 2
    let Φbar : ℝ → ℝ := fun x ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-x)
    let pstar : ℝ → ℕ → ℝ := fun x m ↦
      ⨅ η : Set.Ioi (0 : ℝ), 2 * (⌊Real.log m / Real.log (1 + (η : ℝ))⌋₊ + 1) *
        Φbar (x / √(1 + (η : ℝ)))
    let R : ℝ := Δ ^ 2 / 2 * ∑ s ∈ Finset.Ico 1 T,
        (Φbar (b s) * Real.exp (-(b s * Δ / 2)) * h₁ (b s * Δ) +
          Φbar (√(s : ℝ) * Δ / 2 - b s) * pstar (b s) s) +
      Δ ^ 2 / 2 * T * Φbar (b T) * Real.exp (-(b T * Δ / 2)) * h₁ (b T * Δ) +
      2 * (b T ^ 2 + 1) * pstar (b T) (T - 1)
    (Incognita.StochasticBandits.expFamilyKinf (ProbabilityTheory.gaussianReal 0 1) θ a).toReal *
        (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
          ∂(Learning.trajMeasure alg (Learning.Environment.bandit
            (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1)
              θ))) - 1) ≤
      ℓ T + 1 / 2 + R := by
  intro Δ b h₁ Φbar pstar R
  have hΔ : 0 < Δ := sub_pos.2 ha
  have hbpos : ∀ t, 1 ≤ t → 0 < b t := fun t ht ↦ Real.sqrt_pos.2 (by linarith [hℓ t ht])
  have hbT : 0 < b T := hbpos T (by omega)
  have hbT2 : b T ^ 2 = 2 * ℓ T := Real.sq_sqrt (by linarith [hℓ T (by omega)])
  have hΦ0 : ∀ x, 0 ≤ Φbar x := fun x ↦ ProbabilityTheory.cdf_nonneg _ _
  have hp0 : ∀ x m, 0 ≤ pstar x m := fun x m ↦ pstar_nonneg x m
  -- a random walk with `𝒩(0, 1)` steps: the coordinates of the product measure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let ξ : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ x i
  have hξm : ∀ i, Measurable (ξ i) := fun i ↦ measurable_pi_apply i
  have hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P := fun i ↦
    ⟨(hξm i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hξind : iIndepFun ξ P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  obtain ⟨hD₁, hD₂, hbs⟩ := decomposition_margins.2 ℓ hℓ hmono T hT
  have hdec := decomposition hξm hξ hξind (fun t _ ↦ ℓ t) (fun t _ ht _ ↦ hℓ t ht) hT
    hD₁ hD₂ alg halg θ a ha
  -- the failures at the count `s`, for the boundary `b t` and a walk up to `m`
  let f : ℕ → ℕ → ℕ → ℝ := fun t m s ↦ Φbar (b t) * Real.exp (-(b t * Δ / 2)) * h₁ (b t * Δ) +
    Φbar (√(s : ℝ) * Δ / 2 - b t) * pstar (b t) m
  have hf0 : ∀ t m s, 1 ≤ t → 0 ≤ f t m s := fun t m s ht ↦ by
    have := hbpos t ht
    have := hΦ0 (b t)
    have := mul_nonneg (hΦ0 (√(s : ℝ) * Δ / 2 - b t)) (hp0 (b t) m)
    positivity
  have hbound : ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
      ∂(Learning.trajMeasure alg (Learning.Environment.bandit
        (StochasticBandits.expFamilyBandit (gaussianReal 0 1) θ))) - 1) ≤
      ENNReal.ofReal (∑ s ∈ Ico 1 T,
        (Φbar (√(s : ℝ) * Δ - b T) + (f s s s + f T (T - 1) s))) := by
    refine hdec.trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun s hs ↦ add_nonneg (hΦ0 _) (add_nonneg
      (hf0 s s s (mem_Ico.1 hs).1) (hf0 T (T - 1) s (by omega)))]
    refine sum_le_sum fun s hs ↦ ?_
    obtain ⟨hs1, hsT⟩ := mem_Ico.1 hs
    have hany := lintegral_crossing_margin_le hξm hξ hξind (hbpos s hs1) (hbs s hs1 (by omega)) hΔ
      hs1 hs1
    have hfin := lintegral_crossing_margin_le hξm hξ hξind hbT le_rfl hΔ hs1
      (show 1 ≤ T - 1 by omega)
    rw [ENNReal.ofReal_add (hΦ0 _) (add_nonneg (hf0 s s s hs1) (hf0 T (T - 1) s (by omega))),
      ENNReal.ofReal_add (hf0 s s s hs1) (hf0 T (T - 1) s (by omega))]
    refine add_le_add le_rfl (le_trans ?_ (add_le_add hany hfin))
    rw [← lintegral_add_left
      ((measurable_measure_crossing_margin P ξ Δ (b s) s s).indicator measurableSet_Iio)]
    refine lintegral_mono fun z ↦ ?_
    by_cases hz : z ∈ Set.Iio (√(s : ℝ) * Δ - b T)
    · simp only [Set.indicator_of_mem hz]
      rw [Set.indicator_of_mem (show z ∈ Set.Iio (√(s : ℝ) * Δ - √(2 * ℓ T)) from hz),
        Set.indicator_of_mem (show z ∈ Set.Iio (√(s : ℝ) * Δ - √(2 * ℓ T)) from hz)]
    · rw [Set.indicator_of_notMem (show z ∉ Set.Iio (√(s : ℝ) * Δ - √(2 * ℓ T)) from hz)]
      exact zero_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun s hs ↦ add_nonneg (hΦ0 _)
    (add_nonneg (hf0 s s s (mem_Ico.1 hs).1) (hf0 T (T - 1) s (by omega))))).1 hbound
  rw [sum_add_distrib, sum_add_distrib] at hreal
  have hN : ∑ s ∈ Ico 1 T, Φbar (√(s : ℝ) * Δ - b T) ≤ (b T ^ 2 + 1) / Δ ^ 2 :=
    sum_cdf_normal_le (b T) hΔ T
  -- the final failures
  set A := Φbar (b T) * Real.exp (-(b T * Δ / 2)) * h₁ (b T * Δ) with hA
  have hA0 : 0 ≤ A := by have := hΦ0 (b T); positivity
  have hF : ∑ s ∈ Ico 1 T, f T (T - 1) s ≤
      T * A + (b T ^ 2 + 1) / (Δ / 2) ^ 2 * pstar (b T) (T - 1) := by
    simp only [f]
    rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, ← sum_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T 1) hA0)
      (mul_le_mul_of_nonneg_right ?_ (hp0 _ _))
    simpa only [mul_div_assoc] using sum_cdf_normal_le (b T) (half_pos hΔ) T
  rw [StochasticBandits.expFamilyKinf_gaussian, ENNReal.toReal_ofReal (by positivity)]
  calc Δ ^ 2 / 2 * _ ≤ Δ ^ 2 / 2 * ((b T ^ 2 + 1) / Δ ^ 2 + (∑ s ∈ Ico 1 T, f s s s +
        (T * A + (b T ^ 2 + 1) / (Δ / 2) ^ 2 * pstar (b T) (T - 1)))) :=
        mul_le_mul_of_nonneg_left (hreal.trans (add_le_add hN (add_le_add le_rfl hF)))
          (by positivity)
    _ = (b T ^ 2 + 1) / 2 + (Δ ^ 2 / 2 * ∑ s ∈ Ico 1 T, f s s s + Δ ^ 2 / 2 * T * A +
          2 * (b T ^ 2 + 1) * pstar (b T) (T - 1)) := by
        field_simp
        ring
    _ = ℓ T + 1 / 2 + R := by
        rw [show (b T ^ 2 + 1) / 2 = ℓ T + 1 / 2 by rw [hbT2]; ring, hA]
        simp only [R, f]
        ring

end Incognita.P009
