/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P001.LocalGaussianTendsto
public import Incognita.P001.TransferStack

/-! # P001: the rewards of one arm on a Brownian path, for the upper bound

The invariance principle of the proof of `thm:u-transfer`(ii) [INC-P001, Step 2], by Skorokhod's
embedding (`lem:skor`) instead of the martingale functional central limit theorem and Skorokhod's
representation: the paths do not depend on the horizon, and the error has an explicit bound.

* `exists_scaled_marks`: for a standardized law `ν̄`, marks `0 = ϱ_0, ϱ_1, …` on the canonical space
  of a Brownian path `y` and of uniform variables, such that the increments
  `√T (y(ϱ_{i+1}) - y(ϱ_i))` are i.i.d. of law `ν̄` and `E[max_{n ≤ T} (ϱ_n - n/T)²] ≤ 4 v̄ / T`.
* `exists_reward_marks`: the same for the rewards `m + s √T (y(ϱ_{i+1}) - y(ϱ_i))` of a law with
  mean `m` and variance `s²`.
* `exists_forall_abs_interp_sub_le`: when the marks are uniformly close to `n/T`, the interpolated
  sums of the increments are uniformly close to the path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

open scoped ENNReal NNReal

namespace Incognita.P001

section Marks

/-- **The embedding at the scale `1/T`** (`lem:skor` and `lem:timechange`(i) of [INC-P001], after
Brownian scaling): for a law `ν̄` with mean `0`, variance `1` and a finite fourth moment, and
`T ≥ 1`, there are marks `ϱ_n` on the canonical space of a Brownian path `y` and of i.i.d. uniform
variables, with `ϱ_0 = 0`, such that the increments `√T (y(ϱ_{i+1}) - y(ϱ_i))` are i.i.d. of law
`ν̄` and `E[max_{n ≤ T} (ϱ_n - n/T)²] ≤ 4 v̄ / T`, `v̄ = (5/3 + 2√(2/3)) ∫ y⁴ dν̄`. -/
lemma exists_scaled_marks (nubar : Measure ℝ) [IsProbabilityMeasure nubar]
    (h1 : ∫ y, y ∂nubar = 0) (h2 : ∫ y, y ^ 2 ∂nubar = 1)
    (h4 : Integrable (fun y ↦ y ^ 4) nubar) {T : ℕ} (hT : 1 ≤ T) :
    ∃ ϱ : ℕ → C(ℝ≥0, ℝ) × (ℕ → ℝ) → ℝ≥0, (∀ n, Measurable (ϱ n)) ∧ (∀ x, ϱ 0 x = 0) ∧
      (TauCeti.wienerMeasure.prod
        (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])).map
          (fun x (i : ℕ) ↦ √T * (x.1 (ϱ (i + 1) x) - x.1 (ϱ i x))) =
        Measure.infinitePi (fun _ : ℕ ↦ nubar) ∧
      ∫⁻ x, ⨆ n ≤ T, ENNReal.ofReal (((ϱ n x : ℝ) - n / T) ^ 2) ∂(TauCeti.wienerMeasure.prod
        (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])) ≤
        ENNReal.ofReal (4 * ((5 / 3 + 2 * √(2 / 3)) * ∫ y, y ^ 4 ∂nubar) / T) := by
  have : IsProbabilityMeasure (volume[|Set.Icc (0 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  obtain ⟨ρ, hρ0, -, -, hρm, -, hlaw, hbd⟩ := exists_canonical_marks nubar h1 h2 h4 _ rfl
  set Uq : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ volume[|Set.Icc (0 : ℝ) 1]
  set μ := TauCeti.wienerMeasure.prod Uq with hμ
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  set c : ℝ≥0 := (T : ℝ≥0)⁻¹ with hcdef
  have hc : c ≠ 0 := inv_ne_zero (by exact_mod_cast (by omega : T ≠ 0))
  have hcr : (c : ℝ) = (T : ℝ)⁻¹ := by simp [hcdef]
  have hsq : (√(c : ℝ))⁻¹ = √(T : ℝ) := by rw [hcr, Real.sqrt_inv, inv_inv]
  -- the rescaled path, with the same uniform variables
  set e : C(ℝ≥0, ℝ) × (ℕ → ℝ) → C(ℝ≥0, ℝ) × (ℕ → ℝ) :=
    Prod.map (fun y ↦ ⟨fun t ↦ (√(c : ℝ))⁻¹ * y (c * t), by fun_prop⟩) id with he
  have hep : MeasurePreserving e μ μ :=
    MeasurePreserving.prod ⟨measurable_scalePath c, TauCeti.map_scale_wienerMeasure hc⟩
      (MeasurePreserving.id Uq)
  have hρe : ∀ n, Measurable fun x ↦ (ρ n x).untopA := fun n ↦
    WithTop.measurable_untopA.comp (hρm n)
  have hinc : Measurable fun (x : C(ℝ≥0, ℝ) × (ℕ → ℝ)) (i : ℕ) ↦
      x.1 (ρ (i + 1) x).untopA - x.1 (ρ i x).untopA := measurable_pi_iff.2 fun i ↦
    (continuous_eval.measurable.comp (measurable_fst.prodMk (hρe (i + 1)))).sub
      (continuous_eval.measurable.comp (measurable_fst.prodMk (hρe i)))
  refine ⟨fun n x ↦ c * (ρ n (e x)).untopA, fun n ↦ ((hρe n).comp hep.measurable).const_mul c,
    fun x ↦ by simp [hρ0], ?_, ?_⟩
  · -- the law of the sequence, from the laws of its first terms
    have hseq : μ.map (fun x (i : ℕ) ↦ x.1 (ρ (i + 1) x).untopA - x.1 (ρ i x).untopA) =
        Measure.infinitePi (fun _ : ℕ ↦ nubar) := by
      refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
      classical
      obtain ⟨N, hN⟩ : ∃ N, ∀ i ∈ s, i < N := ⟨s.sup id + 1, fun i hi ↦
        Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
      have hpre : (fun (x : C(ℝ≥0, ℝ) × (ℕ → ℝ)) (i : ℕ) ↦
          x.1 (ρ (i + 1) x).untopA - x.1 (ρ i x).untopA) ⁻¹' Set.pi s t =
          (fun (x : C(ℝ≥0, ℝ) × (ℕ → ℝ)) (j : Fin N) ↦
            x.1 (ρ (j + 1) x).untopA - x.1 (ρ j x).untopA) ⁻¹'
              Set.univ.pi fun j : Fin N ↦ if (j : ℕ) ∈ s then t j else Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_pi, mem_coe, Set.mem_univ, true_implies]
        refine ⟨fun h j ↦ ?_, fun h i hi ↦ by simpa [hi] using h ⟨i, hN i hi⟩⟩
        split_ifs with hj
        exacts [h j hj, Set.mem_univ _]
      have hincN : Measurable fun (x : C(ℝ≥0, ℝ) × (ℕ → ℝ)) (j : Fin N) ↦
          x.1 (ρ (j + 1) x).untopA - x.1 (ρ j x).untopA :=
        measurable_pi_iff.2 fun j ↦ (measurable_pi_apply (j : ℕ)).comp hinc
      have htN : MeasurableSet
          (Set.univ.pi fun j : Fin N ↦ if (j : ℕ) ∈ s then t j else Set.univ) :=
        .univ_pi fun j ↦ by split_ifs; exacts [ht _, .univ]
      rw [Measure.map_apply hinc (.pi s.countable_toSet fun _ _ ↦ ht _), hpre,
        ← Measure.map_apply hincN htN, hlaw N, Measure.pi_pi,
        Fin.prod_univ_eq_prod_range (fun j ↦ nubar (if j ∈ s then t j else Set.univ)) N,
        ← Finset.prod_subset (fun i hi ↦ mem_range.2 (hN i hi)) fun i _ hi ↦ by simp [hi]]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    rw [← hseq]
    conv_rhs => rw [← hep.map_eq, Measure.map_map hinc hep.measurable]
    congr 1
    funext x i
    simp only [Function.comp_apply, he, Prod.map_fst, ContinuousMap.coe_mk, hsq]
    ring
  · have hF : Measurable fun x : C(ℝ≥0, ℝ) × (ℕ → ℝ) ↦
        ⨆ n ≤ T, ENNReal.ofReal ((((ρ n x).untopA : ℝ) - n) ^ 2) :=
      Measurable.iSup fun n ↦ Measurable.iSup fun _ ↦ ENNReal.measurable_ofReal.comp
        (((hρe n).coe_nnreal_real.sub_const _).pow_const 2)
    calc ∫⁻ x, ⨆ n ≤ T, ENNReal.ofReal ((((c * (ρ n (e x)).untopA : ℝ≥0) : ℝ) - n / T) ^ 2) ∂μ
        = ∫⁻ x, ENNReal.ofReal ((T : ℝ)⁻¹ ^ 2) *
          ⨆ n ≤ T, ENNReal.ofReal ((((ρ n (e x)).untopA : ℝ) - n) ^ 2) ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          simp_rw [ENNReal.mul_iSup]
          refine iSup_congr fun n ↦ iSup_congr fun _ ↦ ?_
          rw [← ENNReal.ofReal_mul (sq_nonneg _), NNReal.coe_mul, hcr]
          congr 1
          ring
      _ = ENNReal.ofReal ((T : ℝ)⁻¹ ^ 2) *
          ∫⁻ x, ⨆ n ≤ T, ENNReal.ofReal ((((ρ n x).untopA : ℝ) - n) ^ 2) ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hep.lintegral_comp hF]
      _ ≤ ENNReal.ofReal ((T : ℝ)⁻¹ ^ 2) * ENNReal.ofReal
          (4 * T * ((5 / 3 + 2 * √(2 / 3)) * ∫ y, y ^ 4 ∂nubar)) := by
          gcongr
          exact (hbd T hT).1
      _ = _ := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 1
          field_simp

/-- **The rewards of an arm read on a Brownian path.** For a law `ν` with mean `m`, variance
`s² > 0` and a finite fourth moment, and `T ≥ 1`, there are marks `ϱ_n`, `ϱ_0 = 0`, such that
the variables `m + s √T (y(ϱ_{i+1}) - y(ϱ_i))` are i.i.d. of law `ν` and
`E[max_{n ≤ T} (ϱ_n - n/T)²] ≤ 4 v̄ / T`, `v̄ = (5/3 + 2√(2/3)) ∫ (x - m)⁴ dν / s⁴`. -/
lemma exists_reward_marks {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : MemLp id 4 ν) {m s : ℝ}
    (hm : ∫ x, x ∂ν = m) (hs : 0 < s) (hvar : Var[id; ν] = s ^ 2) {T : ℕ} (hT : 1 ≤ T) :
    ∃ ϱ : ℕ → C(ℝ≥0, ℝ) × (ℕ → ℝ) → ℝ≥0, (∀ n, Measurable (ϱ n)) ∧ (∀ x, ϱ 0 x = 0) ∧
      (TauCeti.wienerMeasure.prod
        (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])).map
          (fun x (i : ℕ) ↦ m + s * (√T * (x.1 (ϱ (i + 1) x) - x.1 (ϱ i x)))) =
        Measure.infinitePi (fun _ : ℕ ↦ ν) ∧
      ∫⁻ x, ⨆ n ≤ T, ENNReal.ofReal (((ϱ n x : ℝ) - n / T) ^ 2) ∂(TauCeti.wienerMeasure.prod
        (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])) ≤
        ENNReal.ofReal (4 * ((5 / 3 + 2 * √(2 / 3)) * ((∫ x, (x - m) ^ 4 ∂ν) / s ^ 4)) / T) := by
  have hg : Measurable fun x : ℝ ↦ (x - m) / s := by fun_prop
  have hc : MemLp (fun x ↦ x - m) 4 ν := hν.sub (memLp_const m)
  have hnub : IsProbabilityMeasure (ν.map fun x ↦ (x - m) / s) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have hi : Integrable (fun x : ℝ ↦ x) ν := hν.integrable (by norm_num)
  have h4 : Integrable (fun x ↦ (x - m) ^ 4) ν := by
    simpa [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using hc.integrable_norm_pow' (p := 4)
  have h1 : ∫ y, y ∂(ν.map fun x ↦ (x - m) / s) = 0 := by
    rw [integral_map hg.aemeasurable (by fun_prop), integral_div,
      integral_sub hi (integrable_const m), hm]
    simp
  have h2 : ∫ y, y ^ 2 ∂(ν.map fun x ↦ (x - m) / s) = 1 := by
    rw [integral_map hg.aemeasurable (by fun_prop)]
    simp_rw [div_pow]
    rw [integral_div, div_eq_one_iff_eq (by positivity), ← hvar,
      variance_eq_integral measurable_id.aemeasurable]
    simp only [id, hm]
  have h4' : Integrable (fun y ↦ y ^ 4) (ν.map fun x ↦ (x - m) / s) := by
    rw [integrable_map_measure (by fun_prop) hg.aemeasurable]
    simpa only [Function.comp_def, div_pow] using h4.div_const (s ^ 4)
  have h4i : ∫ y, y ^ 4 ∂(ν.map fun x ↦ (x - m) / s) = (∫ x, (x - m) ^ 4 ∂ν) / s ^ 4 := by
    rw [integral_map hg.aemeasurable (by fun_prop)]
    simp_rw [div_pow]
    exact integral_div _ _
  obtain ⟨ϱ, hϱm, hϱ0, hlaw, hbd⟩ := exists_scaled_marks _ h1 h2 h4' hT
  refine ⟨ϱ, hϱm, hϱ0, ?_, by rwa [h4i] at hbd⟩
  have hinc : Measurable fun (x : C(ℝ≥0, ℝ) × (ℕ → ℝ)) (i : ℕ) ↦
      √T * (x.1 (ϱ (i + 1) x) - x.1 (ϱ i x)) := measurable_pi_iff.2 fun i ↦
    ((continuous_eval.measurable.comp (measurable_fst.prodMk (hϱm (i + 1)))).sub
      (continuous_eval.measurable.comp (measurable_fst.prodMk (hϱm i)))).const_mul _
  have hz : Measurable fun (z : ℕ → ℝ) (i : ℕ) ↦ m + s * z i := by fun_prop
  have h3 := Measure.map_map (μ := TauCeti.wienerMeasure.prod
    (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])) hz hinc
  refine h3.symm.trans ?_
  rw [hlaw, Measure.infinitePi_map_pi (f := fun _ y ↦ m + s * y) _ fun _ ↦ by fun_prop]
  congr 1
  funext _
  rw [Measure.map_map (by fun_prop) hg]
  convert Measure.map_id using 2
  funext x
  simp only [Function.comp_apply, id]
  field_simp
  ring

end Marks

section Interpolation

/-- **The interpolated sums follow the path** when the marks follow the grid: for a continuous path
`y` and `ε > 0` there is `δ > 0` such that, if `|ϱ_n - n/T| ≤ δ` for every `n ≤ T` and `2/T ≤ δ`,
then the sums of the increments `y(ϱ_{i+1}) - y(ϱ_i)`, interpolated at `c`, are within `ε` of
`y(c) - y(ϱ_0)`, for every `c ∈ [0, 1]`. -/
lemma exists_forall_abs_interp_sub_le (y : C(ℝ≥0, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (T : ℕ) (ϱ : ℕ → ℝ≥0), 0 < T → (∀ n ≤ T, |(ϱ n : ℝ) - n / T| ≤ δ) →
      (2 : ℝ) / T ≤ δ → ∀ c : ℝ≥0, c ≤ 1 →
        |∑ i ∈ range T, (y (ϱ (i + 1)) - y (ϱ i)) * min (max ((c : ℝ) * T - i) 0) 1 -
          (y c - y (ϱ 0))| ≤ ε := by
  obtain ⟨δ, hδ, hyδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := 2)).uniformContinuousOn_of_continuous
      y.continuous.continuousOn) ε hε
  refine ⟨min (δ / 3) (1 / 2), by positivity, fun T ϱ hT hϱ hTδ c hc ↦ ?_⟩
  have hTr : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  -- the path read at the marks, as a function of the time: the mark of the nearest grid point
  set j : ℝ≥0 → ℕ := fun t ↦ min T ⌊(t : ℝ) * T + 1 / 2⌋₊ with hj
  have hgrid : ∀ i ≤ T, j (Real.toNNReal ((i : ℝ) / T)) = i := fun i hi ↦ by
    have h1 : ⌊(i : ℝ) + 1 / 2⌋₊ = i :=
      (Nat.floor_eq_iff (by positivity)).2 ⟨by linarith, by linarith⟩
    simp only [hj]
    rw [Real.coe_toNNReal _ (by positivity), div_mul_cancel₀ _ hTr.ne', h1, min_eq_right hi]
  -- it is close to the path near `c`
  have hclose : ∀ a : ℝ≥0, dist a c ≤ 1 / T → |y (ϱ (j a)) - y c| ≤ ε := fun a ha ↦ by
    have h1 : |((j a : ℕ) : ℝ) / T - c| ≤ 2 / T := by
      have h2 : |(a : ℝ) * T - c * T| ≤ 1 := by
        rw [← sub_mul, abs_mul, abs_of_pos hTr]
        rwa [NNReal.dist_eq, le_div_iff₀ hTr] at ha
      obtain ⟨h2, h2'⟩ := abs_le.1 h2
      have h3 : ((⌊(a : ℝ) * T + 1 / 2⌋₊ : ℕ) : ℝ) ≤ a * T + 1 / 2 := Nat.floor_le (by positivity)
      have h4 := Nat.lt_floor_add_one ((a : ℝ) * T + 1 / 2)
      have h5 : (c : ℝ) * T ≤ T := mul_le_of_le_one_left hTr.le hc1
      rw [show ((j a : ℕ) : ℝ) / T - c = (((j a : ℕ) : ℝ) - c * T) / T by field_simp, abs_div,
        abs_of_pos hTr]
      gcongr
      simp only [hj, Nat.cast_min]
      have h6 : (c : ℝ) * T - 2 ≤ min (T : ℝ) (⌊(a : ℝ) * T + 1 / 2⌋₊ : ℕ) :=
        le_min (by linarith) (by linarith)
      have h7 := min_le_right (T : ℝ) (⌊(a : ℝ) * T + 1 / 2⌋₊ : ℕ)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h6 := hϱ (j a) (min_le_left _ _)
    have h7 : |(ϱ (j a) : ℝ) - c| ≤ 2 * min (δ / 3) (1 / 2) := by
      have := abs_sub_le (ϱ (j a) : ℝ) ((j a : ℕ) / T) c
      linarith
    have h8 := min_le_left (δ / 3) (1 / 2)
    have h9 := min_le_right (δ / 3) (1 / 2)
    have h10 : ϱ (j a) ≤ 2 := by
      rw [← NNReal.coe_le_coe, NNReal.coe_ofNat]
      linarith [(abs_le.1 h7).2]
    refine (hyδ _ ⟨zero_le, h10⟩ c ⟨zero_le, hc.trans one_le_two⟩ ?_).le
    rw [NNReal.dist_eq]
    linarith
  obtain ⟨θ, ⟨hθ0, hθ1⟩, a, b, -, -, hac, hbc, -, hw⟩ := exists_interp hT hc
  have hsum : ∑ i ∈ range T, (y (ϱ (i + 1)) - y (ϱ i)) * min (max ((c : ℝ) * T - i) 0) 1 =
      (1 - θ) * y (ϱ (j a)) + θ * y (ϱ (j b)) - y (ϱ 0) := by
    have h0 : j 0 = 0 := by simpa using hgrid 0 (Nat.zero_le _)
    have h2 := hw fun t ↦ y (ϱ (j t))
    rw [h0] at h2
    rw [← h2]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.1 hi
    have h1 := hgrid (i + 1) hi'
    push_cast at h1
    simp only [h1, hgrid i hi'.le]
  have ha' := abs_le.1 (hclose a hac)
  have hb' := abs_le.1 (hclose b hbc)
  have hθ1' := sub_nonneg.2 hθ1
  rw [hsum, abs_le]
  constructor
  · nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hb'.1), mul_nonneg hθ1' (sub_nonneg.2 ha'.1)]
  · nlinarith [mul_nonneg hθ0 (sub_nonneg.2 hb'.2), mul_nonneg hθ1' (sub_nonneg.2 ha'.2)]

end Interpolation

end Incognita.P001
