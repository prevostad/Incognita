/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.ProductMeasure
public import Incognita.P001.BridgeBatched
public import Incognita.P001.RewardEmbedding
public import Incognita.P001.RewardTruncation

/-! # P001: rewards with third moments on a Brownian path

The coupling of the proof of `thm:u-transfer`(ii) [INC-P001, Step 2] for rewards with finite third
moments, whose variances may be `0`. Skorokhod's embedding (`exists_reward_marks`) needs a positive
variance and a fourth moment, so it is applied to the truncated rewards of `exists_truncated_pair`;
the rewards themselves are then drawn from their conditional law.

* `exists_pair_marks`: i.i.d. pairs, whose first coordinates are the increments of a Brownian path
  at marks close to `n/T`.
* `exists_truncated_marks`: the rewards of an arm, equal to the increments of the path up to errors
  whose partial sums are uniformly small in `L²` (Doob's inequality).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

open scoped ENNReal NNReal unitInterval

namespace Incognita.P001

/-- **I.i.d. pairs on a Brownian path.** Let `J` be a law on `ℝ × ℝ` whose first coordinate `z` is
centred, bounded by `B`, of variance `s² > 0`. For `T ≥ 1`, on the canonical space of a Brownian
path `y` and of two sequences of i.i.d. uniform variables, there are marks `ϱ_n`, `ϱ_0 = 0`, and
variables `x_i` such that the pairs `(s √T (y(ϱ_{i+1}) - y(ϱ_i)), x_i)` are i.i.d. of law `J`, and
`E[max_{n ≤ T} (ϱ_n - n/T)²] ≤ 4 (5/3 + 2√(2/3)) (B/s)⁴ / T`: the first coordinates are those of
`exists_reward_marks`, and `x_i` is drawn from its conditional law given them. -/
lemma exists_pair_marks {J : Measure (ℝ × ℝ)} [IsProbabilityMeasure J] {B s : ℝ}
    (hB : ∀ᵐ p ∂J, |p.1| ≤ B) (hJ : ∫ p, p.1 ∂J = 0) (hs : 0 < s) (hvar : Var[Prod.fst; J] = s ^ 2)
    {T : ℕ} (hT : 1 ≤ T) :
    ∃ (ϱ : ℕ → C(ℝ≥0, ℝ) × (ℕ → ℝ) → ℝ≥0) (X : ℕ → (C(ℝ≥0, ℝ) × (ℕ → ℝ)) × (ℕ → I) → ℝ),
      (∀ n, Measurable (ϱ n)) ∧ (∀ n, Measurable (X n)) ∧ (∀ x, ϱ 0 x = 0) ∧
      ((TauCeti.wienerMeasure.prod
        (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])).prod
          (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))).map
            (fun x (i : ℕ) ↦ (s * (√T * (x.1.1 (ϱ (i + 1) x.1) - x.1.1 (ϱ i x.1))), X i x)) =
        Measure.infinitePi (fun _ : ℕ ↦ J) ∧
      ∫⁻ x, ⨆ n ≤ T, ENNReal.ofReal (((ϱ n x : ℝ) - n / T) ^ 2) ∂(TauCeti.wienerMeasure.prod
        (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])) ≤
        ENNReal.ofReal (4 * ((5 / 3 + 2 * √(2 / 3)) * (B ^ 4 / s ^ 4)) / T) := by
  have hUq : IsProbabilityMeasure (volume[|Set.Icc (0 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  have hfst : IsProbabilityMeasure J.fst := inferInstance
  have hB' : ∀ᵐ z ∂J.fst, |z| ≤ B :=
    (ae_map_iff measurable_fst.aemeasurable (measurableSet_le measurable_id.abs
      measurable_const)).2 hB
  have h4 : ∫ z, (z - 0) ^ 4 ∂J.fst ≤ B ^ 4 := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun z ↦ by positivity) (integrable_const (B ^ 4))
      (hB'.mono fun z hz ↦ ?_)).trans_eq (by simp)
    simp only [sub_zero]
    rw [← (by decide : Even 4).pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg z) hz 4
  obtain ⟨ϱ, hϱm, hϱ0, hlaw, hbd⟩ := exists_reward_marks (ν := J.fst) (m := 0) (s := s)
    (MemLp.of_bound measurable_id.aestronglyMeasurable B hB')
    ((integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable).trans hJ) hs
    ((variance_id_map measurable_fst.aemeasurable).trans hvar) hT
  simp only [zero_add] at hlaw
  obtain ⟨Γ, hΓ, hΓκ⟩ := Kernel.exists_measurable_map_eq_unitInterval J.condKernel
  have hinc : Measurable fun (x : C(ℝ≥0, ℝ) × (ℕ → ℝ)) (i : ℕ) ↦
      s * (√T * (x.1 (ϱ (i + 1) x) - x.1 (ϱ i x))) := measurable_pi_iff.2 fun i ↦
    (((continuous_eval.measurable.comp (measurable_fst.prodMk (hϱm (i + 1)))).sub
      (continuous_eval.measurable.comp (measurable_fst.prodMk (hϱm i)))).const_mul _).const_mul _
  have hinci : ∀ i, Measurable fun x : C(ℝ≥0, ℝ) × (ℕ → ℝ) ↦
      s * (√T * (x.1 (ϱ (i + 1) x) - x.1 (ϱ i x))) := fun i ↦ (measurable_pi_apply i).comp hinc
  have hΓ2 : Measurable fun p : ℝ × I ↦ (p.1, Γ p.1 p.2) := measurable_fst.prodMk hΓ
  refine ⟨ϱ, fun i x ↦ Γ (s * (√T * (x.1.1 (ϱ (i + 1) x.1) - x.1.1 (ϱ i x.1)))) (x.2 i), hϱm,
    fun i ↦ hΓ.comp (((hinci i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)), hϱ0, ?_, hbd.trans
        (ENNReal.ofReal_le_ofReal (by gcongr))⟩
  set μ := TauCeti.wienerMeasure.prod (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])
  have h1 : (μ.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))).map
      (Prod.map (fun x (i : ℕ) ↦ s * (√T * (x.1 (ϱ (i + 1) x) - x.1 (ϱ i x)))) id) =
      (Measure.infinitePi fun _ : ℕ ↦ J.fst).prod
        (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) := by
    rw [← Measure.map_prod_map _ _ hinc measurable_id, hlaw, Measure.map_id]
  have h2 := Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ J.fst.prod (volume : Measure I))
    (f := fun _ p ↦ (p.1, Γ p.1 p.2)) fun _ ↦ hΓ2
  rw [← infinitePi_prod_map_prodMk, ← h1,
    Measure.map_map (by fun_prop) (hinc.prodMap measurable_id),
    Measure.map_map (g := fun (x : ℕ → ℝ × I) i ↦ ((x i).1, Γ (x i).1 (x i).2))
      (measurable_pi_iff.2 fun i ↦ hΓ2.comp (measurable_pi_apply i))
      (Measurable.comp (by fun_prop) (hinc.prodMap measurable_id))] at h2
  refine Eq.trans ?_ (h2.trans ?_)
  · rfl
  · congr 1
    funext _
    exact (prod_volume_map_eq_compProd J.fst J.condKernel hΓ hΓκ).trans (J.disintegrate _)

/-- **Doob's inequality for i.i.d. pairs**: for i.i.d. pairs `(z_i, x_i)` of law `J` with `x - z`
centred and square integrable, `E[max_{n ≤ T} (∑_{i < n} (x_i - z_i))²] ≤ 4 T Var(x - z)`
(`lintegral_iSup_sq_le`). -/
lemma lintegral_iSup_sq_sum_pair_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {J : Measure (ℝ × ℝ)} [IsProbabilityMeasure J] {W : Ω → ℕ → ℝ × ℝ}
    (hW : Measurable W) (hlaw : Q.map W = Measure.infinitePi fun _ : ℕ ↦ J)
    (hdL : MemLp (fun p ↦ p.2 - p.1) 2 J) (hd0 : ∫ p, (p.2 - p.1) ∂J = 0) (T : ℕ) :
    ∫⁻ x, ⨆ n ≤ T, ENNReal.ofReal ((∑ i ∈ range n, ((W x i).2 - (W x i).1)) ^ 2) ∂Q ≤
      ENNReal.ofReal (4 * T * Var[fun p ↦ p.2 - p.1; J]) := by
  have hWi : ∀ i, Measurable fun x ↦ W x i := fun i ↦ (measurable_pi_apply i).comp hW
  have hdm : Measurable fun p : ℝ × ℝ ↦ p.2 - p.1 := by fun_prop
  have hpair : ∀ i, Q.map (fun x ↦ W x i) = J := fun i ↦ by
    have h1 := congrArg (Measure.map fun w : ℕ → ℝ × ℝ ↦ w i) hlaw
    rwa [Measure.map_map (measurable_pi_apply i) hW,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ J) i).map_eq] at h1
  have hi : iIndepFun (fun i x ↦ W x i) Q := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hWi]
    simp_rw [hpair]
    exact hlaw
  have hP0 : MeasurePreserving (fun x ↦ W x 0) Q J := ⟨hWi 0, hpair 0⟩
  have hL : MemLp (fun x ↦ (W x 0).2 - (W x 0).1) 2 Q := hdL.comp_measurePreserving hP0
  have h0 : ∫ x, ((W x 0).2 - (W x 0).1) ∂Q = 0 := by
    have h1 := integral_map (μ := Q) (hWi 0).aemeasurable (f := fun p : ℝ × ℝ ↦ p.2 - p.1)
      hdm.aestronglyMeasurable
    rw [hpair 0, hd0] at h1
    exact h1.symm
  have hdoob := lintegral_iSup_sq_le (P := Q) (D := fun i x ↦ (W x i).2 - (W x i).1 + 1)
    (fun i ↦ (hdm.comp (hWi i)).add_const 1)
    (hi.comp (fun _ p ↦ p.2 - p.1 + 1) fun _ ↦ hdm.add_const 1)
    (fun i ↦ (IdentDistrib.mk (hWi i).aemeasurable (hWi 0).aemeasurable
      ((hpair i).trans (hpair 0).symm)).comp (hdm.add_const 1))
    (hL.add (memLp_const 1)) (by
      rw [integral_add (hL.integrable one_le_two) (integrable_const 1), h0]
      simp) T
  simp only [add_sub_cancel_right] at hdoob
  rwa [variance_add_const hL.aestronglyMeasurable,
    show Var[fun x ↦ (W x 0).2 - (W x 0).1; Q] = Var[fun p ↦ p.2 - p.1; J] from
      hP0.variance_fun_comp hdm.aemeasurable] at hdoob

/-- `exists_truncated_pair` for a law `ν` with mean `m`, variance `sc² v` and
`E|X - m|³ ≤ C sc³`: the law of `m + sc x` is `ν`. -/
lemma exists_truncated_pair_scaled {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    {m sc v C : ℝ} (hm : ∫ x, x ∂ν = m) (hsc : 0 < sc) (hvar : Var[id; ν] = sc ^ 2 * v) (hC : 0 ≤ C)
    (h3 : ∫⁻ x, ENNReal.ofReal (|x - m| ^ 3) ∂ν ≤ ENNReal.ofReal (C * sc ^ 3)) {q : ℝ}
    (hq : 1 ≤ q) :
    ∃ J : Measure (ℝ × ℝ), IsProbabilityMeasure J ∧ J.map (fun p ↦ m + sc * p.2) = ν ∧
      (∀ᵐ p ∂J, |p.1| ≤ 3 * q) ∧ ∫ p, p.1 ∂J = 0 ∧ q⁻¹ ^ 2 ≤ Var[Prod.fst; J] ∧
      |Var[Prod.fst; J] - v| ≤ (2 * C + 1) / q ∧ MemLp (fun p ↦ p.2 - p.1) 2 J ∧
      ∫ p, (p.2 - p.1) ∂J = 0 ∧ Var[fun p ↦ p.2 - p.1; J] ≤ (C + 1) / q := by
  have hg : Measurable fun x : ℝ ↦ (x - m) / sc := by fun_prop
  have hxL : MemLp (fun x : ℝ ↦ x) 2 ν := hν
  have hcL : MemLp (fun x : ℝ ↦ x - m) 2 ν := hxL.sub (memLp_const m)
  have hgL : MemLp (fun x ↦ (x - m) / sc) 2 ν := by
    simpa only [div_eq_mul_inv] using hcL.mul_const sc⁻¹
  have hν' : IsProbabilityMeasure (ν.map fun x ↦ (x - m) / sc) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  have hV : Var[id; ν.map fun x ↦ (x - m) / sc] = v := by
    rw [variance_id_map hg.aemeasurable]
    simp_rw [div_eq_mul_inv]
    rw [variance_mul_const, variance_sub_const measurable_id'.aestronglyMeasurable,
      show Var[fun x ↦ x; ν] = sc ^ 2 * v from hvar]
    field_simp
  have h0 : ∫ x, x ∂(ν.map fun x ↦ (x - m) / sc) = 0 := by
    rw [integral_map hg.aemeasurable measurable_id'.aestronglyMeasurable, integral_div,
      integral_sub (hxL.integrable one_le_two) (integrable_const m)]
    simp [hm]
  have h3' : ∫⁻ x, ENNReal.ofReal (|x| ^ 3) ∂(ν.map fun x ↦ (x - m) / sc) ≤ ENNReal.ofReal C := by
    rw [lintegral_map (by fun_prop) hg]
    have h1 : ∀ x : ℝ, ENNReal.ofReal (|(x - m) / sc| ^ 3) =
        ENNReal.ofReal (sc ^ 3)⁻¹ * ENNReal.ofReal (|x - m| ^ 3) := fun x ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), abs_div, abs_of_pos hsc, div_pow, inv_mul_eq_div]
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h3 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  obtain ⟨J, hJp, hJν, hJ⟩ := exists_truncated_pair
    ((memLp_map_measure_iff measurable_id.aestronglyMeasurable hg.aemeasurable).2 hgL) h0 hC h3' hq
  rw [hV] at hJ
  refine ⟨J, hJp, ?_, hJ⟩
  have h2 : (fun p : ℝ × ℝ ↦ m + sc * p.2) = (fun x ↦ m + sc * x) ∘ Prod.snd := rfl
  rw [h2, ← Measure.map_map (by fun_prop) measurable_snd, hJν, Measure.map_map (by fun_prop) hg]
  convert Measure.map_id using 2
  funext x
  simp only [Function.comp_apply, id]
  field_simp
  ring

/-- **The rewards of an arm on a Brownian path, with third moments.** For a law `ν` with mean `m`,
variance `sc² v` (possibly `0`) and `E|X - m|³ ≤ C sc³`, for `T ≥ 1` and a level `q ≥ 1`, there are
`v'` with `|v' - v| ≤ (2C + 1)/q`, marks `ϱ_n`, `ϱ_0 = 0`, and i.i.d. variables `X_i` of law `ν`
on the canonical space, such that `E[max_{n ≤ T} (ϱ_n - n/T)²] = O(q⁸/T)` and the partial sums of
the errors `(X_i - m)/(sc √T) - √v' (y(ϱ_{i+1}) - y(ϱ_i))` have
`E[max_{n ≤ T} (∑_{i < n} …)²] ≤ 4 (C + 1)/q` (Doob's inequality). -/
lemma exists_truncated_marks {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    {m sc v C : ℝ} (hm : ∫ x, x ∂ν = m) (hsc : 0 < sc) (hvar : Var[id; ν] = sc ^ 2 * v) (hC : 0 ≤ C)
    (h3 : ∫⁻ x, ENNReal.ofReal (|x - m| ^ 3) ∂ν ≤ ENNReal.ofReal (C * sc ^ 3)) {q : ℝ} (hq : 1 ≤ q)
    {T : ℕ} (hT : 1 ≤ T) :
    ∃ (v' : ℝ) (ϱ : ℕ → C(ℝ≥0, ℝ) × (ℕ → ℝ) → ℝ≥0)
      (X : ℕ → (C(ℝ≥0, ℝ) × (ℕ → ℝ)) × (ℕ → I) → ℝ),
      |v' - v| ≤ (2 * C + 1) / q ∧ (∀ n, Measurable (ϱ n)) ∧ (∀ n, Measurable (X n)) ∧
      (∀ x, ϱ 0 x = 0) ∧
      ((TauCeti.wienerMeasure.prod
        (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])).prod
          (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))).map (fun x (i : ℕ) ↦ X i x) =
        Measure.infinitePi (fun _ : ℕ ↦ ν) ∧
      ∫⁻ x, ⨆ n ≤ T, ENNReal.ofReal (((ϱ n x.1 : ℝ) - n / T) ^ 2) ∂((TauCeti.wienerMeasure.prod
        (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])).prod
          (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))) ≤
        ENNReal.ofReal (4 * ((5 / 3 + 2 * √(2 / 3)) * 81) * (q ^ 8 / T)) ∧
      ∫⁻ x, ⨆ n ≤ T, ENNReal.ofReal ((∑ i ∈ range n, ((X i x - m) / (sc * √T) -
          √v' * (x.1.1 (ϱ (i + 1) x.1) - x.1.1 (ϱ i x.1)))) ^ 2) ∂((TauCeti.wienerMeasure.prod
        (Measure.infinitePi fun _ : ℕ ↦ volume[|Set.Icc (0 : ℝ) 1])).prod
          (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))) ≤
        ENNReal.ofReal (4 * ((C + 1) / q)) := by
  have hUq : IsProbabilityMeasure (volume[|Set.Icc (0 : ℝ) 1]) :=
    cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  have hq0 : 0 < q := one_pos.trans_le hq
  have hTr : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hsq : 0 < √(T : ℝ) := Real.sqrt_pos.2 hTr
  obtain ⟨J, hJp, hJν, hJb, hJ0, hJq, hJv, hdL, hd0, hdV⟩ :=
    exists_truncated_pair_scaled hν hm hsc hvar hC h3 hq
  generalize hv'eq : Var[Prod.fst; J] = v' at hJq hJv
  have hv'0 : 0 < v' := (by positivity : 0 < q⁻¹ ^ 2).trans_le hJq
  obtain ⟨ϱ, X, hϱm, hXm, hϱ0, hlaw, hbd⟩ := exists_pair_marks (s := √v') hJb hJ0
    (Real.sqrt_pos.2 hv'0) (hv'eq.trans (Real.sq_sqrt hv'0.le).symm) hT
  have hZm : ∀ i, Measurable fun x : (C(ℝ≥0, ℝ) × (ℕ → ℝ)) × (ℕ → I) ↦
      √v' * (√T * (x.1.1 (ϱ (i + 1) x.1) - x.1.1 (ϱ i x.1))) := fun i ↦
    ((((continuous_eval.measurable.comp (measurable_fst.prodMk (hϱm (i + 1)))).sub
      (continuous_eval.measurable.comp (measurable_fst.prodMk (hϱm i)))).const_mul _).const_mul
        _).comp measurable_fst
  have hPm := measurable_pi_iff.2 fun i ↦ (hZm i).prodMk (hXm i)
  have hdoob := lintegral_iSup_sq_sum_pair_le hPm hlaw hdL hd0 T
  refine ⟨v', ϱ, fun i x ↦ m + sc * X i x, hJv, hϱm, fun i ↦ ((hXm i).const_mul sc).const_add m,
    hϱ0, ?_, ?_, ?_⟩
  · -- the law
    have h1 := congrArg (Measure.map fun (w : ℕ → ℝ × ℝ) (i : ℕ) ↦ m + sc * (w i).2) hlaw
    have h2 := Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ J)
      (f := fun _ (p : ℝ × ℝ) ↦ m + sc * p.2) fun _ ↦ by fun_prop
    rw [hJν] at h2
    rw [Measure.map_map (by fun_prop) hPm, h2] at h1
    exact h1
  · -- the marks
    have h1 : Measurable fun x : C(ℝ≥0, ℝ) × (ℕ → ℝ) ↦
        ⨆ n ≤ T, ENNReal.ofReal (((ϱ n x : ℝ) - n / T) ^ 2) :=
      Measurable.iSup fun n ↦ Measurable.iSup fun _ ↦ ENNReal.measurable_ofReal.comp
        (((hϱm n).coe_nnreal_real.sub_const _).pow_const 2)
    refine (measurePreserving_fst.lintegral_comp h1).trans_le
      (hbd.trans (ENNReal.ofReal_le_ofReal ?_))
    have h2 : √v' ^ 4 = v' ^ 2 := by
      rw [show √v' ^ 4 = (√v' ^ 2) ^ 2 by ring, Real.sq_sqrt hv'0.le]
    have h3 : (3 * q) ^ 4 / √v' ^ 4 ≤ 81 * q ^ 8 := by
      rw [h2, div_le_iff₀ (by positivity)]
      calc (3 * q) ^ 4 = 81 * q ^ 8 * (q⁻¹ ^ 2) ^ 2 := by field_simp; norm_num
        _ ≤ 81 * q ^ 8 * v' ^ 2 := by gcongr
    calc 4 * ((5 / 3 + 2 * √(2 / 3)) * ((3 * q) ^ 4 / √v' ^ 4)) / T
        ≤ 4 * ((5 / 3 + 2 * √(2 / 3)) * (81 * q ^ 8)) / T := by gcongr
      _ = 4 * ((5 / 3 + 2 * √(2 / 3)) * 81) * (q ^ 8 / T) := by ring
  · -- the errors
    have h1 : ∀ (x : (C(ℝ≥0, ℝ) × (ℕ → ℝ)) × (ℕ → I)) (n : ℕ),
        ENNReal.ofReal ((∑ i ∈ range n, ((m + sc * X i x - m) / (sc * √T) -
          √v' * (x.1.1 (ϱ (i + 1) x.1) - x.1.1 (ϱ i x.1)))) ^ 2) =
        ENNReal.ofReal (T : ℝ)⁻¹ * ENNReal.ofReal ((∑ i ∈ range n,
          (X i x - √v' * (√T * (x.1.1 (ϱ (i + 1) x.1) - x.1.1 (ϱ i x.1))))) ^ 2) := fun x n ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.sq_sqrt hTr.le, ← inv_pow, ← mul_pow,
        Real.sq_sqrt hTr.le, mul_sum]
      congr 2
      refine sum_congr rfl fun i _ ↦ ?_
      field_simp
      ring
    simp_rw [h1, ← ENNReal.mul_iSup]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hdoob _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (T : ℝ)⁻¹ * (4 * T * Var[fun p ↦ p.2 - p.1; J]) = 4 * Var[fun p ↦ p.2 - p.1; J] := by
          field_simp
      _ ≤ 4 * ((C + 1) / q) := by gcongr

end Incognita.P001
