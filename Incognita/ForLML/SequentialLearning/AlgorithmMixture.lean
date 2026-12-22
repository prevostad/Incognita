/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import LeanMachineLearning.SequentialLearning.Algorithms.Uniform
public import LeanMachineLearning.SequentialLearning.IonescuTulceaSpace

/-! # Kuhn's theorem: a randomization drawn once can be drawn along the history

An algorithm with an external randomization is a family `alg r` of algorithms and a law `P` of `r`:
`r` is drawn before the first round, and `alg r` is played. For finitely many actions, one LML
`Algorithm` (actions drawn from kernels of the history) gives the histories the same law, in every
environment (`Learning.exists_algorithm_lintegral_hist_eq`). Its policy after the
history `h` is the mean of the policies of the `alg r` under the posterior of `r` given `h`, whose
weight is the density of `h` under `alg r` with respect to the uniform algorithm (LML's
`Algorithm.density`); this density does not depend on the environment.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace Learning

variable {𝓞 𝓐 𝓨 : Type*} [MeasurableSpace 𝓞] [MeasurableSpace 𝓐] [MeasurableSpace 𝓨]
  [Finite 𝓐] [Nonempty 𝓐] [MeasurableSingletonClass 𝓐]

/-- One more round multiplies the density with respect to the uniform algorithm by the quotient of
the probabilities of the action played. -/
lemma Algorithm.density_uniform_succ_mul (alg : Algorithm 𝓞 𝓐 𝓨) (n : ℕ)
    (h : Hist 𝓞 𝓐 𝓨 (n + 1)) :
    alg.density uniform (n + 1) h * uniformOn (Set.univ : Set 𝓐)
        {(MeasurableEquiv.finSuccProd (Round 𝓞 𝓐 𝓨) n h).2.action} =
      alg.density uniform n (MeasurableEquiv.finSuccProd (Round 𝓞 𝓐 𝓨) n h).1 *
        alg.policy n ((MeasurableEquiv.finSuccProd (Round 𝓞 𝓐 𝓨) n h).1,
            (MeasurableEquiv.finSuccProd (Round 𝓞 𝓐 𝓨) n h).2.obs)
          {(MeasurableEquiv.finSuccProd (Round 𝓞 𝓐 𝓨) n h).2.action} := by
  rw [density, mul_assoc, ← Kernel.setLIntegral_rnDeriv
    (alg.absolutelyContinuous_uniform.policy n _) (measurableSet_singleton _),
    Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
    mul_comm (uniform.policy n _ _)]
  rfl

/-- **Kuhn's theorem** for finitely many actions: for a probability `P` on `R` and a jointly
measurable family `alg r` of algorithms, there is one algorithm whose histories have, in every
environment, the law of the histories of `alg r` with `r ∼ P` drawn before the first round. The
integrals over the histories of `alg r` are measurable in `r`. -/
theorem exists_algorithm_lintegral_hist_eq {R : Type*} [MeasurableSpace R] (P : Measure R)
    [IsProbabilityMeasure P] (alg : R → Algorithm 𝓞 𝓐 𝓨)
    (hm : ∀ n a, Measurable fun x : R × (Hist 𝓞 𝓐 𝓨 n × 𝓞) ↦ (alg x.1).policy n x.2 {a}) :
    ∃ alg' : Algorithm 𝓞 𝓐 𝓨, ∀ (env : Environment 𝓞 𝓐 𝓨) (n : ℕ)
      (f : Hist 𝓞 𝓐 𝓨 n → ℝ≥0∞), Measurable f →
        (Measurable fun r ↦ ∫⁻ ω, f (IT.hist n ω) ∂(trajMeasure (alg r) env)) ∧
        ∫⁻ ω, f (IT.hist n ω) ∂(trajMeasure alg' env) =
          ∫⁻ r, ∫⁻ ω, f (IT.hist n ω) ∂(trajMeasure (alg r) env) ∂P := by
  classical
  have := Fintype.ofFinite 𝓐
  set c : 𝓐 → ℝ≥0∞ := fun a ↦ uniformOn (Set.univ : Set 𝓐) {a} with hc
  have hc0 : ∀ a, c a ≠ 0 := fun a ↦ by
    simp [hc, uniformOn, ← pos_iff_ne_zero, cond_pos_of_inter_ne_zero]
  have hct : ∀ a, c a ≠ ∞ := fun a ↦ measure_ne_top _ _
  set D : (n : ℕ) → R → Hist 𝓞 𝓐 𝓨 n → ℝ≥0∞ :=
    fun n r h ↦ (alg r).density Algorithm.uniform n h with hD
  let e (n : ℕ) := MeasurableEquiv.finSuccProd (Round 𝓞 𝓐 𝓨) n
  have hDs : ∀ n r h, D (n + 1) r h = D n r (e n h).1 *
      (alg r).policy n ((e n h).1, (e n h).2.obs) {(e n h).2.action} * (c (e n h).2.action)⁻¹ := by
    intro n r h
    rw [← div_eq_mul_inv, ENNReal.eq_div_iff (hc0 _) (hct _), mul_comm]
    exact (alg r).density_uniform_succ_mul n h
  have hcm : Measurable c := measurable_of_finite _
  have hpm : ∀ n, Measurable fun x : (R × (Hist 𝓞 𝓐 𝓨 n × 𝓞)) × 𝓐 ↦
      (alg x.1.1).policy n x.1.2 {x.2} := fun n ↦ measurable_from_prod_countable_left (hm n)
  have hDm : ∀ n, Measurable fun x : R × Hist 𝓞 𝓐 𝓨 n ↦ D n x.1 x.2 := fun n ↦ by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have he : Measurable fun x : R × Hist 𝓞 𝓐 𝓨 (n + 1) ↦ e n x.2 :=
        (e n).measurable.comp measurable_snd
      have ha := Round.measurable_action.comp (measurable_snd.comp he)
      simp_rw [hDs]
      refine ((ih.comp (measurable_fst.prodMk (measurable_fst.comp he))).mul
        ((hpm n).comp ((measurable_fst.prodMk ((measurable_fst.comp he).prodMk
          (Round.measurable_obs.comp (measurable_snd.comp he)))).prodMk ha))).mul
        (hcm.comp ha).inv
  have hDb : ∀ n, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ r h, D n r h ≤ C := fun n ↦ by
    induction n with
    | zero => exact ⟨1, ENNReal.one_ne_top, fun r h ↦ le_rfl⟩
    | succ n ih =>
      obtain ⟨C, hC, hle⟩ := ih
      refine ⟨C * 1 * ∑ a, (c a)⁻¹, ENNReal.mul_ne_top (by simpa using hC)
        (ENNReal.sum_ne_top.2 fun a _ ↦ ENNReal.inv_ne_top.2 (hc0 a)), fun r h ↦ ?_⟩
      rw [hDs]
      gcongr
      · exact hle _ _
      · exact prob_le_one
      · exact Finset.single_le_sum (f := fun a ↦ (c a)⁻¹) (fun _ _ ↦ zero_le)
          (Finset.mem_univ _)
  -- the total weight of a history, and the weight of an action after it
  set Z : (n : ℕ) → Hist 𝓞 𝓐 𝓨 n → ℝ≥0∞ := fun n h ↦ ∫⁻ r, D n r h ∂P with hZ
  set N : (n : ℕ) → Hist 𝓞 𝓐 𝓨 n × 𝓞 → 𝓐 → ℝ≥0∞ :=
    fun n p a ↦ ∫⁻ r, D n r p.1 * (alg r).policy n p {a} ∂P with hN
  have hDmr : ∀ n h, Measurable fun r ↦ D n r h := fun n h ↦
    (hDm n).comp (measurable_id.prodMk measurable_const)
  have hDp : ∀ n (p : Hist 𝓞 𝓐 𝓨 n × 𝓞) a,
      Measurable fun r ↦ D n r p.1 * (alg r).policy n p {a} := fun n p a ↦
    (hDmr n p.1).mul ((hm n a).comp (measurable_id.prodMk measurable_const))
  have hZm : ∀ n, Measurable (Z n) := fun n ↦ (hDm n).lintegral_prod_left'
  have hNm : ∀ n a, Measurable fun p ↦ N n p a := fun n a ↦
    (((hDm n).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hm n a)).lintegral_prod_left'
  have hZt : ∀ n h, Z n h ≠ ∞ := fun n h ↦ by
    obtain ⟨C, hC, hle⟩ := hDb n
    exact ne_top_of_le_ne_top hC ((lintegral_mono fun r ↦ hle r h).trans (by simp))
  have hNZ : ∀ n p, ∑ a, N n p a = Z n p.1 := fun n p ↦ by
    simp only [hN, hZ]
    rw [← lintegral_finsetSum _ fun a _ ↦ hDp n p a]
    simp_rw [← Finset.mul_sum, sum_measure_singleton, Finset.coe_univ, measure_univ, mul_one]
  have hN0 : ∀ n p a, Z n p.1 = 0 → N n p a = 0 := fun n p a h ↦
    le_antisymm ((Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ a)).trans
      ((hNZ n p).trans h).le) (zero_le)
  -- the policy
  set w : (n : ℕ) → Hist 𝓞 𝓐 𝓨 n × 𝓞 → 𝓐 → ℝ≥0∞ :=
    fun n p a ↦ if Z n p.1 = 0 then c a else N n p a / Z n p.1 with hw
  have hwm : ∀ n a, Measurable fun p ↦ w n p a := fun n a ↦
    Measurable.ite ((hZm n).comp measurable_fst (measurableSet_singleton 0)) measurable_const
      ((hNm n a).div ((hZm n).comp measurable_fst))
  have hw1 : ∀ n p, ∑ a, w n p a = 1 := fun n p ↦ by
    by_cases h : Z n p.1 = 0
    · simp only [hw, h, ite_true, hc, sum_measure_singleton, Finset.coe_univ, measure_univ]
    · simp only [hw, h, ite_false, div_eq_mul_inv]
      rw [← Finset.sum_mul, hNZ, ENNReal.mul_inv_cancel h (hZt n p.1)]
  let κ : (n : ℕ) → Kernel (Hist 𝓞 𝓐 𝓨 n × 𝓞) 𝓐 := fun n ↦
    { toFun := fun p ↦ ∑ a, w n p a • Measure.dirac a
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
        exact Finset.measurable_sum _ fun a _ ↦ (hwm n a).mul_const _ }
  have hκ : ∀ n p a, κ n p {a} = w n p a := fun n p a ↦ by
    change (∑ b, w n p b • Measure.dirac b : Measure 𝓐) {a} = _
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  have hκM : ∀ n, IsMarkovKernel (κ n) := fun n ↦ ⟨fun p ↦ ⟨by
    rw [← Finset.coe_univ, ← sum_measure_singleton]
    simp_rw [hκ, hw1]⟩⟩
  let alg' : Algorithm 𝓞 𝓐 𝓨 := ⟨κ⟩
  -- its density is the total weight
  have hdens : ∀ n h, alg'.density Algorithm.uniform n h = Z n h := fun n ↦ by
    induction n with
    | zero => intro h; simp [hZ, hD]
    | succ n ih =>
      intro h
      have h1 : alg'.density Algorithm.uniform (n + 1) h * c (e n h).2.action =
          alg'.density Algorithm.uniform n (e n h).1 *
            w n ((e n h).1, (e n h).2.obs) (e n h).2.action :=
        (alg'.density_uniform_succ_mul n h).trans (by rw [← hκ])
      have h2 : Z n (e n h).1 * w n ((e n h).1, (e n h).2.obs) (e n h).2.action =
          N n ((e n h).1, (e n h).2.obs) (e n h).2.action := by
        by_cases h0 : Z n (e n h).1 = 0
        · rw [h0, zero_mul, hN0 _ _ _ h0]
        · simp only [hw, h0, ite_false]
          exact ENNReal.mul_div_cancel h0 (hZt _ _)
      rw [ih, h2] at h1
      rw [(ENNReal.eq_div_iff (hc0 _) (hct _)).2 ((mul_comm _ _).trans h1), div_eq_mul_inv]
      simp only [hN, hZ, hDs]
      rw [lintegral_mul_const _ (hDp n ((e n h).1, (e n h).2.obs) _)]
  -- the laws of the histories, from the uniform algorithm
  have hlaw : ∀ (a : Algorithm 𝓞 𝓐 𝓨) (env : Environment 𝓞 𝓐 𝓨) (n : ℕ)
      (f : Hist 𝓞 𝓐 𝓨 n → ℝ≥0∞), Measurable f →
      ∫⁻ ω, f (IT.hist n ω) ∂(trajMeasure a env) = ∫⁻ h, a.density Algorithm.uniform n h * f h
        ∂((trajMeasure Algorithm.uniform env).map (IT.hist n)) := by
    intro a env n f hf
    have h := (IT.isAlgEnvSeq_trajMeasure a env).hasLaw_history_withDensity
      (IT.isAlgEnvSeq_trajMeasure Algorithm.uniform env) a.absolutelyContinuous_uniform n
    exact (h.lintegral_comp hf.aemeasurable).trans
      (lintegral_withDensity_eq_lintegral_mul _ (a.measurable_density _ n) hf)
  refine ⟨alg', fun env n f hf ↦ ⟨?_, ?_⟩⟩
  · simp_rw [hlaw _ env n f hf]
    exact ((hDm n).mul (hf.comp measurable_snd)).lintegral_prod_right'
  · simp_rw [hlaw _ env n f hf, hdens]
    rw [lintegral_lintegral_swap ((hDm n).mul (hf.comp measurable_snd)).aemeasurable]
    exact lintegral_congr fun h ↦ (lintegral_mul_const _ (hDmr n h)).symm

end Learning
