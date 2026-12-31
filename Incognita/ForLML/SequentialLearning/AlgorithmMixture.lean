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
environment (`Learning.lintegral_hist_mixture`). It is `Learning.Algorithm.mixture`: its policy
after the history `h` is the mean of the policies of the `alg r` under the posterior of `r` given
`h`, whose weight is the density of `h` under `alg r` with respect to the uniform algorithm (LML's
`Algorithm.density`); this density does not depend on the environment.

## Main definitions

* `Learning.Algorithm.mixtureWeight`, `Learning.Algorithm.mixtureProb`: the total weight of a
  history, and the probability of an action after it.
* `Learning.Algorithm.mixturePolicy`, `Learning.Algorithm.mixture`: the algorithm.

## Main statements

* `Learning.lintegral_hist_mixture`: Kuhn's theorem for `Algorithm.mixture`;
  `Learning.exists_algorithm_lintegral_hist_eq`: the existence only.
* `Learning.Algorithm.policy_mixture_congr`: the policy of a mixture at the round `n` depends only
  on the densities and on the policies at the round `n`.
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

/-! ### The mixture of a family of algorithms -/

namespace Algorithm

variable {R : Type*} [MeasurableSpace R]

/-- The **total weight** of the history `h`: the mean over `r ∼ P` of the density of `h` under
`alg r` with respect to the uniform algorithm. -/
noncomputable def mixtureWeight (P : Measure R) (alg : R → Algorithm 𝓞 𝓐 𝓨) (n : ℕ)
    (h : Hist 𝓞 𝓐 𝓨 n) : ℝ≥0∞ :=
  ∫⁻ r, (alg r).density uniform n h ∂P

/-- The **probability of the action `a`** after the history and the observation `p`, for the
mixture of the `alg r`, `r ∼ P`: the mean of the probabilities of `a` under the `alg r`, weighted by
the densities of the history. After a history of weight `0` it is the uniform probability. -/
noncomputable def mixtureProb (P : Measure R) (alg : R → Algorithm 𝓞 𝓐 𝓨) (n : ℕ)
    (p : Hist 𝓞 𝓐 𝓨 n × 𝓞) (a : 𝓐) : ℝ≥0∞ :=
  if mixtureWeight P alg n p.1 = 0 then uniformOn (Set.univ : Set 𝓐) {a}
  else (∫⁻ r, (alg r).density uniform n p.1 * (alg r).policy n p {a} ∂P) /
    mixtureWeight P alg n p.1

omit [Nonempty 𝓐] in
private lemma uniformOn_singleton_ne_zero (a : 𝓐) : uniformOn (Set.univ : Set 𝓐) {a} ≠ 0 := by
  simp [uniformOn, ← pos_iff_ne_zero, cond_pos_of_inter_ne_zero]

/-- The density with respect to the uniform algorithm after one more round. -/
lemma density_uniform_succ (alg : Algorithm 𝓞 𝓐 𝓨) (n : ℕ) (h : Hist 𝓞 𝓐 𝓨 (n + 1)) :
    alg.density uniform (n + 1) h =
      alg.density uniform n (MeasurableEquiv.finSuccProd (Round 𝓞 𝓐 𝓨) n h).1 *
        alg.policy n ((MeasurableEquiv.finSuccProd (Round 𝓞 𝓐 𝓨) n h).1,
            (MeasurableEquiv.finSuccProd (Round 𝓞 𝓐 𝓨) n h).2.obs)
          {(MeasurableEquiv.finSuccProd (Round 𝓞 𝓐 𝓨) n h).2.action} *
        (uniformOn (Set.univ : Set 𝓐)
          {(MeasurableEquiv.finSuccProd (Round 𝓞 𝓐 𝓨) n h).2.action})⁻¹ := by
  rw [← div_eq_mul_inv, ENNReal.eq_div_iff (uniformOn_singleton_ne_zero _) (measure_ne_top _ _),
    mul_comm]
  exact alg.density_uniform_succ_mul n h

/-- The density with respect to the uniform algorithm is bounded, uniformly in the algorithm. -/
lemma exists_density_uniform_le (n : ℕ) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ (alg : Algorithm 𝓞 𝓐 𝓨) (h : Hist 𝓞 𝓐 𝓨 n), alg.density uniform n h ≤ C := by
  have := Fintype.ofFinite 𝓐
  induction n with
  | zero => exact ⟨1, ENNReal.one_ne_top, fun r h ↦ le_rfl⟩
  | succ n ih =>
    obtain ⟨C, hC, hle⟩ := ih
    refine ⟨C * 1 * ∑ a : 𝓐, (uniformOn (Set.univ : Set 𝓐) {a})⁻¹,
      ENNReal.mul_ne_top (by simpa using hC) (ENNReal.sum_ne_top.2 fun a _ ↦
        ENNReal.inv_ne_top.2 (uniformOn_singleton_ne_zero a)), fun r h ↦ ?_⟩
    rw [density_uniform_succ]
    gcongr
    · exact hle _ _
    · exact prob_le_one
    · exact Finset.single_le_sum (f := fun a : 𝓐 ↦ (uniformOn (Set.univ : Set 𝓐) {a})⁻¹)
        (fun _ _ ↦ zero_le) (Finset.mem_univ _)

variable (P : Measure R) [IsProbabilityMeasure P] (alg : R → Algorithm 𝓞 𝓐 𝓨)

lemma mixtureWeight_ne_top (n : ℕ) (h : Hist 𝓞 𝓐 𝓨 n) : mixtureWeight P alg n h ≠ ∞ := by
  obtain ⟨C, hC, hle⟩ := exists_density_uniform_le (𝓞 := 𝓞) (𝓐 := 𝓐) (𝓨 := 𝓨) n
  exact ne_top_of_le_ne_top hC ((lintegral_mono fun r ↦ hle (alg r) h).trans (by simp))

section Measurability

variable {alg}
  (hm : ∀ n a, Measurable fun x : R × (Hist 𝓞 𝓐 𝓨 n × 𝓞) ↦ (alg x.1).policy n x.2 {a})

include hm

lemma measurable_density_uniform_uncurry (n : ℕ) :
    Measurable fun x : R × Hist 𝓞 𝓐 𝓨 n ↦ (alg x.1).density uniform n x.2 := by
  have hpm : ∀ n, Measurable fun x : (R × (Hist 𝓞 𝓐 𝓨 n × 𝓞)) × 𝓐 ↦
      (alg x.1.1).policy n x.1.2 {x.2} := fun n ↦ measurable_from_prod_countable_left (hm n)
  have hcm : Measurable fun a : 𝓐 ↦ uniformOn (Set.univ : Set 𝓐) {a} := measurable_of_finite _
  let e (n : ℕ) := MeasurableEquiv.finSuccProd (Round 𝓞 𝓐 𝓨) n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have he : Measurable fun x : R × Hist 𝓞 𝓐 𝓨 (n + 1) ↦ e n x.2 :=
      (e n).measurable.comp measurable_snd
    have ha := Round.measurable_action.comp (measurable_snd.comp he)
    simp_rw [density_uniform_succ]
    exact ((ih.comp (measurable_fst.prodMk (measurable_fst.comp he))).mul
      ((hpm n).comp ((measurable_fst.prodMk ((measurable_fst.comp he).prodMk
        (Round.measurable_obs.comp (measurable_snd.comp he)))).prodMk ha))).mul
      (hcm.comp ha).inv

lemma measurable_density_mul_policy (n : ℕ) (p : Hist 𝓞 𝓐 𝓨 n × 𝓞) (a : 𝓐) :
    Measurable fun r ↦ (alg r).density uniform n p.1 * (alg r).policy n p {a} :=
  ((measurable_density_uniform_uncurry hm n).comp (measurable_id.prodMk measurable_const)).mul
    ((hm n a).comp (measurable_id.prodMk measurable_const))

lemma measurable_mixtureWeight (n : ℕ) : Measurable (mixtureWeight P alg n) :=
  (measurable_density_uniform_uncurry hm n).lintegral_prod_left'

lemma measurable_mixtureProb (n : ℕ) (a : 𝓐) :
    Measurable fun p ↦ mixtureProb P alg n p a :=
  Measurable.ite (((measurable_mixtureWeight P hm n).comp measurable_fst)
    (measurableSet_singleton 0)) measurable_const
    ((((measurable_density_uniform_uncurry hm n).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hm n a)).lintegral_prod_left'.div
        ((measurable_mixtureWeight P hm n).comp measurable_fst))

omit [IsProbabilityMeasure P] in
lemma sum_lintegral_density_mul_policy [Fintype 𝓐] (n : ℕ) (p : Hist 𝓞 𝓐 𝓨 n × 𝓞) :
    ∑ a, ∫⁻ r, (alg r).density uniform n p.1 * (alg r).policy n p {a} ∂P =
      mixtureWeight P alg n p.1 := by
  rw [← lintegral_finsetSum _ fun a _ ↦ measurable_density_mul_policy hm n p a]
  simp_rw [← Finset.mul_sum, sum_measure_singleton, Finset.coe_univ, measure_univ, mul_one]
  rfl

lemma sum_mixtureProb [Fintype 𝓐] (n : ℕ) (p : Hist 𝓞 𝓐 𝓨 n × 𝓞) :
    ∑ a, mixtureProb P alg n p a = 1 := by
  by_cases h : mixtureWeight P alg n p.1 = 0
  · simp only [mixtureProb, h, ite_true, sum_measure_singleton, Finset.coe_univ, measure_univ]
  · simp only [mixtureProb, h, ite_false, div_eq_mul_inv]
    rw [← Finset.sum_mul, sum_lintegral_density_mul_policy P hm,
      ENNReal.mul_inv_cancel h (mixtureWeight_ne_top P alg n p.1)]

/-- The weight of a history multiplied by the probability of an action after it. -/
lemma mixtureWeight_mul_mixtureProb (n : ℕ) (p : Hist 𝓞 𝓐 𝓨 n × 𝓞) (a : 𝓐) :
    mixtureWeight P alg n p.1 * mixtureProb P alg n p a =
      ∫⁻ r, (alg r).density uniform n p.1 * (alg r).policy n p {a} ∂P := by
  have := Fintype.ofFinite 𝓐
  by_cases h0 : mixtureWeight P alg n p.1 = 0
  · rw [h0, zero_mul]
    exact (le_antisymm ((Finset.single_le_sum (f := fun a ↦
      ∫⁻ r, (alg r).density uniform n p.1 * (alg r).policy n p {a} ∂P) (fun _ _ ↦ zero_le)
      (Finset.mem_univ a)).trans ((sum_lintegral_density_mul_policy P hm n p).trans h0).le)
      zero_le).symm
  · simp only [mixtureProb, h0, ite_false]
    exact ENNReal.mul_div_cancel h0 (mixtureWeight_ne_top P alg n p.1)

end Measurability

variable (hm : ∀ n a, Measurable fun x : R × (Hist 𝓞 𝓐 𝓨 n × 𝓞) ↦ (alg x.1).policy n x.2 {a})

/-- The policy of the mixture at the round `n`: the action `a` has the probability `mixtureProb`. -/
noncomputable def mixturePolicy (n : ℕ) : Kernel (Hist 𝓞 𝓐 𝓨 n × 𝓞) 𝓐 where
  toFun p := Measure.sum fun a ↦ mixtureProb P alg n p a • Measure.dirac a
  measurable' := by
    have := Fintype.ofFinite 𝓐
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [Measure.sum_apply _ hs, smul_apply, smul_eq_mul, tsum_fintype]
    exact Finset.measurable_sum _ fun a _ ↦ (measurable_mixtureProb P hm n a).mul_const _

instance (n : ℕ) : IsMarkovKernel (mixturePolicy P alg hm n) := ⟨fun p ↦ ⟨by
  have := Fintype.ofFinite 𝓐
  change (Measure.sum fun a ↦ mixtureProb P alg n p a • Measure.dirac a) Set.univ = 1
  rw [Measure.sum_apply _ .univ, tsum_fintype]
  simpa using sum_mixtureProb P hm n p⟩⟩

/-- The **mixture** of the algorithms `alg r`, `r ∼ P`: the algorithm that plays, after a history,
the action `a` with the probability `mixtureProb`. Its histories have, in every environment, the law
of the histories of `alg r` with `r ∼ P` drawn once, before the first round
(`Learning.lintegral_hist_mixture`): this is an internal randomization drawn in advance, as one LML
algorithm. -/
noncomputable def mixture : Algorithm 𝓞 𝓐 𝓨 where
  policy := mixturePolicy P alg hm

lemma mixture_policy (n : ℕ) (p : Hist 𝓞 𝓐 𝓨 n × 𝓞) :
    (mixture P alg hm).policy n p =
      Measure.sum fun a ↦ mixtureProb P alg n p a • Measure.dirac a := rfl

lemma mixture_policy_singleton (n : ℕ) (p : Hist 𝓞 𝓐 𝓨 n × 𝓞) (a : 𝓐) :
    (mixture P alg hm).policy n p {a} = mixtureProb P alg n p a := by
  rw [mixture_policy, Measure.sum_apply _ (measurableSet_singleton a),
    tsum_eq_single a fun b hb ↦ by simp [hb]]
  simp

/-- The policy of a mixture after a history depends only on the densities of this history and on the
policies after it. -/
lemma policy_mixture_congr {alg' : R → Algorithm 𝓞 𝓐 𝓨}
    (hm' : ∀ n a, Measurable fun x : R × (Hist 𝓞 𝓐 𝓨 n × 𝓞) ↦ (alg' x.1).policy n x.2 {a})
    {n : ℕ} {p p' : Hist 𝓞 𝓐 𝓨 n × 𝓞}
    (hd : ∀ r, (alg r).density uniform n p.1 = (alg' r).density uniform n p'.1)
    (hp : ∀ r, (alg r).policy n p = (alg' r).policy n p') :
    (mixture P alg hm).policy n p = (mixture P alg' hm').policy n p' := by
  have h (a : 𝓐) : mixtureProb P alg n p a = mixtureProb P alg' n p' a := by
    have hw : mixtureWeight P alg n p.1 = mixtureWeight P alg' n p'.1 := by
      simp only [mixtureWeight, hd]
    unfold mixtureProb
    simp_rw [hd, hp]
    rw [hw]
  simp only [mixture_policy, h]

/-- The density of a history under the mixture is its total weight. -/
lemma density_mixture (n : ℕ) (h : Hist 𝓞 𝓐 𝓨 n) :
    (mixture P alg hm).density uniform n h = mixtureWeight P alg n h := by
  induction n with
  | zero => simp [mixtureWeight]
  | succ n ih =>
    set p := MeasurableEquiv.finSuccProd (Round 𝓞 𝓐 𝓨) n h with hp
    have h1 := mixtureWeight_mul_mixtureProb P hm n (p.1, p.2.obs) p.2.action
    rw [density_uniform_succ, ih, mixture_policy_singleton, ← hp, h1, mixtureWeight,
      ← lintegral_mul_const _ (measurable_density_mul_policy hm n (p.1, p.2.obs) _)]
    simp only [density_uniform_succ, hp]

end Algorithm

/-- The law of the histories, from the uniform algorithm. -/
private lemma lintegral_hist_eq_density (alg : Algorithm 𝓞 𝓐 𝓨) (env : Environment 𝓞 𝓐 𝓨) (n : ℕ)
    {f : Hist 𝓞 𝓐 𝓨 n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (IT.hist n ω) ∂(trajMeasure alg env) = ∫⁻ h, alg.density Algorithm.uniform n h * f h
      ∂((trajMeasure Algorithm.uniform env).map (IT.hist n)) := by
  have h := (IT.isAlgEnvSeq_trajMeasure alg env).hasLaw_history_withDensity
    (IT.isAlgEnvSeq_trajMeasure Algorithm.uniform env) alg.absolutelyContinuous_uniform n
  exact (h.lintegral_comp hf.aemeasurable).trans
    (lintegral_withDensity_eq_lintegral_mul _ (alg.measurable_density _ n) hf)

/-- **Kuhn's theorem** for finitely many actions: for a probability `P` on `R` and a jointly
measurable family `alg r` of algorithms, the histories of `Algorithm.mixture P alg hm` have, in
every environment, the law of the histories of `alg r` with `r ∼ P` drawn before the first round.
The integrals over the histories of `alg r` are measurable in `r`. -/
theorem lintegral_hist_mixture {R : Type*} [MeasurableSpace R] (P : Measure R)
    [IsProbabilityMeasure P] (alg : R → Algorithm 𝓞 𝓐 𝓨)
    (hm : ∀ n a, Measurable fun x : R × (Hist 𝓞 𝓐 𝓨 n × 𝓞) ↦ (alg x.1).policy n x.2 {a})
    (env : Environment 𝓞 𝓐 𝓨) (n : ℕ) {f : Hist 𝓞 𝓐 𝓨 n → ℝ≥0∞} (hf : Measurable f) :
    (Measurable fun r ↦ ∫⁻ ω, f (IT.hist n ω) ∂(trajMeasure (alg r) env)) ∧
      ∫⁻ ω, f (IT.hist n ω) ∂(trajMeasure (Algorithm.mixture P alg hm) env) =
        ∫⁻ r, ∫⁻ ω, f (IT.hist n ω) ∂(trajMeasure (alg r) env) ∂P := by
  have hD := Algorithm.measurable_density_uniform_uncurry hm n
  constructor
  · simp_rw [lintegral_hist_eq_density _ env n hf]
    exact (hD.mul (hf.comp measurable_snd)).lintegral_prod_right'
  · simp_rw [lintegral_hist_eq_density _ env n hf, Algorithm.density_mixture]
    rw [lintegral_lintegral_swap (hD.mul (hf.comp measurable_snd)).aemeasurable]
    exact lintegral_congr fun h ↦ (lintegral_mul_const _
      (hD.comp (measurable_id.prodMk measurable_const))).symm

/-- **Kuhn's theorem**, existence: one algorithm gives the histories, in every environment, the law
of the histories of `alg r` with `r ∼ P` drawn before the first round. It is
`Algorithm.mixture P alg hm` (`lintegral_hist_mixture`). -/
theorem exists_algorithm_lintegral_hist_eq {R : Type*} [MeasurableSpace R] (P : Measure R)
    [IsProbabilityMeasure P] (alg : R → Algorithm 𝓞 𝓐 𝓨)
    (hm : ∀ n a, Measurable fun x : R × (Hist 𝓞 𝓐 𝓨 n × 𝓞) ↦ (alg x.1).policy n x.2 {a}) :
    ∃ alg' : Algorithm 𝓞 𝓐 𝓨, ∀ (env : Environment 𝓞 𝓐 𝓨) (n : ℕ)
      (f : Hist 𝓞 𝓐 𝓨 n → ℝ≥0∞), Measurable f →
        (Measurable fun r ↦ ∫⁻ ω, f (IT.hist n ω) ∂(trajMeasure (alg r) env)) ∧
        ∫⁻ ω, f (IT.hist n ω) ∂(trajMeasure alg' env) =
          ∫⁻ r, ∫⁻ ω, f (IT.hist n ω) ∂(trajMeasure (alg r) env) ∂P :=
  ⟨Algorithm.mixture P alg hm, fun env n _ hf ↦ lintegral_hist_mixture P alg hm env n hf⟩

end Learning
