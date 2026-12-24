/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.MixtureLower
public import Incognita.StochasticBandits.ExpFamilyClasses
public import LMLExplore.Bandits.ArrayModel.Basic

/-! # P009, `lem:mixture` for the counts of a bandit

`lem:mixture`(i) (`mixture_lower`) is stated for a stopping time of the samples of one law, on one
measurable space with a measure for each parameter. The lower bounds of
[INC-P009, Theorem `thm:lower`] apply it to the count of an arm `k` of a learner, on instances
`θ t` in which only the parameter `t` of `k` varies. The common space is LML's array model
(`Bandits.ArrayModel`): the samples `X_i` are the row of `k` of the array of rewards, and the
randomization `U` is the pair of the learner's uniform variables and the other rows.

* `measurableSet_pullCount_le_array` [INC-P009, Lemma `lem:stopping`, in the array model]:
  `{N_k(T) ≤ n}` is read from `U` and the first `n` samples of `k`. (`counts_stopping_time` is the
  same fact for the stacks `rewardByCount` of a given run, whose space depends on the instance.)
* `indepFun_array_row`, `hasLaw_array_others`: `U` is independent of the row of `k`, and its law
  does not involve the law of `k`.
* `array_setting`, `array_cost_le`, `le_measureReal_of_array`: the hypotheses of `lem:mixture` for
  the truncated count `N_k(T) ∧ M`, and its conclusion under `trajMeasure`; they do not depend on
  the part of the lemma.
* `mixture_lower_count`: `lem:mixture`(i) with `ε = 1` for `N_k(T) ∧ M`, under `trajMeasure`.
-/

@[expose] public section

open MeasureTheory Learning Bandits Bandits.ArrayModel Set

open ProbabilityTheory (cgf integrableExpSet HasLaw iIndepFun IndepFun Kernel IsMarkovKernel)

namespace Incognita.P009

open StochasticBandits

section ArrayModel

variable {α : Type*} [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [StandardBorelSpace α] [Nonempty α] [Countable α]

/-- [INC-P009, Lemma `lem:stopping`, in the array model] The event `{N_k(T) ≤ n}` is measurable for
the learner's randomization, the rows of the other arms and the first `n` entries of the row of
`k`. -/
lemma measurableSet_pullCount_le_array (alg : Algorithm Unit α ℝ) (k : α) (T n : ℕ) :
    @MeasurableSet (ProbSpace α ℝ) (MeasurableSpace.comap
      (fun ω ↦ ((ω.1, fun p : {j // j ≠ k} × ℕ ↦ ω.2 p.2 p.1), fun i : Fin n ↦ ω.2 i k))
      inferInstance) {ω | pullCount (action alg) k T ω ≤ n} := by
  -- the array read from `U` and the first `n` samples, completed by `0`
  let y : ((ℕ → unitInterval) × ({j // j ≠ k} × ℕ → ℝ)) × (Fin n → ℝ) → ProbSpace α ℝ :=
    fun q ↦ (q.1.1, fun i j ↦
      if hj : j = k then (if hi : i < n then q.2 ⟨i, hi⟩ else 0) else q.1.2 (⟨j, hj⟩, i))
  have hy : Measurable y := by
    refine Measurable.prodMk (by fun_prop) (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2
      fun j ↦ ?_)
    by_cases hj : j = k
    · by_cases hi : i < n
      · simp only [hj, hi, dite_true]; fun_prop
      · simp only [hj, hi, dite_true, dite_false]; fun_prop
    · simp only [hj, dite_false]; fun_prop
  refine ⟨{q | pullCount (action alg) k T (y q) ≤ n},
    ((measurable_pullCount (measurable_action alg) k T).comp hy) measurableSet_Iic, ?_⟩
  ext ω
  simp only [mem_preimage, mem_ofPred_eq]
  set ω' := y ((ω.1, fun p : {j // j ≠ k} × ℕ ↦ ω.2 p.2 p.1), fun i : Fin n ↦ ω.2 i k) with hω'
  -- two arrays that agree except after the `n`-th sample of `k` give the same count up to `n`
  have key : ∀ ω₁ ω₂ : ProbSpace α ℝ, ω₁.1 = ω₂.1 →
      (∀ i j, (j = k → i < n) → ω₁.2 i j = ω₂.2 i j) →
      pullCount (action alg) k T ω₁ ≤ n → pullCount (action alg) k T ω₂ ≤ n := by
    intro ω₁ ω₂ h1 h2 h
    rw [pullCount_action_eq, ← hist_congr alg T (fun i _ ↦ congrFun h1 i)
      (fun i j hi ↦ h2 i j fun hj ↦ (hj ▸ hi).trans_le h), ← pullCount_action_eq]
    exact h
  have hag : ∀ i j, (j = k → i < n) → ω'.2 i j = ω.2 i j := by
    intro i j hij
    by_cases hj : j = k
    · simp [hω', y, hj, hij hj]
    · simp [hω', y, hj]
  exact ⟨key ω' ω rfl hag, key ω ω' rfl fun i j h ↦ (hag i j h).symm⟩

omit [DecidableEq α] [StandardBorelSpace α] [Nonempty α] [MeasurableSingletonClass α]
  [Countable α] in
/-- In the array model, the learner's randomization and the rows of the other arms are independent
of the row of `k`. -/
lemma indepFun_array_row (ν : Kernel α ℝ) [IsMarkovKernel ν] (k : α) :
    IndepFun (fun ω : ProbSpace α ℝ ↦ (ω.1, fun p : {j // j ≠ k} × ℕ ↦ ω.2 p.2 p.1))
      (fun ω i ↦ ω.2 i k) (arrayMeasure ν) := by
  have h := (iIndepFun_eval_streamMeasure ν).indepFun_set {p | p.2 = k} {p | p.2 ≠ k}
    (disjoint_left.2 fun p hp hp' ↦ hp' hp) (fun p ↦ by fun_prop)
  have h' := h.comp (φ := fun x (i : ℕ) ↦ x ⟨(i, k), rfl⟩)
    (ψ := fun x (p : {j // j ≠ k} × ℕ) ↦ x ⟨(p.2, p.1), p.1.property⟩)
    (by fun_prop) (by fun_prop)
  exact (h'.snd_prod (μ := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))
    (by fun_prop) (by fun_prop)).symm

omit [DecidableEq α] [StandardBorelSpace α] [Nonempty α] [MeasurableSingletonClass α]
  [Countable α] in
/-- In the array model, the law of the learner's randomization and of the rows of the arms other
than `k` does not involve the law of `k`. -/
lemma hasLaw_array_others (ν : Kernel α ℝ) [IsMarkovKernel ν] (k : α) :
    HasLaw (fun ω : ProbSpace α ℝ ↦ (ω.1, fun p : {j // j ≠ k} × ℕ ↦ ω.2 p.2 p.1))
      ((Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)).prod
        (Measure.infinitePi fun p : {j // j ≠ k} × ℕ ↦ ν p.1)) (arrayMeasure ν) := by
  have hi := (iIndepFun_eval_streamMeasure ν).precomp
    (g := fun q : {j // j ≠ k} × ℕ ↦ (q.2, (q.1 : α))) fun q q' hq ↦
      Prod.ext (Subtype.ext (Prod.mk.inj hq).2) (Prod.mk.inj hq).1
  have h := hi.hasLaw_infinitePi (μ := fun q : {j // j ≠ k} × ℕ ↦ ν q.1)
    (fun q ↦ hasLaw_eval_eval_streamMeasure ν q.2 (q.1 : α))
    (measurable_pi_iff.2 fun q ↦ by fun_prop).aemeasurable
  refine ⟨by fun_prop, ?_⟩
  rw [← h.map_eq, arrayMeasure]
  have := Measure.map_prod_map (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))
    (streamMeasure ν) measurable_id
    (g := fun ω (q : {j // j ≠ k} × ℕ) ↦ ω q.2 (q.1 : α)) (by fun_prop)
  rw [Measure.map_id] at this
  rw [this]
  rfl

end ArrayModel

section Mixture

variable {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- [INC-P009, Lemma `lem:stopping`, in the array model] The truncated count `N_k(T) ∧ M` is a
stopping time of the samples of `k`: `{N_k(T) ∧ M ≤ n}` is read from the randomization and the first
`n` samples. -/
lemma measurableSet_truncated_count_le_array [Nonempty α] (alg : Algorithm Unit α ℝ) (k : α)
    (T M n : ℕ) : @MeasurableSet (ProbSpace α ℝ) (MeasurableSpace.comap
      (fun ω ↦ ((ω.1, fun p : {j // j ≠ k} × ℕ ↦ ω.2 p.2 p.1), fun i : Fin n ↦ ω.2 i k))
      inferInstance) {ω | ((min (pullCount (action alg) k T ω) M : ℕ) : ℕ∞) ≤ n} := by
  rcases le_or_gt M n with h | h
  · convert MeasurableSet.univ using 1
    exact eq_univ_of_forall fun ω ↦ by simp [h]
  · convert measurableSet_pullCount_le_array alg k T n using 1
    ext ω
    simp [h.not_ge]

omit [Finite α] in
/-- A truncated count is integrable. -/
lemma integrable_truncated_count (alg : Algorithm Unit α ℝ) (k : α) (T M : ℕ) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] : Integrable (fun ω ↦ ((min (pullCount IT.action k T ω) M : ℕ) : ℝ))
      (trajMeasure alg (Environment.bandit ν)) := by
  refine Integrable.of_bound ((measurable_from_top (f := fun m : ℕ ↦ ((min m M : ℕ) : ℝ))
    |>.comp (measurable_pullCount IT.measurable_action k T)).aestronglyMeasurable) M
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast min_le_right _ _

omit [DecidableEq α] in
/-- The probabilistic hypotheses of `lem:mixture` for the arm `k` in the array model, on instances
`θ t`, `t ∈ W`, having the parameter `t` at `k` and the same parameters at the other arms: the
samples of `k` are i.i.d. of law `P_t` and independent of the randomization, whose law does not
depend on `t`. -/
lemma array_setting {𝔪 : Measure ℝ} (k : α) {θ : ℝ → α → ℝ} (hθk : ∀ t, θ t k = t)
    (hθ : ∀ t t', ∀ j ≠ k, θ t j = θ t' j) {W : Set ℝ}
    (hν : ∀ t ∈ W, IsMarkovKernel (expFamilyBandit 𝔪 (θ t))) {ϑ : ℝ} (hϑ : ϑ ∈ W) :
    ∀ t ∈ W, IsProbabilityMeasure (arrayMeasure (expFamilyBandit 𝔪 (θ t))) ∧
      (∀ i : ℕ, HasLaw (fun ω : ProbSpace α ℝ ↦ ω.2 i k) (𝔪.expFamily id t)
        (arrayMeasure (expFamilyBandit 𝔪 (θ t)))) ∧
      iIndepFun (fun (i : ℕ) (ω : ProbSpace α ℝ) ↦ ω.2 i k)
        (arrayMeasure (expFamilyBandit 𝔪 (θ t))) ∧
      IndepFun (fun ω : ProbSpace α ℝ ↦ (ω.1, fun p : {j // j ≠ k} × ℕ ↦ ω.2 p.2 p.1))
        (fun ω i ↦ ω.2 i k) (arrayMeasure (expFamilyBandit 𝔪 (θ t))) ∧
      (arrayMeasure (expFamilyBandit 𝔪 (θ t))).map
          (fun ω ↦ (ω.1, fun p : {j // j ≠ k} × ℕ ↦ ω.2 p.2 p.1)) =
        (arrayMeasure (expFamilyBandit 𝔪 (θ ϑ))).map
          (fun ω ↦ (ω.1, fun p : {j // j ≠ k} × ℕ ↦ ω.2 p.2 p.1)) := by
  intro t ht
  have := hν t ht
  have := hν ϑ hϑ
  refine ⟨inferInstance, fun i ↦ ?_, ?_, indepFun_array_row _ k, ?_⟩
  · simpa only [expFamilyBandit_apply, hθk] using
      hasLaw_snd_apply_arrayMeasure (expFamilyBandit 𝔪 (θ t)) i k
  · exact (iIndepFun_snd_apply_prod_streamMeasure _ _).precomp
      (g := fun i : ℕ ↦ (i, k)) fun _ _ h ↦ (Prod.mk.inj h).1
  · rw [(hasLaw_array_others (expFamilyBandit 𝔪 (θ t)) k).map_eq,
      (hasLaw_array_others (expFamilyBandit 𝔪 (θ ϑ)) k).map_eq]
    simp only [expFamilyBandit_apply]
    congr 2
    funext p
    rw [hθ t ϑ _ p.1.property]

/-- The cost (`eq:H`) of a truncated count under `trajMeasure`, read in the array model. -/
lemma array_cost_le [Nonempty α] (alg : Algorithm Unit α ℝ) (k : α) (T M : ℕ) (ν : Kernel α ℝ)
    [IsMarkovKernel ν] {I L : ℝ} (hI : 0 ≤ I)
    (h : I * ∫ ω, ((min (pullCount IT.action k T ω) M : ℕ) : ℝ)
      ∂(trajMeasure alg (Environment.bandit ν)) ≤ L) :
    ENNReal.ofReal I * ∫⁻ ω, (((min (pullCount (action alg) k T ω) M : ℕ) : ℕ∞) : ENNReal)
      ∂(arrayMeasure ν) ≤ ENNReal.ofReal L := by
  have hg : Measurable fun ω : ℕ → Round Unit α ℝ ↦
      ((min (pullCount IT.action k T ω) M : ℕ) : ENNReal) :=
    (measurable_from_top (f := fun m : ℕ ↦ ((min m M : ℕ) : ENNReal))).comp
      (measurable_pullCount IT.measurable_action k T)
  have hlaw := (isAlgEnvSeq_arrayMeasure alg ν).hasLaw_trajectory.lintegral_comp hg.aemeasurable
  simp only [ENat.toENNReal_coe]
  refine (congrArg _ hlaw).trans_le ?_
  have h' := ofReal_integral_eq_lintegral_ofReal (integrable_truncated_count alg k T M ν)
    (.of_forall fun ω ↦ Nat.cast_nonneg _)
  simp only [ENNReal.ofReal_natCast] at h'
  rw [← h', ← ENNReal.ofReal_mul hI]
  exact ENNReal.ofReal_le_ofReal h

/-- A lower bound on the probability of `{N_k(T) ∧ M ≤ x}` in the array model holds under
`trajMeasure`. -/
lemma le_measureReal_of_array [Nonempty α] (alg : Algorithm Unit α ℝ) (k : α) (T M : ℕ)
    (ν : Kernel α ℝ) [IsMarkovKernel ν] {x p : ℝ} (hx : 0 ≤ x)
    (h : ENNReal.ofReal p ≤ arrayMeasure ν {ω |
      (((min (pullCount (action alg) k T ω) M : ℕ) : ℕ∞) : ENNReal) ≤ ENNReal.ofReal x}) :
    p ≤ (trajMeasure alg (Environment.bandit ν)).real
      {ω | ((min (pullCount IT.action k T ω) M : ℕ) : ℝ) ≤ x} := by
  have : Countable α := Finite.to_countable
  have hset : MeasurableSet {m : ℕ | ((min m M : ℕ) : ℝ) ≤ x} := .of_discrete
  have e : (arrayMeasure ν) (pullCount (action alg) k T ⁻¹' {m | ((min m M : ℕ) : ℝ) ≤ x}) =
      (trajMeasure alg (Environment.bandit ν))
        (pullCount IT.action k T ⁻¹' {m | ((min m M : ℕ) : ℝ) ≤ x}) := by
    rw [← (isAlgEnvSeq_arrayMeasure alg ν).map_trajectory, Measure.map_apply
      (isAlgEnvSeq_arrayMeasure alg ν).measurable_trajectory
      (measurable_pullCount IT.measurable_action k T hset)]
    rfl
  have hs : {ω | (((min (pullCount (action alg) k T ω) M : ℕ) : ℕ∞) : ENNReal) ≤
      ENNReal.ofReal x} = pullCount (action alg) k T ⁻¹' {m | ((min m M : ℕ) : ℝ) ≤ x} := by
    ext ω
    simp only [mem_ofPred_eq, ENat.toENNReal_coe, mem_preimage]
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hx]
  rw [hs, e] at h
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h

/-- **`lem:mixture`(i) for the counts of a bandit** [INC-P009, Lemmas `lem:mixture`(i) and
`lem:stopping`]: `mixture_lower` with `ε = 1` for `τ = N_k(T) ∧ M`, `k` an arm of a learner, the
instances `θ t` having the parameter `t` at `k` and the same parameters at the other arms. -/
lemma mixture_lower_count (𝔪 : Measure ℝ) [SigmaFinite 𝔪] [NeZero 𝔪]
    (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) {ϑ u₀ u₁ L δ : ℝ} (hu₀ : 0 < u₀) (hu₀₁ : u₀ < u₁)
    (hL : 0 < L) (hδ : δ ∈ Icc 0 (u₀ / L))
    (hW : Icc (ϑ - 2 * u₁) (ϑ + δ) ⊆ interior (integrableExpSet id 𝔪)) {vm vp : ℝ} (hvm : 0 < vm)
    (hvmW : ∀ t ∈ Icc (ϑ - 2 * u₁) (ϑ + δ), vm ≤ iteratedDeriv 2 (cgf id 𝔪) t)
    (hvpW : ∀ t ∈ Icc (ϑ - 2 * u₁) (ϑ + δ), iteratedDeriv 2 (cgf id 𝔪) t ≤ vp)
    (hnst : 1 ≤ 4 * L ^ 2 / (vm * u₀ ^ 2)) {r : ℝ} (hrv : vp / vm = r) (hr : 1 ≤ r)
    (hLr : 4 * r ≤ L) (hΛ : Real.log (u₁ / u₀) * √L ≤ Real.exp (L / (8 * r)))
    (alg : Algorithm Unit α ℝ) (k : α) (T M : ℕ) {θ : ℝ → α → ℝ} (hθk : ∀ t, θ t k = t)
    (hθ : ∀ t t', ∀ j ≠ k, θ t j = θ t' j)
    (hν : ∀ t ∈ Icc (ϑ - 2 * u₁) (ϑ + δ), IsMarkovKernel (expFamilyBandit 𝔪 (θ t)))
    (hH : ∀ u ∈ Icc u₀ u₁, ∀ [IsMarkovKernel (expFamilyBandit 𝔪 (θ (ϑ - u)))],
      (InformationTheory.klDiv (𝔪.expFamily id (ϑ - u)) (𝔪.expFamily id ϑ)).toReal *
        ∫ ω, ((min (pullCount IT.action k T ω) M : ℕ) : ℝ)
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 (θ (ϑ - u))))) ≤ L)
    [IsMarkovKernel (expFamilyBandit 𝔪 (θ (ϑ + δ)))] :
    3 * Real.exp (-3.5) / (4 * 2.4 * √(2 * Real.pi)) * Real.exp (-(5 * r)) / √r /
        (16 * Real.exp 4 * ((⌊Real.logb 2 (4 * L ^ 2 / (vm * u₀ ^ 2))⌋₊ : ℝ) + 1) ^ 4) *
        Real.log (u₁ / u₀) * √L * Real.exp (-L) ≤
      (trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 (θ (ϑ + δ))))).real
        {ω | ((min (pullCount IT.action k T ω) M : ℕ) : ℝ) ≤ 4 * L ^ 2 / (vm * u₀ ^ 2)} := by
  subst hrv
  have : Nonempty α := ⟨k⟩
  have hϑ : ϑ ∈ Icc (ϑ - 2 * u₁) (ϑ + δ) := ⟨by linarith, by linarith [hδ.1]⟩
  have hset := array_setting k hθk hθ hν hϑ
  have hr0 : 0 < vp / vm := by linarith
  have hq : min (1 / (4 * (vp / vm)))
      ((1 : ℝ) ^ 2 / (vp / vm * (1 + 2 * 1)) / (1 + 1 ^ 2 / (vp / vm * (1 + 2 * 1)))) =
        1 / (4 * (vp / vm)) := by
    generalize vp / vm = r at hr hr0
    refine min_eq_left ?_
    rw [show (1 : ℝ) ^ 2 / (r * (1 + 2 * 1)) / (1 + 1 ^ 2 / (r * (1 + 2 * 1))) =
      1 / (3 * r + 1) by field_simp; ring]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hW2 : Icc (ϑ - (1 + 1) * u₁) (ϑ + δ) = Icc (ϑ - 2 * u₁) (ϑ + δ) := by norm_num
  have h := mixture_lower 𝔪 h𝔪 (hW hϑ) hu₀ hu₀₁ (ε := 1) ⟨one_pos, le_rfl⟩ hL hδ (hW2 ▸ hW) hvm
    (hW2 ▸ hvmW) (hW2 ▸ hvpW) hnst (fun t ↦ arrayMeasure (expFamilyBandit 𝔪 (θ t)))
    (fun t ht ↦ (hset t (hW2 ▸ ht)).1)
    (X := fun i ω ↦ ω.2 i k) (U := fun ω ↦ (ω.1, fun p : {j // j ≠ k} × ℕ ↦ ω.2 p.2 p.1))
    (fun i ↦ by fun_prop) (by fun_prop) (fun t ht ↦ (hset t (hW2 ▸ ht)).2.1)
    (fun t ht ↦ (hset t (hW2 ▸ ht)).2.2.1) (fun t ht ↦ (hset t (hW2 ▸ ht)).2.2.2.1)
    (fun t ht ↦ (hset t (hW2 ▸ ht)).2.2.2.2)
    (τ := fun ω ↦ ((min (pullCount (action alg) k T ω) M : ℕ) : ℕ∞))
    (measurableSet_truncated_count_le_array alg k T M)
    (fun u hu ↦ by
      have := hν (ϑ - u) ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hδ.1]⟩
      exact array_cost_le alg k T M _ ENNReal.toReal_nonneg (hH u hu))
  dsimp only at h
  rw [hq] at h
  refine le_measureReal_of_array alg k T M _ (by positivity) (h ?_ ?_)
  · rwa [one_div_one_div]
  · refine hΛ.trans_eq ?_
    congr 1
    generalize vp / vm = r at hr0
    field_simp
    norm_num

end Mixture

end Incognita.P009
