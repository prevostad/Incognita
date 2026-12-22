/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P006.UCB
public import Incognita.P009.Crossing
public import Incognita.P009.DecompositionMargins
public import Incognita.P009.RaisedBoundary
public import Incognita.StochasticBandits.IndexPolicyRun

/-! # P009, `lem:decomposition` and `lem:decomp-raised`: the decomposition of the pulls

The proof of the frozen statements [INC-P009, Lemma `lem:decomposition`] (the bound) and
[INC-P009, Lemma `lem:decomp-raised`], as in the paper, on the enlarged run
`trajMeasure ⊗ streamMeasure` of [INC-P007, Lemma `lem:stack`] (rewards by count `Y_{k,j}`).
With `S_n = ∑_{j ≤ n} (Y_{⋆,j} - θ⋆)` and `Z_s = ∑_{j ≤ s} (Y_{a,j} - θ_a) / √s`:

* `walk_le_of_index_le` (Steps 1 and 2, deterministic): the index inequality at a round `t` where
  `a` has `s` samples and `⋆` has `n`, with one of the inequalities (`eq:3-D`), puts the walk below
  the boundary of the round `s` or `T`;
* `measure_prodMk_walk_mem` (Step 3a): `Z_s` is independent of the walk, so the probability of an
  event of `(Z_s, S)` is an integral over `Z ∼ 𝒩(0, 1)` of probabilities of events of any walk with
  `𝒩(0, 1)` steps;
* `decomposition`: the counting of the pulls of `a` is
  `Incognita.P006.pullCount_le_add_sum_indicator_of_forall`;
* `decomp_raised`: the hypotheses for the raised level are in `Incognita.P009.RaisedBoundary`.
-/

@[expose] public section

open MeasureTheory Finset Learning Bandits Incognita.StochasticBandits

open ProbabilityTheory (gaussianReal cdf HasLaw iIndepFun IndepFun gaussianReal_sub_const
  gaussianReal_div_const)

open scoped ENNReal

namespace Incognita.P009

/-- [INC-P009, proof of Lemma `lem:decomposition`, Steps 1 and 2] Let `Sa` be the sum of `s ≥ 1`
samples of `a` and `Ss` that of `n ≥ 1` samples of an arm of mean `θ⋆`, and
`Z = (Sa - s θ_a) / √s`. If the index of `a`, of level `x` at the count `s`, is at least that of
the other arm, of level `y` at the count `n`, and
`√(2x) √(n/s) - √(2y) ≤ √(2x') √(n/s) - √(2y')`, then
`Ss - n θ⋆ ≤ -(θ⋆ - θ_a - (Z + √(2x')) / √s) n - √(2y') √n`. -/
lemma walk_le_of_index_le {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s)
    {θa θs Sa Ss x y x' y' : ℝ}
    (hidx : Ss / n + √(2 * y / n) ≤ Sa / s + √(2 * x / s))
    (hD : √(2 * x) * √((n : ℝ) / s) - √(2 * y) ≤ √(2 * x') * √((n : ℝ) / s) - √(2 * y')) :
    Ss - n * θs ≤
      -((θs - θa) - ((Sa - s * θa) / √(s : ℝ) + √(2 * x')) / √(s : ℝ)) * n -
        √(2 * y') * √(n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hrn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hrs : 0 < √(s : ℝ) := Real.sqrt_pos.2 hs0
  have hn2 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
  have hs2 : √(s : ℝ) * √(s : ℝ) = s := Real.mul_self_sqrt hs0.le
  rw [Real.sqrt_div' _ hn0.le, Real.sqrt_div' _ hs0.le] at hidx
  rw [Real.sqrt_div' _ hs0.le] at hD
  have h1 := mul_le_mul_of_nonneg_left hidx hn0.le
  have h2 := mul_le_mul_of_nonneg_left hD hrn.le
  have e1 : (n : ℝ) * (Ss / n + √(2 * y) / √(n : ℝ)) = Ss + √(2 * y) * √(n : ℝ) := by
    rw [mul_add, mul_div_cancel₀ _ hn0.ne']
    congr 1
    rw [mul_div_assoc', div_eq_iff hrn.ne', mul_assoc, hn2, mul_comm]
  have e2 : ∀ u v : ℝ, √(n : ℝ) * (u * (√(n : ℝ) / √(s : ℝ)) - v) =
      n * (u / √(s : ℝ)) - v * √(n : ℝ) := fun u v ↦ by
    linear_combination (u / √(s : ℝ)) * hn2
  have e4 : (Sa - s * θa) / √(s : ℝ) / √(s : ℝ) = Sa / s - θa := by
    rw [div_div, hs2, sub_div, mul_div_cancel_left₀ _ hs0.ne']
  rw [e1, mul_add] at h1
  rw [e2, e2] at h2
  rw [add_div, e4]
  linarith

/-- [INC-P009, proof of Lemma `lem:decomposition`, Step 3a] If `Z ∼ 𝒩(0, 1)` is independent of a
sequence `W` of independent `𝒩(0, 1)` variables, the probability that `(Z, W)` lies in a measurable
set `C` is the integral over `z ∼ 𝒩(0, 1)` of the probability that `(z, ξ)` does, for any sequence
`ξ` of independent `𝒩(0, 1)` variables, on any probability space. -/
lemma measure_prodMk_walk_mem {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {ℙ : Measure Ω} {ℙ' : Measure Ω'} [IsProbabilityMeasure ℙ']
    {ξ : ℕ → Ω → ℝ} (hξm : ∀ i, Measurable (ξ i)) (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) ℙ)
    (hξind : iIndepFun ξ ℙ) {W : ℕ → Ω' → ℝ} (hWm : ∀ i, Measurable (W i))
    (hW : ∀ i, HasLaw (W i) (gaussianReal 0 1) ℙ') (hWind : iIndepFun W ℙ') {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) ℙ') (hZW : IndepFun Z (fun ω i ↦ W i ω) ℙ')
    {C : Set (ℝ × (ℕ → ℝ))} (hC : MeasurableSet C) :
    ℙ' {ω | (Z ω, fun i ↦ W i ω) ∈ C} =
      ∫⁻ z, ℙ {ω | (z, fun i ↦ ξ i ω) ∈ C} ∂gaussianReal 0 1 := by
  have hξl := hξind.hasLaw_infinitePi hξ (Measurable.of_eval hξm).aemeasurable
  have hWl := hWind.hasLaw_infinitePi hW (Measurable.of_eval hWm).aemeasurable
  rw [(hZW.hasLaw_prod hZ hWl).measure_eq (p := fun q ↦ q ∈ C) hC]
  change ((gaussianReal 0 1).prod _) C = _
  rw [Measure.prod_apply hC]
  refine lintegral_congr fun z ↦ ?_
  exact (hξl.measure_eq (p := fun q ↦ (z, q) ∈ C) (measurable_prodMk_left hC)).symm

section Stacks

variable {α : Type*} [DecidableEq α] [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ} {alg : Algorithm Unit α ℝ} {θ : α → ℝ}

/-- The centred rewards by count of an arm of a Gaussian instance have the law `𝒩(0, 1)`. -/
lemma hasLaw_rewardByCount_sub
    (h : IsAlgEnvSeq O A R alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ)) P)
    (b : α) (i : ℕ) :
    HasLaw (fun ω ↦ rewardByCount A R b (i + 1) ω - θ b) (gaussianReal 0 1)
      (P.prod (streamMeasure (expFamilyBandit (gaussianReal 0 1) θ))) := by
  have h1 := hasLaw_rewardByCount_add_one h b i
  rw [expFamilyBandit_gaussian] at h1
  simpa using gaussianReal_sub_const h1 (θ b)

/-- The centred rewards by count of an arm are independent. -/
lemma iIndepFun_rewardByCount_sub
    (h : IsAlgEnvSeq O A R alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ)) P)
    (b : α) :
    iIndepFun (fun i ω ↦ rewardByCount A R b (i + 1) ω - θ b)
      (P.prod (streamMeasure (expFamilyBandit (gaussianReal 0 1) θ))) :=
  (iIndepFun_rewardByCount_add_one_action h b).comp (fun _ x ↦ x - θ b) fun _ ↦ by fun_prop

/-- [INC-P009, setting of Appendix `sec:pf-anytime`] For `s ≥ 1`, the normalised sum
`Z_s = ∑_{j ≤ s} (Y_{a,j} - θ_a) / √s` has the law `𝒩(0, 1)`. -/
lemma hasLaw_sum_rewardByCount_div_sqrt
    (h : IsAlgEnvSeq O A R alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ)) P)
    (a : α) {s : ℕ} (hs : 1 ≤ s) :
    HasLaw (fun ω ↦ (∑ i ∈ range s, (rewardByCount A R a (i + 1) ω - θ a)) / √(s : ℝ))
      (gaussianReal 0 1) (P.prod (streamMeasure (expFamilyBandit (gaussianReal 0 1) θ))) := by
  have h1 := gaussianReal_div_const (hasLaw_sum_gaussian (iIndepFun_rewardByCount_sub h a)
    (hasLaw_rewardByCount_sub h a) (range s)) (√(s : ℝ))
  have hv : (((range s).card : NNReal) / ⟨√(s : ℝ) ^ 2, sq_nonneg _⟩ : NNReal) = 1 := by
    have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
    ext
    simp only [card_range, NNReal.coe_one, Real.sq_sqrt (Nat.cast_nonneg s)]
    exact div_self hs0
  rw [zero_div] at h1
  exact hv ▸ h1

/-- [INC-P009, setting of Appendix `sec:pf-anytime`] For two arms `a ≠ b`, the normalised sum
`Z_s` of the samples of `a` is independent of the sequence of the centred samples of `b`. -/
lemma indepFun_sum_rewardByCount
    (h : IsAlgEnvSeq O A R alg (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ)) P)
    {a b : α} (hab : a ≠ b) (s : ℕ) :
    IndepFun (fun ω ↦ (∑ i ∈ range s, (rewardByCount A R a (i + 1) ω - θ a)) / √(s : ℝ))
      (fun ω i ↦ rewardByCount A R b (i + 1) ω - θ b)
      (P.prod (streamMeasure (expFamilyBandit (gaussianReal 0 1) θ))) := by
  have hdisj : Disjoint {p : α × ℕ | p.1 = a} {p : α × ℕ | p.1 = b} :=
    Set.disjoint_left.2 fun p hp hp' ↦ hab (hp.symm.trans hp')
  have h1 := (iIndepFun_rewardByCount_add_one h).indepFun_set _ _ hdisj fun p ↦
    measurable_rewardByCount h.measurable_action h.measurable_feedback p.1 (p.2 + 1)
  let φ : ({p : α × ℕ | p.1 = a} → ℝ) → ℝ :=
    fun y ↦ (∑ i ∈ range s, (y ⟨(a, i), rfl⟩ - θ a)) / √(s : ℝ)
  let ψ : ({p : α × ℕ | p.1 = b} → ℝ) → ℕ → ℝ := fun y i ↦ y ⟨(b, i), rfl⟩ - θ b
  exact h1.comp (φ := φ) (ψ := ψ) (by fun_prop) (by fun_prop)

end Stacks

/-- [INC-P009, proof of Lemma `lem:decomposition`, Steps 1 and 2, along a run] On a run where the
pulled arm always has the largest Gaussian index of level `ℓ`, if `a` is pulled at a round `t < T`
with `s ≥ 1` samples then, for every arm `b` and with
`Z = ∑_{j ≤ s} (Y_{a,j} - θ_a) / √s` and `S_n = ∑_{j ≤ n} (Y_{b,j} - θ_b)`, the walk `S` is below
the boundary of the round `s` at a count `n ≤ s`, or below that of the round `T` at a count
`n ≤ T - 1`. -/
lemma exists_walk_le_of_action_eq {α Ω : Type*} [DecidableEq α] {O : ℕ → Ω → Unit}
    {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ} {ℓ : ℕ → ℕ → ℝ} {T : ℕ}
    (hD₁ : ∀ n s t : ℕ, 1 ≤ n → n ≤ s → s ≤ t →
      √(2 * ℓ t s) * √((n : ℝ) / s) - √(2 * ℓ t n) ≤
        √(2 * ℓ s s) * √((n : ℝ) / s) - √(2 * ℓ s n))
    (hD₂ : ∀ n s t : ℕ, 1 ≤ s → s < n → n ≤ t → t ≤ T - 1 →
      √(2 * ℓ t s) * √((n : ℝ) / s) - √(2 * ℓ t n) ≤
        √(2 * ℓ T s) * √((n : ℝ) / s) - √(2 * ℓ T n))
    (θ : α → ℝ) (a b : α) {ω : Ω × (ℕ → α → ℝ)}
    (hω : ∀ n c, gaussianIndex ℓ n (history O A R n ω.1) c ≤
      gaussianIndex ℓ n (history O A R n ω.1) (A n ω.1))
    {t s : ℕ} (htT : t < T) (hA : A t ω.1 = a) (hs : pullCount A a t ω.1 = s) (hs1 : 1 ≤ s) :
    let Z := (∑ i ∈ range s, (rewardByCount A R a (i + 1) ω - θ a)) / √(s : ℝ)
    (∃ n : ℕ, 1 ≤ n ∧ n ≤ s ∧ ∑ i ∈ range n, (rewardByCount A R b (i + 1) ω - θ b) ≤
        -((θ b - θ a) - (Z + √(2 * ℓ s s)) / √(s : ℝ)) * n - √(2 * ℓ s n) * √(n : ℝ)) ∨
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ T - 1 ∧ ∑ i ∈ range n, (rewardByCount A R b (i + 1) ω - θ b) ≤
        -((θ b - θ a) - (Z + √(2 * ℓ T s)) / √(s : ℝ)) * n - √(2 * ℓ T n) * √(n : ℝ) := by
  intro Z
  -- the sums of the rewards by count are the sums of rewards of the run
  have hsum : ∀ c, ∑ i ∈ range (pullCount A c t ω.1), (rewardByCount A R c (i + 1) ω - θ c) =
      sumRewards A R c t ω.1 - pullCount A c t ω.1 * θ c := by
    intro c
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      ← sum_rewardByCount_eq_sumRewards (A := A) (R := R) c t ω, ← Finset.Ico_add_one_right_eq_Icc,
      sum_Ico_eq_sum_range]
    simp [add_comm]
  have hle := hω t b
  rw [hA, gaussianIndex_history_of_ne_zero (b := a) (by omega)] at hle
  have hb : pullCount A b t ω.1 ≠ 0 := by
    intro h0
    rw [gaussianIndex_history_of_eq_zero h0] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  rw [gaussianIndex_history_of_ne_zero hb, EReal.coe_le_coe_iff, hs] at hle
  have hst : s ≤ t := hs ▸ pullCount_le a t ω.1
  have hbt : pullCount A b t ω.1 ≤ t := pullCount_le b t ω.1
  have hsa := hsum a
  have hsb := hsum b
  have hidx : sumRewards A R b t ω.1 / (pullCount A b t ω.1 : ℝ) +
      √(2 * ℓ t (pullCount A b t ω.1) / pullCount A b t ω.1) ≤
      sumRewards A R a t ω.1 / (s : ℝ) + √(2 * ℓ t s / s) := by
    simpa only [empMean, hs] using hle
  rw [hs] at hsa
  generalize pullCount A b t ω.1 = n at hb hbt hsb hidx
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hb
  simp only [Z, hsa]
  rcases le_or_gt n s with hns | hsn
  · refine Or.inl ⟨n, hn, hns, ?_⟩
    rw [hsb]
    exact walk_le_of_index_le hn hs1 hidx (hD₁ n s t hn hns hst)
  · refine Or.inr ⟨n, hn, by omega, ?_⟩
    rw [hsb]
    exact walk_le_of_index_le hn hs1 hidx (hD₂ n s t hs1 hsn hbt (by omega))

/-- [INC-P009, Lemma `lem:decomposition`, the bound] For an index policy with the boundary
`G(t, n) = √(2 ℓ(t, n))` satisfying (`eq:3-D`), on a Gaussian instance with a sub-optimal arm `a`,
`E N_a(T) - 1 ≤ ∑_{s=1}^{T-1} {Φ̄(c_s) + E[1{Z < c_s} (q_s(g_s) + r_T(g'_s))]}`. The positivity of
the level and `T ≥ 2` are not used. -/
@[nolint unusedArguments]
theorem decomposition {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ} (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ)
    (ℓ : ℕ → ℕ → ℝ) (_hℓ : ∀ t n, 1 ≤ t → 1 ≤ n → 0 < ℓ t n) {T : ℕ} (_hT : 2 ≤ T)
    (hD₁ : ∀ n s t : ℕ, 1 ≤ n → n ≤ s → s ≤ t →
      √(2 * ℓ t s) * √((n : ℝ) / s) - √(2 * ℓ t n) ≤
        √(2 * ℓ s s) * √((n : ℝ) / s) - √(2 * ℓ s n))
    (hD₂ : ∀ n s t : ℕ, 1 ≤ s → s < n → n ≤ t → t ≤ T - 1 →
      √(2 * ℓ t s) * √((n : ℝ) / s) - √(2 * ℓ t n) ≤
        √(2 * ℓ T s) * √((n : ℝ) / s) - √(2 * ℓ T n))
    (alg : Learning.Algorithm Unit α ℝ)
    (halg : Incognita.StochasticBandits.IsIndexPolicy alg
      (Incognita.StochasticBandits.gaussianIndex ℓ))
    (θ : α → ℝ) (a : α) (ha : θ a < ⨆ k, θ k) :
    let G : ℕ → ℕ → ℝ := fun t n ↦ √(2 * ℓ t n)
    let Δ := (⨆ k, θ k) - θ a
    let c : ℕ → ℝ := fun s ↦ √(s : ℝ) * Δ - G T s
    let g : ℕ → ℝ → ℝ := fun s z ↦ Δ - (z + G s s) / √(s : ℝ)
    let g' : ℕ → ℝ → ℝ := fun s z ↦ Δ - (z + G T s) / √(s : ℝ)
    let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, ξ i ω
    let q : ℕ → ℝ → ℝ≥0∞ := fun s γ ↦
      ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ s ∧ S n ω ≤ -γ * n - G s n * √(n : ℝ)}
    let r : ℝ → ℝ≥0∞ := fun γ ↦
      ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T - 1 ∧ S n ω ≤ -γ * n - G T n * √(n : ℝ)}
    ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit
          (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1) θ))) -
        1) ≤
      ∑ s ∈ Finset.Ico 1 T,
        (ENNReal.ofReal (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-c s)) +
          ∫⁻ z, (Set.Iio (c s)).indicator (fun z ↦ q s (g s z) + r (g' s z)) z
            ∂ProbabilityTheory.gaussianReal 0 1) := by
  intro G Δ c g g' S q r
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := θ)
  have hab : a ≠ b := by rintro rfl; exact ha.ne hb
  have hΔ : Δ = θ b - θ a := by simp only [Δ, hb]
  set ν := expFamilyBandit (gaussianReal 0 1) θ with hν
  set P := trajMeasure alg (Environment.bandit ν) with hP
  have h := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  have hAm := h.measurable_action
  have hRm := h.measurable_feedback
  -- the walk of the optimal arm `b` and the normalised sums of `a`
  let W : ℕ → (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ :=
    fun i ω ↦ rewardByCount IT.action IT.feedback b (i + 1) ω - θ b
  let Z : ℕ → (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ :=
    fun s ω ↦ (∑ i ∈ range s, (rewardByCount IT.action IT.feedback a (i + 1) ω - θ a)) / √(s : ℝ)
  have hWm : ∀ i, Measurable (W i) := fun i ↦
    (measurable_rewardByCount hAm hRm b (i + 1)).sub_const _
  have hZm : ∀ s, Measurable (Z s) := fun s ↦ (Finset.measurable_sum _ fun i _ ↦
    (measurable_rewardByCount hAm hRm a (i + 1)).sub_const _).div_const _
  -- the crossings, as a set of pairs `(z, walk)`
  let D : (ℕ → ℝ) → (ℝ → ℝ) → ℕ → Set (ℝ × (ℕ → ℝ)) := fun x γ m ↦
    {p | ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ ∑ i ∈ range n, p.2 i ≤ -(γ p.1) * n - x n * √(n : ℝ)}
  have hDm : ∀ x γ m, Measurable γ → MeasurableSet (D x γ m) := by
    intro x γ m hγ
    have : D x γ m = ⋃ n : ℕ, {p | 1 ≤ n ∧ n ≤ m ∧
        ∑ i ∈ range n, p.2 i ≤ -(γ p.1) * n - x n * √(n : ℝ)} := by
      ext p; simp [D]
    rw [this]
    refine MeasurableSet.iUnion fun n ↦ ?_
    rw [measurableSet_setOfPred]
    fun_prop
  let C : ℕ → Set (ℝ × (ℕ → ℝ)) := fun s ↦
    (Prod.fst ⁻¹' Set.Iio (c s)) ∩ (D (G s) (g s) s ∪ D (G T) (g' s) (T - 1))
  have hCm : ∀ s, MeasurableSet (C s) := fun s ↦
    (measurable_fst measurableSet_Iio).inter ((hDm _ _ _ (by fun_prop)).union
      (hDm _ _ _ (by fun_prop)))
  let B : ℕ → Set ((ℕ → Round Unit α ℝ) × (ℕ → α → ℝ)) := fun s ↦
    {ω | c s ≤ Z s ω} ∪ {ω | (Z s ω, fun i ↦ W i ω) ∈ C s}
  have hBm : ∀ s, MeasurableSet (B s) := fun s ↦
    (measurableSet_le measurable_const (hZm s)).union
      (((hZm s).prodMk (Measurable.of_eval hWm)) (hCm s))
  -- the probability of `B s`
  have hBle : ∀ s ∈ Ico 1 T, (P.prod (streamMeasure ν)) (B s) ≤
      ENNReal.ofReal (cdf (gaussianReal 0 1) (-c s)) +
        ∫⁻ z, (Set.Iio (c s)).indicator (fun z ↦ q s (g s z) + r (g' s z)) z
          ∂gaussianReal 0 1 := by
    intro s hs
    have hs1 := (mem_Ico.1 hs).1
    have hZl := hasLaw_sum_rewardByCount_div_sqrt h a hs1
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
      rw [hZl.measure_eq (p := fun z ↦ c s ≤ z) measurableSet_Ici]
      change gaussianReal 0 1 (Set.Ici (c s)) ≤ _
      rw [← measure_congr (Ioi_ae_eq_Ici (μ := gaussianReal 0 1)),
        ← ofReal_measureReal (measure_ne_top _ _),
        TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero]
      simp
    · rw [measure_prodMk_walk_mem hξm hξ hξind hWm (hasLaw_rewardByCount_sub h b)
        (iIndepFun_rewardByCount_sub h b) hZl (indepFun_sum_rewardByCount h hab s) (hCm s)]
      refine lintegral_mono fun z ↦ ?_
      by_cases hz : z ∈ Set.Iio (c s)
      · rw [Set.indicator_of_mem hz]
        refine (measure_mono ?_).trans (measure_union_le _ _)
        rintro ω ⟨-, hω | hω⟩
        · exact Or.inl hω
        · exact Or.inr hω
      · rw [Set.indicator_of_notMem hz]
        refine (measure_mono_null (t := ∅) ?_ measure_empty).le
        rintro ω ⟨hω, -⟩
        exact hz hω
  -- the pulls of `a`, counted along the run
  have hae : ∀ᵐ ω ∂(P.prod (streamMeasure ν)), (pullCount IT.action a T ω.1 : ℝ) ≤
      1 + ∑ s ∈ Ico 1 T, (B s).indicator 1 ω := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := streamMeasure ν)).ae
      (ae_index_le_action_of_isIndexPolicy halg (measurable_gaussianIndex ℓ)
        (Environment.bandit ν))] with ω hω
    have key := Incognita.P006.pullCount_le_add_sum_indicator_of_forall
      (A := fun n (ω' : (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ)) ↦ IT.action n ω'.1) (ω := ω) (a := a)
      (T := T) (u := 1) (fun _ ↦ ∅) B fun t ht hAt hs ↦ Or.inr <| by
        rcases le_or_gt (c (pullCount IT.action a t ω.1)) (Z (pullCount IT.action a t ω.1) ω)
          with hz | hz
        · exact Or.inl hz
        · refine Or.inr ⟨hz, ?_⟩
          have := exists_walk_le_of_action_eq hD₁ hD₂ θ a b hω ht hAt rfl hs
          rw [← hΔ] at this
          exact this
    simp only [Set.indicator_empty, sum_const_zero, add_zero, Nat.cast_one] at key
    exact key
  have hint : Integrable (fun ω : (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) ↦
      (pullCount IT.action a T ω.1 : ℝ)) (P.prod (streamMeasure ν)) :=
    (integrable_pullCount hAm a T).comp_fst _
  have hindB : ∀ s, Integrable ((B s).indicator
      (1 : (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ)) (P.prod (streamMeasure ν)) :=
    fun s ↦ (integrable_const (1 : ℝ)).indicator (hBm s)
  have hE : ∫ ω, (pullCount IT.action a T ω : ℝ) ∂P ≤
      1 + ∑ s ∈ Ico 1 T, (P.prod (streamMeasure ν)).real (B s) := by
    have e1 := integral_fun_fst (μ := P) (ν := streamMeasure ν)
      fun ω ↦ (pullCount IT.action a T ω : ℝ)
    rw [probReal_univ, one_smul] at e1
    rw [← e1]
    refine (integral_mono_ae hint ((integrable_const _).add
      (integrable_finsetSum _ fun s _ ↦ hindB s)) hae).trans_eq ?_
    rw [integral_add' (integrable_const _) (integrable_finsetSum _ fun s _ ↦ hindB s),
      integral_finsetSum _ fun s _ ↦ hindB s]
    simp [integral_indicator_one (hBm _)]
  calc ENNReal.ofReal (∫ ω, (pullCount IT.action a T ω : ℝ) ∂P - 1)
      ≤ ENNReal.ofReal (∑ s ∈ Ico 1 T, (P.prod (streamMeasure ν)).real (B s)) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∑ s ∈ Ico 1 T, (P.prod (streamMeasure ν)) (B s) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
        exact sum_congr rfl fun s _ ↦ ofReal_measureReal (measure_ne_top _ _)
    _ ≤ _ := sum_le_sum hBle

/-- [INC-P009, Lemma `lem:decomp-raised`] For `ϑ ∈ (0, 1]` and `ℓ_min ≥ ϑ`, the boundary
`G(t, n) = B(ℓ(t), n)` of `UCB-R` satisfies (`eq:3-D`) and `G(s, s) ≤ G(T, s)`; on `{Z < c_s}`,
`g_s ≥ g'_s > 0`; and the bound of `lem:decomposition` holds. The hypothesis `ϑ ≤ 1` is not
used. -/
@[nolint unusedArguments]
theorem decomp_raised {ϑ : ℝ} (hϑ : 0 < ϑ) (_hϑ₁ : ϑ ≤ 1) {κ ℓmin : ℝ}
    (hℓmin : 0 < ℓmin) (hϑℓ : ϑ ≤ ℓmin) {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {Ω : Type*} [MeasurableSpace Ω] {ℙ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure ℙ] {ξ : ℕ → Ω → ℝ} (hξm : ∀ i, Measurable (ξ i))
    (hξ : ∀ i, ProbabilityTheory.HasLaw (ξ i) (ProbabilityTheory.gaussianReal 0 1) ℙ)
    (hξind : ProbabilityTheory.iIndepFun ξ ℙ) {T : ℕ} (hT : 2 ≤ T)
    (alg : Learning.Algorithm Unit α ℝ)
    (halg : Incognita.StochasticBandits.IsIndexPolicy alg
      (Incognita.StochasticBandits.gaussianIndex
        (Incognita.StochasticBandits.raisedLevel (1 / 2) κ ℓmin ϑ)))
    (θ : α → ℝ) (a : α) (ha : θ a < ⨆ k, θ k) :
    let G : ℕ → ℕ → ℝ := fun t n ↦
      √(2 * Incognita.StochasticBandits.raisedLevel (1 / 2) κ ℓmin ϑ t n)
    let Δ := (⨆ k, θ k) - θ a
    let c : ℕ → ℝ := fun s ↦ √(s : ℝ) * Δ - G T s
    let g : ℕ → ℝ → ℝ := fun s z ↦ Δ - (z + G s s) / √(s : ℝ)
    let g' : ℕ → ℝ → ℝ := fun s z ↦ Δ - (z + G T s) / √(s : ℝ)
    let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range n, ξ i ω
    let q : ℕ → ℝ → ℝ≥0∞ := fun s γ ↦
      ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ s ∧ S n ω ≤ -γ * n - G s n * √(n : ℝ)}
    let r : ℝ → ℝ≥0∞ := fun γ ↦
      ℙ {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T - 1 ∧ S n ω ≤ -γ * n - G T n * √(n : ℝ)}
    ((∀ n s t : ℕ, 1 ≤ n → n ≤ s → s ≤ t →
        G t s * √((n : ℝ) / s) - G t n ≤ G s s * √((n : ℝ) / s) - G s n) ∧
      (∀ n s t : ℕ, 1 ≤ s → s < n → n ≤ t → t ≤ T - 1 →
        G t s * √((n : ℝ) / s) - G t n ≤ G T s * √((n : ℝ) / s) - G T n) ∧
      ∀ s : ℕ, 1 ≤ s → s ≤ T - 1 → G s s ≤ G T s) ∧
    (∀ s : ℕ, 1 ≤ s → s ≤ T - 1 → ∀ z : ℝ, z < c s → 0 < g' s z ∧ g' s z ≤ g s z) ∧
    ENNReal.ofReal (∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit
          (Incognita.StochasticBandits.expFamilyBandit (ProbabilityTheory.gaussianReal 0 1) θ))) -
        1) ≤
      ∑ s ∈ Finset.Ico 1 T,
        (ENNReal.ofReal (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-c s)) +
          ∫⁻ z, (Set.Iio (c s)).indicator (fun z ↦ q s (g s z) + r (g' s z)) z
            ∂ProbabilityTheory.gaussianReal 0 1) := by
  intro G Δ c g g' S q r
  have hβ : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have h₁ : ∀ n s t : ℕ, 1 ≤ n → n ≤ s → s ≤ t →
      G t s * √((n : ℝ) / s) - G t n ≤ G s s * √((n : ℝ) / s) - G s n :=
    fun n s t hn hns hst ↦ raisedBoundary_sub_le_of_le hβ hϑ hϑℓ hn hns hst
  have h₂ : ∀ n s t : ℕ, 1 ≤ s → s < n → n ≤ t → t ≤ T - 1 →
      G t s * √((n : ℝ) / s) - G t n ≤ G T s * √((n : ℝ) / s) - G T n :=
    fun n s t hs hsn _ htT ↦ raisedBoundary_sub_le_of_lt hβ hϑ hϑℓ hs hsn (by omega)
  have h₃ : ∀ s : ℕ, 1 ≤ s → s ≤ T - 1 → G s s ≤ G T s :=
    fun s _ hsT ↦ sqrt_two_mul_raisedLevel_le hβ hϑ.le hϑℓ (by omega)
  refine ⟨⟨h₁, h₂, h₃⟩, fun s hs hsT z hz ↦ ?_, ?_⟩
  · obtain ⟨hpos, hle⟩ := decomposition_margins.1 (raisedLevel (1 / 2) κ ℓmin ϑ) Δ z T s hs hsT hz
    exact ⟨hpos, hle (h₃ s hs hsT)⟩
  · refine decomposition hξm hξ hξind (raisedLevel (1 / 2) κ ℓmin ϑ) (fun t n _ _ ↦ ?_) hT h₁ h₂
      alg halg θ a ha
    have hℓ : 0 < anytimeLevel (1 / 2) κ ℓmin t := hℓmin.trans_le (le_max_left _ _)
    exact add_pos_of_pos_of_nonneg hℓ (mul_nonneg hϑ.le Real.posLog_nonneg)

end Incognita.P009
