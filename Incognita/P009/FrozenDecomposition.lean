/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.Decomposition

/-! # P009: the decomposition of the pulls for a frozen Gaussian index

For a Gaussian index whose level `Λ n` depends on the count `n` only (`UCB-2L`, `UCB-C`, `UCB-P`,
`MA-3`), `frozen_gaussian_decomposition` is the splitting (`eq:hk-dec`) of the proof of
[INC-P009, Theorem `thm:hk-upper`(ii)] and (`eq:2b-fixed-dec`) of [INC-P009, Proposition
`prop:fixed`]: with `Δ` the gap of the arm `a`, `b_n = √(2 Λ n)` and a split `η`,
`E N_a(T) - 1` is at most

* the normal term `∑_{s < T} Φ̄(√s Δ - b_s)`,
* the partial term `(∑_{s < T} Φ̄(√s η Δ - b_s)) P(D' ≥ 0)`,
* the failure term `T P(D' ≥ (1 - η) Δ)`,

where `D' = max_{n ≤ T} (-S_n / n - b_n / √n)` is the fall of the index of an optimal arm. The paper
goes through the exit times of `lem:reduction` and sums their tails; here the pulls of `a` are
counted directly by the counts `s` at which its index is above an index of the optimal arm
(`exists_walk_le_of_action_eq`), which gives the same three terms with finite sums, and needs no
condition `T ≥ K`.
-/

@[expose] public section

open MeasureTheory Finset Learning Bandits Incognita.StochasticBandits

open ProbabilityTheory (gaussianReal cdf HasLaw iIndepFun IndepFun)

namespace Incognita.P009

/-- [INC-P009, proof of Theorem `thm:hk-upper`(ii), (`eq:hk-dec`)] For an index policy with a
Gaussian index of level `Λ n` at the count `n`, on a Gaussian instance with a sub-optimal arm `a` of
gap `Δ`, and for every split `η`: with `b_n = √(2 Λ n)` and `p(γ)` the probability that a walk with
`𝒩(0, 1)` steps satisfies `S_n ≤ -γ n - b_n √n` at some `n ∈ [1, T]`,
`E N_a(T) - 1 ≤ ∑_{s<T} Φ̄(√s Δ - b_s) + (∑_{s<T} Φ̄(√s η Δ - b_s)) p(0) + T p((1 - η) Δ)`. -/
lemma frozen_gaussian_decomposition {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξm : ∀ i, Measurable (ξ i)) (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) ℙ)
    (hξind : iIndepFun ξ ℙ) (Λ : ℕ → ℝ) (T : ℕ) {alg : Algorithm Unit α ℝ}
    (halg : IsIndexPolicy alg (gaussianIndex fun _ n ↦ Λ n)) (θ : α → ℝ) {a : α}
    (ha : θ a < ⨆ k, θ k) (η : ℝ) :
    let Δ := (⨆ k, θ k) - θ a
    let p : ℝ → ℝ := fun γ ↦ ℙ.real {ω | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧
      ∑ i ∈ range n, ξ i ω ≤ -γ * n - √(2 * Λ n) * √(n : ℝ)}
    ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure alg
        (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1 ≤
      ∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1) (-(√(s : ℝ) * Δ - √(2 * Λ s))) +
        (∑ s ∈ Ico 1 T, cdf (gaussianReal 0 1) (-(√(s : ℝ) * (η * Δ) - √(2 * Λ s)))) * p 0 +
          T * p ((1 - η) * Δ) := by
  intro Δ p
  have : Nonempty α := ⟨a⟩
  obtain ⟨b, hb⟩ := exists_eq_ciSup_of_finite (f := θ)
  have hab : a ≠ b := by rintro rfl; exact ha.ne hb
  have hΔ : Δ = θ b - θ a := by simp only [Δ, hb]
  set ν := expFamilyBandit (gaussianReal 0 1) θ with hν
  set P := trajMeasure alg (Environment.bandit ν) with hP
  have h := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
  have hAm := h.measurable_action
  have hRm := h.measurable_feedback
  set Q := P.prod (streamMeasure ν) with hQ
  -- the walk of the optimal arm `b` and the normalised sums of `a`
  let W : ℕ → (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ :=
    fun i ω ↦ rewardByCount IT.action IT.feedback b (i + 1) ω - θ b
  let Z : ℕ → (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ :=
    fun s ω ↦ (∑ i ∈ range s, (rewardByCount IT.action IT.feedback a (i + 1) ω - θ a)) / √(s : ℝ)
  have hWm : ∀ i, Measurable (W i) := fun i ↦
    (measurable_rewardByCount hAm hRm b (i + 1)).sub_const _
  have hZm : ∀ s, Measurable (Z s) := fun s ↦ (Finset.measurable_sum _ fun i _ ↦
    (measurable_rewardByCount hAm hRm a (i + 1)).sub_const _).div_const _
  -- the crossings, as a set of walks, and their probability
  let D : ℝ → Set (ℕ → ℝ) := fun γ ↦
    {w | ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ ∑ i ∈ range n, w i ≤ -γ * n - √(2 * Λ n) * √(n : ℝ)}
  have hDm : ∀ γ, MeasurableSet (D γ) := by
    intro γ
    have : D γ = ⋃ n : ℕ, {w | 1 ≤ n ∧ n ≤ T ∧
        ∑ i ∈ range n, w i ≤ -γ * n - √(2 * Λ n) * √(n : ℝ)} := by
      ext w; simp [D]
    rw [this]
    refine MeasurableSet.iUnion fun n ↦ ?_
    rw [measurableSet_setOfPred]
    fun_prop
  have hWD : ∀ γ, Q.real {ω | (fun i ↦ W i ω) ∈ D γ} = p γ := by
    intro γ
    have hξl := hξind.hasLaw_infinitePi hξ (Measurable.of_eval hξm).aemeasurable
    have hWl := (iIndepFun_rewardByCount_sub h b).hasLaw_infinitePi (hasLaw_rewardByCount_sub h b)
      (Measurable.of_eval hWm).aemeasurable
    exact (hWl.measureReal_eq (p := fun w ↦ w ∈ D γ) (hDm γ)).trans
      (hξl.measureReal_eq (p := fun w ↦ w ∈ D γ) (hDm γ)).symm
  -- the tails of the normalised sums of `a`
  have hZle : ∀ s ∈ Ico 1 T, ∀ x : ℝ, Q.real {ω | x ≤ Z s ω} = cdf (gaussianReal 0 1) (-x) := by
    intro s hs x
    rw [(hasLaw_sum_rewardByCount_div_sqrt h a (mem_Ico.1 hs).1).measureReal_eq
      (p := fun z ↦ x ≤ z) measurableSet_Ici]
    change (gaussianReal 0 1).real (Set.Ici x) = _
    rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 one_ne_zero]
    simp
  let B : ℕ → Set ((ℕ → Round Unit α ℝ) × (ℕ → α → ℝ)) := fun s ↦
    {ω | √(s : ℝ) * Δ - √(2 * Λ s) ≤ Z s ω} ∪
      ({ω | √(s : ℝ) * (η * Δ) - √(2 * Λ s) ≤ Z s ω} ∩ {ω | (fun i ↦ W i ω) ∈ D 0}) ∪
        {ω | (fun i ↦ W i ω) ∈ D ((1 - η) * Δ)}
  have hWD' : ∀ γ, MeasurableSet {ω | (fun i ↦ W i ω) ∈ D γ} := fun γ ↦
    (Measurable.of_eval hWm) (hDm γ)
  have hBm : ∀ s, MeasurableSet (B s) := fun s ↦
    ((measurableSet_le measurable_const (hZm s)).union
      ((measurableSet_le measurable_const (hZm s)).inter (hWD' _))).union (hWD' _)
  have hBle : ∀ s ∈ Ico 1 T, Q.real (B s) ≤
      cdf (gaussianReal 0 1) (-(√(s : ℝ) * Δ - √(2 * Λ s))) +
        cdf (gaussianReal 0 1) (-(√(s : ℝ) * (η * Δ) - √(2 * Λ s))) * p 0 + p ((1 - η) * Δ) := by
    intro s hs
    refine (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (hZle s hs _).le ?_)) (hWD _).le)
    have hind := (indepFun_sum_rewardByCount h hab s).measure_inter_preimage_eq_mul
      (Set.Ici (√(s : ℝ) * (η * Δ) - √(2 * Λ s))) (D 0) measurableSet_Ici (hDm 0)
    rw [← hZle s hs, ← hWD 0, measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_mul]
    exact (congrArg ENNReal.toReal hind).le
  -- the pulls of `a`, counted along the run
  have hae : ∀ᵐ ω ∂Q, (pullCount IT.action a T ω.1 : ℝ) ≤
      1 + ∑ s ∈ Ico 1 T, (B s).indicator 1 ω := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P) (ν := streamMeasure ν)).ae
      (ae_index_le_action_of_isIndexPolicy halg (measurable_gaussianIndex _)
        (Environment.bandit ν))] with ω hω
    have key := Incognita.P006.pullCount_le_add_sum_indicator_of_forall
      (A := fun n (ω' : (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ)) ↦ IT.action n ω'.1) (ω := ω) (a := a)
      (T := T) (u := 1) (fun _ ↦ ∅) B fun t ht hAt hs ↦ Or.inr <| by
        have hs : 1 ≤ pullCount IT.action a t ω.1 := hs
        have hst : pullCount IT.action a t ω.1 ≤ t := pullCount_le a t ω.1
        have hw := exists_walk_le_of_action_eq (T := T) (fun _ _ _ _ _ _ ↦ le_rfl)
          (fun _ _ _ _ _ _ _ ↦ le_rfl) θ a b hω ht hAt rfl hs
        change ω ∈ B (pullCount IT.action a t ω.1)
        generalize pullCount IT.action a t ω.1 = s at hs hst hw ⊢
        have hrs : 0 < √(s : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hs)
        -- both cases give a crossing with the margin `Δ - (Z + b_s) / √s`
        have hw' : ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧ ∑ i ∈ range n, W i ω ≤
            -(Δ - (Z s ω + √(2 * Λ s)) / √(s : ℝ)) * n - √(2 * Λ n) * √(n : ℝ) := by
          rw [hΔ]
          rcases hw with ⟨n, hn, hns, hle⟩ | ⟨n, hn, hnT, hle⟩
          · exact ⟨n, hn, by omega, hle⟩
          · exact ⟨n, hn, by omega, hle⟩
        obtain ⟨n, hn, hnT, hle⟩ := hw'
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rcases le_or_gt (√(s : ℝ) * Δ - √(2 * Λ s)) (Z s ω) with h1 | h1
        · exact Or.inl (Or.inl h1)
        have h1' : (Z s ω + √(2 * Λ s)) / √(s : ℝ) ≤ Δ := by
          rw [div_le_iff₀ hrs]; linarith
        rcases le_or_gt (√(s : ℝ) * (η * Δ) - √(2 * Λ s)) (Z s ω) with h2 | h2
        · refine Or.inl (Or.inr ⟨h2, n, hn, hnT, hle.trans ?_⟩)
          have := mul_nonneg (sub_nonneg.2 h1') hn0
          linarith
        · have h2' : (Z s ω + √(2 * Λ s)) / √(s : ℝ) ≤ η * Δ := by
            rw [div_le_iff₀ hrs]; linarith
          refine Or.inr ⟨n, hn, hnT, hle.trans ?_⟩
          have := mul_nonneg (sub_nonneg.2 h2') hn0
          linarith
    simp only [Set.indicator_empty, sum_const_zero, add_zero, Nat.cast_one] at key
    exact key
  have hindB : ∀ s, Integrable ((B s).indicator
      (1 : (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ)) Q :=
    fun s ↦ (integrable_const (1 : ℝ)).indicator (hBm s)
  have hE : ∫ ω, (pullCount IT.action a T ω : ℝ) ∂P ≤ 1 + ∑ s ∈ Ico 1 T, Q.real (B s) := by
    have e1 := integral_fun_fst (μ := P) (ν := streamMeasure ν)
      fun ω ↦ (pullCount IT.action a T ω : ℝ)
    rw [probReal_univ, one_smul] at e1
    rw [← e1]
    refine (integral_mono_ae ((integrable_pullCount hAm a T).comp_fst _) ((integrable_const _).add
      (integrable_finsetSum _ fun s _ ↦ hindB s)) hae).trans_eq ?_
    rw [integral_add' (integrable_const _) (integrable_finsetSum _ fun s _ ↦ hindB s),
      integral_finsetSum _ fun s _ ↦ hindB s]
    simp [integral_indicator_one (hBm _)]
  have hsum := sum_le_sum hBle
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hT : ((T - 1 : ℕ) : ℝ) * p ((1 - η) * Δ) ≤ T * p ((1 - η) * Δ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T 1) measureReal_nonneg
  linarith

end Incognita.P009
