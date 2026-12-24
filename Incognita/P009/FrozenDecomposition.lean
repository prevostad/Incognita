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

where `D' = max_{n ≤ T} (-S_n / n - b_n / √n)` is the fall of the index of an optimal arm. It
follows from `frozen_gaussian_decomposition_fall`, the same bound before splitting on the value of
the fall: `E N_a(T) - 1 ≤ ∑_{s < T} E[Φ̄(√s (Δ - D') - b_s)]`, used for `MA-3`
([INC-P009, Lemma `lem:2b-decomp`]). Its count along the runs,
`ae_pullCount_le_one_add_sum_indicator`, is also the first step of the minimax bound of `MA-3`. The
paper goes through the exit times of `lem:reduction` and sums their tails; here the pulls of `a` are
counted directly by the counts `s` at which its index is above an index of the optimal arm
(`exists_walk_le_of_action_eq`), which gives the same three terms with finite sums, and needs no
condition `T ≥ K`.
-/

@[expose] public section

open MeasureTheory Finset Learning Bandits Incognita.StochasticBandits

open ProbabilityTheory (gaussianReal cdf HasLaw iIndepFun IndepFun)

namespace Incognita.P009

/-- The fall `max_{1 ≤ k ≤ T} (-S_k / k - b_k / √k)` is a measurable function of the steps of the
walk. -/
lemma measurable_fall (b : ℕ → ℝ) (T : ℕ) :
    Measurable fun w : ℕ → ℝ ↦
      ⨆ k : Finset.Icc 1 T, (-((∑ i ∈ range k, w i) / k) - b k / √((k : ℕ) : ℝ)) :=
  Measurable.iSup fun k ↦ by fun_prop

/-- [INC-P009, proof of Lemma `lem:2b-decomp`, Step 1, along the runs] For an index policy with a
Gaussian index of level `Λ n` at the count `n`, on a Gaussian instance, and two arms `a`, `b`: with
`D` the fall of the index of `b` at the counts `1 ≤ k ≤ T` and `Z_s` the normalised centred sum of
the first `s` samples of `a`, almost surely
`N_a(T) ≤ 1 + #{1 ≤ s < T : √s ((θ_b - θ_a) - D) - √(2 Λ s) ≤ Z_s}`. -/
lemma ae_pullCount_le_one_add_sum_indicator {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (Λ : ℕ → ℝ) (T : ℕ) {alg : Algorithm Unit α ℝ}
    (halg : IsIndexPolicy alg (gaussianIndex fun _ n ↦ Λ n)) (θ : α → ℝ) (a b : α) :
    let ν := expFamilyBandit (gaussianReal 0 1) θ
    ∀ᵐ ω ∂(trajMeasure alg (Environment.bandit ν)).prod (streamMeasure ν),
      (pullCount IT.action a T ω.1 : ℝ) ≤ 1 + ∑ s ∈ Ico 1 T,
        {ω | √(s : ℝ) * ((θ b - θ a) - ⨆ k : Finset.Icc 1 T,
            (-((∑ i ∈ range k, (rewardByCount IT.action IT.feedback b (i + 1) ω - θ b)) / k) -
              √(2 * Λ k) / √((k : ℕ) : ℝ))) - √(2 * Λ s) ≤
          (∑ i ∈ range s, (rewardByCount IT.action IT.feedback a (i + 1) ω - θ a)) /
            √(s : ℝ)}.indicator 1 ω := by
  intro ν
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := trajMeasure alg (Environment.bandit ν))
    (ν := streamMeasure ν)).ae (ae_index_le_action_of_isIndexPolicy halg
      (measurable_gaussianIndex _) (Environment.bandit ν))] with ω hω
  set F := ⨆ k : Finset.Icc 1 T,
    (-((∑ i ∈ range k, (rewardByCount IT.action IT.feedback b (i + 1) ω - θ b)) / k) -
      √(2 * Λ k) / √((k : ℕ) : ℝ)) with hF
  have key := Incognita.P006.pullCount_le_add_sum_indicator_of_forall
    (A := fun n (ω' : (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ)) ↦ IT.action n ω'.1) (ω := ω) (a := a)
    (T := T) (u := 1) (fun _ ↦ ∅) (fun s ↦
      {ω | √(s : ℝ) * ((θ b - θ a) - ⨆ k : Finset.Icc 1 T,
          (-((∑ i ∈ range k, (rewardByCount IT.action IT.feedback b (i + 1) ω - θ b)) / k) -
            √(2 * Λ k) / √((k : ℕ) : ℝ))) - √(2 * Λ s) ≤
        (∑ i ∈ range s, (rewardByCount IT.action IT.feedback a (i + 1) ω - θ a)) / √(s : ℝ)})
    fun t ht hAt hs ↦ Or.inr <| by
      have hs : 1 ≤ pullCount IT.action a t ω.1 := hs
      have hst : pullCount IT.action a t ω.1 ≤ t := pullCount_le a t ω.1
      have hw := exists_walk_le_of_action_eq (T := T) (fun _ _ _ _ _ _ ↦ le_rfl)
        (fun _ _ _ _ _ _ _ ↦ le_rfl) θ a b hω ht hAt rfl hs
      change √((pullCount IT.action a t ω.1 : ℕ) : ℝ) * ((θ b - θ a) - F) -
        √(2 * Λ (pullCount IT.action a t ω.1)) ≤ _
      change _ ≤ (∑ i ∈ range (pullCount IT.action a t ω.1),
        (rewardByCount IT.action IT.feedback a (i + 1) ω - θ a)) /
          √((pullCount IT.action a t ω.1 : ℕ) : ℝ)
      generalize pullCount IT.action a t ω.1 = s at hs hst hw ⊢
      set Z := (∑ i ∈ range s, (rewardByCount IT.action IT.feedback a (i + 1) ω - θ a)) / √(s : ℝ)
      have hrs : 0 < √(s : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hs)
      have hw' : ∃ n : ℕ, 1 ≤ n ∧ n ≤ T ∧
          ∑ i ∈ range n, (rewardByCount IT.action IT.feedback b (i + 1) ω - θ b) ≤
            -((θ b - θ a) - (Z + √(2 * Λ s)) / √(s : ℝ)) * n - √(2 * Λ n) * √(n : ℝ) := by
        rcases hw with ⟨n, hn, hns, hle⟩ | ⟨n, hn, hnT, hle⟩
        · exact ⟨n, hn, by omega, hle⟩
        · exact ⟨n, hn, by omega, hle⟩
      obtain ⟨n, hn, hnT, hle⟩ := hw'
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hrn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
      -- the crossing at `n` bounds the fall from below
      have h1 : (θ b - θ a) - (Z + √(2 * Λ s)) / √(s : ℝ) ≤ F := by
        refine le_trans ?_ (le_ciSup (f := fun k : Finset.Icc 1 T ↦
          (-((∑ i ∈ range k, (rewardByCount IT.action IT.feedback b (i + 1) ω - θ b)) / k) -
            √(2 * Λ k) / √((k : ℕ) : ℝ)))
          (Set.finite_range _).bddAbove ⟨n, Finset.mem_Icc.2 ⟨hn, hnT⟩⟩)
        have h2 : (∑ i ∈ range n, (rewardByCount IT.action IT.feedback b (i + 1) ω - θ b)) / n ≤
            -((θ b - θ a) - (Z + √(2 * Λ s)) / √(s : ℝ)) - √(2 * Λ n) / √(n : ℝ) := by
          rw [div_le_iff₀ hn0]
          refine hle.trans_eq ?_
          have h3 : √(2 * Λ n) / √(n : ℝ) * n = √(2 * Λ n) * √(n : ℝ) := by
            rw [div_mul_eq_mul_div, div_eq_iff hrn.ne', mul_assoc, Real.mul_self_sqrt hn0.le]
          rw [sub_mul, h3]
        simp only
        linarith
      have h4 : (θ b - θ a) - F ≤ (Z + √(2 * Λ s)) / √(s : ℝ) := by linarith
      rw [le_div_iff₀ hrs] at h4
      linarith
  simp only [Set.indicator_empty, sum_const_zero, add_zero, Nat.cast_one] at key
  exact key

/-- [INC-P009, proof of Lemma `lem:2b-decomp`, Step 1] For an index policy with a Gaussian index of
level `Λ n` at the count `n`, on a Gaussian instance with a sub-optimal arm `a` of gap `Δ`, with
`b_n = √(2 Λ n)` and `D = max_{1 ≤ k ≤ T} (-S_k / k - b_k / √k)` for a walk `S` with `𝒩(0, 1)`
steps:
`E N_a(T) - 1 ≤ ∑_{1 ≤ s < T} E[Φ̄(√s (Δ - D) - b_s)]`. -/
lemma frozen_gaussian_decomposition_fall {α : Type*} [Finite α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) ℙ)
    (hξind : iIndepFun ξ ℙ) (Λ : ℕ → ℝ) (T : ℕ) {alg : Algorithm Unit α ℝ}
    (halg : IsIndexPolicy alg (gaussianIndex fun _ n ↦ Λ n)) (θ : α → ℝ) {a : α}
    (ha : θ a < ⨆ k, θ k) :
    let Δ := (⨆ k, θ k) - θ a
    let D : Ω → ℝ := fun ω ↦ ⨆ k : Finset.Icc 1 T,
      (-((∑ i ∈ range k, ξ i ω) / k) - √(2 * Λ k) / √((k : ℕ) : ℝ))
    ∫ ω, (pullCount IT.action a T ω : ℝ) ∂(trajMeasure alg
        (Environment.bandit (expFamilyBandit (gaussianReal 0 1) θ))) - 1 ≤
      ∑ s ∈ Ico 1 T, ∫ ω, cdf (gaussianReal 0 1) (-(√(s : ℝ) * (Δ - D ω) - √(2 * Λ s))) ∂ℙ := by
  intro Δ D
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
  -- the fall, as a function of the walk
  let F : (ℕ → ℝ) → ℝ := fun w ↦
    ⨆ k : Finset.Icc 1 T, (-((∑ i ∈ range k, w i) / k) - √(2 * Λ k) / √((k : ℕ) : ℝ))
  have hFm : Measurable F := measurable_fall (fun k ↦ √(2 * Λ k)) T
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  have hξl : HasLaw (fun ω i ↦ ξ i ω) μ ℙ :=
    hξind.hasLaw_infinitePi hξ (aemeasurable_pi_iff.2 fun i ↦ (hξ i).aemeasurable)
  have hWl : HasLaw (fun ω i ↦ W i ω) μ Q := (iIndepFun_rewardByCount_sub h b).hasLaw_infinitePi
    (hasLaw_rewardByCount_sub h b) (Measurable.of_eval hWm).aemeasurable
  -- the counts `s` at which the index of `a` is above the lowest index of `b`
  let C : ℕ → Set (ℝ × (ℕ → ℝ)) := fun s ↦ {q | √(s : ℝ) * (Δ - F q.2) - √(2 * Λ s) ≤ q.1}
  have hCm : ∀ s, MeasurableSet (C s) := fun s ↦
    measurableSet_le (by fun_prop) measurable_fst
  let B : ℕ → Set ((ℕ → Round Unit α ℝ) × (ℕ → α → ℝ)) := fun s ↦
    {ω | (Z s ω, fun i ↦ W i ω) ∈ C s}
  have hZm : ∀ s, Measurable (Z s) := fun s ↦ (Finset.measurable_sum _ fun i _ ↦
    (measurable_rewardByCount hAm hRm a (i + 1)).sub_const _).div_const _
  have hBm : ∀ s, MeasurableSet (B s) := fun s ↦
    ((hZm s).prodMk (Measurable.of_eval hWm)) (hCm s)
  have hBeq : ∀ s ∈ Ico 1 T, Q.real (B s) =
      ∫ ω, cdf (gaussianReal 0 1) (-(√(s : ℝ) * (Δ - D ω) - √(2 * Λ s))) ∂ℙ := by
    intro s hs
    have hlaw := (indepFun_sum_rewardByCount h hab s).hasLaw_prod
      (hasLaw_sum_rewardByCount_div_sqrt h a (mem_Ico.1 hs).1) hWl
    have hg : Measurable fun w : ℕ → ℝ ↦
        cdf (gaussianReal 0 1) (-(√(s : ℝ) * (Δ - F w) - √(2 * Λ s))) :=
      (ProbabilityTheory.monotone_cdf _).measurable.comp (by fun_prop)
    have h1 := hlaw.measureReal_eq (p := fun q ↦ q ∈ C s) (hCm s)
    have h2 : ((gaussianReal 0 1).prod μ).real (C s) =
        ∫ w, cdf (gaussianReal 0 1) (-(√(s : ℝ) * (Δ - F w) - √(2 * Λ s))) ∂μ := by
      rw [measureReal_def, Measure.prod_apply_symm (hCm s),
        ← integral_toReal (measurable_measure_prodMk_right (hCm s)).aemeasurable
          (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      change (gaussianReal 0 1).real (Set.Ici (√(s : ℝ) * (Δ - F w) - √(2 * Λ s))) = _
      beta_reduce
      rw [TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 one_ne_zero]
      simp
    exact (h1.trans h2).trans (hξl.integral_comp hg.aestronglyMeasurable).symm
  -- the pulls of `a`, counted along the run
  have hae : ∀ᵐ ω ∂Q, (pullCount IT.action a T ω.1 : ℝ) ≤
      1 + ∑ s ∈ Ico 1 T, (B s).indicator 1 ω := by
    have := ae_pullCount_le_one_add_sum_indicator Λ T halg θ a b
    rw [← hΔ] at this
    exact this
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
  rw [sum_congr rfl hBeq] at hE
  linarith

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
  let D : Ω → ℝ := fun ω ↦ ⨆ k : Finset.Icc 1 T,
    (-((∑ i ∈ range k, ξ i ω) / k) - √(2 * Λ k) / √((k : ℕ) : ℝ))
  have : IsProbabilityMeasure ℙ := (hξ 0).isProbabilityMeasure
  have hDm : Measurable D :=
    (measurable_fall (fun k ↦ √(2 * Λ k)) T).comp (Measurable.of_eval hξm)
  have hΔ : 0 < Δ := sub_pos.2 ha
  refine (frozen_gaussian_decomposition_fall hξ hξind Λ T halg θ ha).trans ?_
  have hterm : ∀ s ∈ Ico 1 T,
      ∫ ω, cdf (gaussianReal 0 1) (-(√(s : ℝ) * (Δ - D ω) - √(2 * Λ s))) ∂ℙ ≤
        cdf (gaussianReal 0 1) (-(√(s : ℝ) * Δ - √(2 * Λ s))) +
          cdf (gaussianReal 0 1) (-(√(s : ℝ) * (η * Δ) - √(2 * Λ s))) * p 0 +
            p ((1 - η) * Δ) := by
    intro s hs
    have hT : 1 ≤ T := by have := mem_Ico.1 hs; omega
    -- the fall reaches `γ` exactly when the walk crosses the boundary with the drift `γ`
    have hp : ∀ γ, ℙ.real {ω | γ ≤ D ω} = p γ := by
      intro γ
      congr 1
      ext ω
      have : Nonempty (Finset.Icc 1 T) := ⟨⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩⟩
      have hle : ∀ n : ℕ, 1 ≤ n → (γ ≤ -((∑ i ∈ range n, ξ i ω) / n) - √(2 * Λ n) / √(n : ℝ) ↔
          ∑ i ∈ range n, ξ i ω ≤ -γ * n - √(2 * Λ n) * √(n : ℝ)) := by
        intro n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have h1 : √(2 * Λ n) / √(n : ℝ) * n = √(2 * Λ n) * √(n : ℝ) := by
          rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.2 hn0).ne', mul_assoc,
            Real.mul_self_sqrt hn0.le]
        rw [← h1, ← sub_mul, ← div_le_iff₀ hn0]
        constructor <;> intro h <;> linarith
      constructor
      · intro h
        obtain ⟨⟨n, hn⟩, hnD⟩ := exists_eq_ciSup_of_finite (f := fun k : Finset.Icc 1 T ↦
          (-((∑ i ∈ range k, ξ i ω) / k) - √(2 * Λ k) / √((k : ℕ) : ℝ)))
        obtain ⟨hn1, hnT⟩ := Finset.mem_Icc.1 hn
        exact ⟨n, hn1, hnT, (hle n hn1).1 (le_of_le_of_eq h hnD.symm)⟩
      · rintro ⟨n, hn1, hnT, h⟩
        exact ((hle n hn1).2 h).trans (le_ciSup (f := fun k : Finset.Icc 1 T ↦
          (-((∑ i ∈ range k, ξ i ω) / k) - √(2 * Λ k) / √((k : ℕ) : ℝ)))
          (Set.finite_range _).bddAbove ⟨n, Finset.mem_Icc.2 ⟨hn1, hnT⟩⟩)
    have hm : ∀ γ, MeasurableSet {ω | γ ≤ D ω} := fun γ ↦ measurableSet_le measurable_const hDm
    have hi : ∀ (γ c : ℝ), Integrable (fun ω ↦ c * {ω | γ ≤ D ω}.indicator (1 : Ω → ℝ) ω) ℙ :=
      fun γ c ↦ ((integrable_const (1 : ℝ)).indicator (hm γ)).const_mul c
    set A := cdf (gaussianReal 0 1) (-(√(s : ℝ) * Δ - √(2 * Λ s)))
    set B := cdf (gaussianReal 0 1) (-(√(s : ℝ) * (η * Δ) - √(2 * Λ s)))
    have hint : ∫ ω, (A + B * {ω | 0 ≤ D ω}.indicator (1 : Ω → ℝ) ω +
        1 * {ω | (1 - η) * Δ ≤ D ω}.indicator (1 : Ω → ℝ) ω) ∂ℙ =
          A + B * p 0 + p ((1 - η) * Δ) := by
      have hAB : Integrable (fun ω ↦ A + B * {ω | 0 ≤ D ω}.indicator (1 : Ω → ℝ) ω) ℙ :=
        (integrable_const _).add (hi _ _)
      rw [integral_add hAB (hi _ _),
        integral_add (integrable_const _) (hi _ _), integral_const_mul, integral_const_mul,
        integral_indicator_one (hm _), integral_indicator_one (hm _), hp, hp]
      simp
    rw [← hint]
    refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ ProbabilityTheory.cdf_nonneg _ _)
      (((integrable_const _).add (hi _ _)).add (hi _ _)) (ae_of_all _ fun ω ↦ ?_)
    have hA : 0 ≤ A := ProbabilityTheory.cdf_nonneg _ _
    have hB : 0 ≤ B := ProbabilityTheory.cdf_nonneg _ _
    have hs0 := Real.sqrt_nonneg (s : ℝ)
    have hcdf := ProbabilityTheory.monotone_cdf (gaussianReal 0 1)
    have h1 := ProbabilityTheory.cdf_le_one (gaussianReal 0 1)
      (-(√(s : ℝ) * (Δ - D ω) - √(2 * Λ s)))
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs with h2 h3 h3
    · linarith
    · have : _ ≤ B := hcdf (neg_le_neg (sub_le_sub_right (mul_le_mul_of_nonneg_left
        (by linarith : η * Δ ≤ Δ - D ω) hs0) _))
      linarith
    · linarith
    · have : _ ≤ A := hcdf (neg_le_neg (sub_le_sub_right (mul_le_mul_of_nonneg_left
        (by linarith : Δ ≤ Δ - D ω) hs0) _))
      linarith
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hT : ((T - 1 : ℕ) : ℝ) * p ((1 - η) * Δ) ≤ T * p ((1 - η) * Δ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le T 1) measureReal_nonneg
  exact hsum.trans (by linarith)

end Incognita.P009
