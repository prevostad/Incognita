/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.LowerSegment

/-! # P009, `thm:lower`(ii), (iii): stage 1 on the dyadic blocks of `[√T, T]`

The class bound of an anytime learner holds at the end of every dyadic block `(2^k, 2^(k+1)]` of
`[√T, T]`; the failures of the arm `1` at these rounds cost the arm `2` disjoint blocks, and their
costs add up [INC-P009, proofs of Theorem `thm:lower`(ii), Steps 1 and 2, and (iii), Step 1].

* `sum_blocks_le`, `sum_blocks_prob_le`, `mul_prob_iUnion_blocks_le`: (`eq:1a-blocks`), pointwise
  and in expectation.
* `exists_dyadic_blocks`: the blocks, and their number; `exists_blocks_event`: failures of
  probability `K / t` at their ends cost at least `K log T / 8` rounds.
* `not_class_bound_anytime`: the class bound is contradicted, for every family.

The two parts have one proof here, that of (iii) (the localized mixture lemma on each block) for a
general family: (ii) follows from it in `LowerAnytime.lean`.
-/

@[expose] public section

open MeasureTheory Learning Bandits Set Filter

open ProbabilityTheory (cgf integrableExpSet IsMarkovKernel)

namespace Incognita.P009

open StochasticBandits

/-- (`eq:1a-blocks`) of [INC-P009, proof of Theorem `thm:lower`(ii), Step 2], pointwise: when the
arm `i₁` has at most `n₁` pulls at the end of the block `(2^k, 2^(k+1)]`, with `n₁` at most a
quarter of `2^(k+1)`, the other arms get a quarter of `2^(k+1)` in this block. -/
lemma sum_blocks_le {α Ω : Type*} [Fintype α] [DecidableEq α] {i₁ i₂ : α} (hi : i₁ ≠ i₂)
    (A : ℕ → Ω → α) {T a n : ℕ} (han : a ≤ n) (hn : 2 ^ n ≤ T) {n₁ : ℝ}
    (hn₁ : ∀ k ∈ Finset.Ico a n, n₁ ≤ 2 ^ (k + 1) / 4) (ω : Ω) :
    ∑ k ∈ Finset.Ico a n, {ω | (pullCount A i₁ (2 ^ (k + 1)) ω : ℝ) ≤ n₁}.indicator
        (fun _ ↦ (2 : ℝ) ^ (k + 1) / 4) ω ≤
      pullCount A i₂ T ω + ∑ j with j ≠ i₁ ∧ j ≠ i₂, (pullCount A j T ω : ℝ) := by
  -- the rounds given to the other arms
  let H : ℕ → ℝ := fun t ↦
    pullCount A i₂ t ω + ∑ j with j ≠ i₁ ∧ j ≠ i₂, (pullCount A j t ω : ℝ)
  have hH : Monotone H := fun s t hst ↦ add_le_add (Nat.cast_le.2 (pullCount_mono _ hst _))
    (Finset.sum_le_sum fun j _ ↦ Nat.cast_le.2 (pullCount_mono _ hst _))
  have hH0 : ∀ t, 0 ≤ H t := fun t ↦ by positivity
  have hblock : ∀ k ∈ Finset.Ico a n, {ω | (pullCount A i₁ (2 ^ (k + 1)) ω : ℝ) ≤ n₁}.indicator
      (fun _ ↦ (2 : ℝ) ^ (k + 1) / 4) ω ≤ H (2 ^ (k + 1)) - H (2 ^ k) := by
    intro k hk
    by_cases hω : (pullCount A i₁ (2 ^ (k + 1)) ω : ℝ) ≤ n₁
    · rw [indicator_of_mem (by exact hω)]
      have h1 := pullCount_add_pullCount_add_sum hi A (2 ^ (k + 1)) ω
      have h2 := pullCount_add_pullCount_add_sum hi A (2 ^ k) ω
      have h3 : (0 : ℝ) ≤ pullCount A i₁ (2 ^ k) ω := Nat.cast_nonneg _
      have h4 := hn₁ k hk
      push_cast at h1 h2
      simp only [H]
      linarith [pow_succ (2 : ℝ) k]
    · rw [indicator_of_notMem (by exact hω)]
      exact sub_nonneg.2 (hH (Nat.pow_le_pow_right two_pos k.le_succ))
  calc _ ≤ ∑ k ∈ Finset.Ico a n, (H (2 ^ (k + 1)) - H (2 ^ k)) := Finset.sum_le_sum hblock
    _ = H (2 ^ n) - H (2 ^ a) := Finset.sum_Ico_sub (fun k ↦ H (2 ^ k)) han
    _ ≤ H T := by linarith [hH hn, hH0 (2 ^ a)]

section Blocks

variable {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {i₁ i₂ : α} (hi : i₁ ≠ i₂) (alg : Algorithm Unit α ℝ) (ν : ProbabilityTheory.Kernel α ℝ)
  [IsMarkovKernel ν] {T a n : ℕ} (han : a ≤ n) (hn : 2 ^ n ≤ T) {n₁ : ℝ}
  (hn₁ : ∀ k ∈ Finset.Ico a n, n₁ ≤ 2 ^ (k + 1) / 4)

omit [Fintype α] in
/-- The event that the arm `i` has at most `n₁` pulls at the round `t` is measurable. -/
lemma measurableSet_pullCount_le_real (i : α) (t : ℕ) (n₁ : ℝ) :
    MeasurableSet {ω : ℕ → Round Unit α ℝ | (pullCount IT.action i t ω : ℝ) ≤ n₁} :=
  measurableSet_le (measurable_from_top.comp (measurable_pullCount IT.measurable_action i t))
    measurable_const

include hi han hn hn₁

/-- (`eq:1a-blocks`) of [INC-P009, proof of Theorem `thm:lower`(ii), Step 2] in expectation: the
failures of the arm `i₁` at the ends of the blocks cost the arm `i₂` a quarter of each block, up to
the ghosts. -/
lemma sum_blocks_prob_le :
    ∑ k ∈ Finset.Ico a n, (2 : ℝ) ^ (k + 1) / 4 *
        (trajMeasure alg (Environment.bandit ν)).real
          {ω | (pullCount IT.action i₁ (2 ^ (k + 1)) ω : ℝ) ≤ n₁} ≤
      ∫ ω in ⋃ k ∈ Finset.Ico a n, {ω | (pullCount IT.action i₁ (2 ^ (k + 1)) ω : ℝ) ≤ n₁},
          (pullCount IT.action i₂ T ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) +
        ∫ ω, ∑ j with j ≠ i₁ ∧ j ≠ i₂, (pullCount IT.action j T ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) := by
  set P := trajMeasure alg (Environment.bandit ν)
  set F : ℕ → Set (ℕ → Round Unit α ℝ) :=
    fun k ↦ {ω | (pullCount IT.action i₁ (2 ^ (k + 1)) ω : ℝ) ≤ n₁} with hF
  have hFm : ∀ k, MeasurableSet (F k) := fun k ↦ measurableSet_pullCount_le_real i₁ _ n₁
  have hUm : MeasurableSet (⋃ k ∈ Finset.Ico a n, F k) :=
    Finset.measurableSet_biUnion _ fun k _ ↦ hFm k
  have hNi : ∀ j, Integrable (fun ω ↦ (pullCount IT.action j T ω : ℝ)) P :=
    fun j ↦ integrable_pullCount IT.measurable_action j T
  have hG := integrable_finsetSum (Finset.univ.filter fun j ↦ j ≠ i₁ ∧ j ≠ i₂) fun j _ ↦ hNi j
  have hind : ∀ k ∈ Finset.Ico a n,
      Integrable ((F k).indicator fun _ ↦ (2 : ℝ) ^ (k + 1) / 4) P :=
    fun k _ ↦ (integrable_const _).indicator (hFm k)
  have h1 : ∑ k ∈ Finset.Ico a n, (2 : ℝ) ^ (k + 1) / 4 * P.real (F k) =
      ∫ ω, ∑ k ∈ Finset.Ico a n, (F k).indicator (fun _ ↦ (2 : ℝ) ^ (k + 1) / 4) ω ∂P := by
    rw [integral_finsetSum _ hind]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_indicator_const _ (hFm k), smul_eq_mul, mul_comm]
  rw [h1, ← integral_indicator hUm, ← integral_add ((hNi i₂).indicator hUm) hG]
  refine integral_mono (integrable_finsetSum _ hind) (((hNi i₂).indicator hUm).add hG) fun ω ↦ ?_
  by_cases hω : ω ∈ ⋃ k ∈ Finset.Ico a n, F k
  · simp only [indicator_of_mem hω]
    exact sum_blocks_le hi IT.action han hn hn₁ ω
  · simp only [indicator_of_notMem hω, zero_add]
    refine (Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (fun h ↦ hω ?_) _).trans_le
      (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _)
    exact mem_biUnion (Finset.mem_coe.2 hk) h

/-- The event that the arm `i₁` fails at the end of one of the blocks has a small probability
[INC-P009, proof of Theorem `thm:lower`(ii), Step 3, (X2)]: it costs a quarter of the first
block. -/
lemma mul_prob_iUnion_blocks_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 2 ^ (a + 1)) :
    s / 4 * (trajMeasure alg (Environment.bandit ν)).real
        (⋃ k ∈ Finset.Ico a n, {ω | (pullCount IT.action i₁ (2 ^ (k + 1)) ω : ℝ) ≤ n₁}) ≤
      ∫ ω, (pullCount IT.action i₂ T ω : ℝ) ∂(trajMeasure alg (Environment.bandit ν)) +
        ∫ ω, ∑ j with j ≠ i₁ ∧ j ≠ i₂, (pullCount IT.action j T ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit ν)) := by
  set P := trajMeasure alg (Environment.bandit ν)
  have h1 := (sum_blocks_prob_le hi alg ν han hn hn₁).trans (add_le_add_left
    (setIntegral_le_integral (integrable_pullCount IT.measurable_action i₂ T)
      (.of_forall fun ω ↦ Nat.cast_nonneg _)) _)
  refine le_trans ?_ h1
  refine (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le (Finset.Ico a n) _)
    (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  have h2 : (2 : ℝ) ^ (a + 1) ≤ 2 ^ (k + 1) :=
    pow_le_pow_right₀ one_le_two (by have := (Finset.mem_Ico.1 hk).1; omega)
  linarith

end Blocks

/-- The dyadic blocks of [INC-P009, proof of Theorem `thm:lower`(ii), Step 0]: the rounds
`2^(k+1)`, `a ≤ k < n`, are in `[2 √T, T]`, and there are at least `2 log T / (5 log 2)` of them. -/
lemma exists_dyadic_blocks {T : ℕ} (hL : 96 ≤ Real.log T) :
    ∃ a n : ℕ, a ≤ n ∧ 2 ^ n ≤ T ∧ 2 * √(T : ℝ) ≤ 2 ^ (a + 1) ∧
      2 * Real.log T / (5 * Real.log 2) ≤ ((Finset.Ico a n).card : ℝ) := by
  have hT0 : T ≠ 0 := by rintro rfl; norm_num at hL
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h1 : (T : ℝ) ≤ 2 ^ (Nat.log 2 T + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two T).le
  have h2 : Real.log T ≤ (Nat.log 2 T + 1) * Real.log 2 := by
    have := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, Nat.cast_add_one] at this
  set n := Nat.log 2 T
  have hn : (100 : ℝ) < n := by nlinarith
  have hn' : 100 < n := by exact_mod_cast hn
  refine ⟨(n + 2) / 2, n, by omega, Nat.pow_log_le_self 2 hT0, ?_, ?_⟩
  · rw [pow_succ']
    gcongr
    rw [Real.sqrt_le_left (by positivity), ← pow_mul]
    exact h1.trans (pow_le_pow_right₀ one_le_two (by omega))
  · rw [Nat.card_Ico, div_le_iff₀ (by positivity)]
    have h3 : (n : ℝ) ≤ 2 * ((n - (n + 2) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega)
    nlinarith

/-- The failures at the ends of the dyadic blocks of `[√T, T]` add up [INC-P009, proofs of Theorems
`thm:sc`(ii), Steps 7b and 7c, and `thm:price`(ii)]: if the arm `i₁` has at most `n₁ ≤ √T / 4` pulls
at each round `t ∈ [√T, T]` with probability at least `K / t`, the union `E` of these failures costs
the arm `i₂` at least `K log T / 8` rounds, up to the ghosts, and `P(E)` is small. -/
lemma exists_blocks_event {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {i₁ i₂ : α} (hi : i₁ ≠ i₂) (alg : Algorithm Unit α ℝ) {T : ℕ}
    (hL : 96 ≤ Real.log T) {n₁ : ℝ} (hn₁ : n₁ ≤ √(T : ℝ) / 4) :
    ∃ E : Set (ℕ → Round Unit α ℝ), MeasurableSet E ∧
      ∀ (ν : ProbabilityTheory.Kernel α ℝ) [IsMarkovKernel ν] (K : ℝ), 0 ≤ K →
      let P := trajMeasure alg (Environment.bandit ν)
      let G : (ℕ → Round Unit α ℝ) → ℝ :=
        fun ω ↦ ∑ j with j ≠ i₁ ∧ j ≠ i₂, (pullCount IT.action j T ω : ℝ)
      (∀ t : ℕ, √(T : ℝ) ≤ t → t ≤ T →
        K ≤ t * P.real {ω | (pullCount IT.action i₁ t ω : ℝ) ≤ n₁}) →
      Real.log T / 8 * K ≤ ∫ ω in E, (pullCount IT.action i₂ T ω : ℝ) ∂P + ∫ ω, G ω ∂P ∧
        √(T : ℝ) / 4 * P.real E ≤ ∫ ω, (pullCount IT.action i₂ T ω : ℝ) ∂P + ∫ ω, G ω ∂P := by
  obtain ⟨m, n, hmn, hnT, hmT, hcard⟩ := exists_dyadic_blocks hL
  have hs0 : 0 ≤ √(T : ℝ) := Real.sqrt_nonneg _
  have hblock : ∀ j ∈ Finset.Ico m n, 2 * √(T : ℝ) ≤ 2 ^ (j + 1) := fun j hj ↦
    hmT.trans (pow_le_pow_right₀ one_le_two (by have := (Finset.mem_Ico.1 hj).1; omega))
  have hn₁b : ∀ j ∈ Finset.Ico m n, n₁ ≤ 2 ^ (j + 1) / 4 := fun j hj ↦ by linarith [hblock j hj]
  refine ⟨_, Finset.measurableSet_biUnion (Finset.Ico m n) fun j _ ↦
    measurableSet_pullCount_le_real i₁ (2 ^ (j + 1)) n₁, ?_⟩
  intro ν _ K hK P G h
  refine ⟨?_, mul_prob_iUnion_blocks_le hi alg ν hmn hnT hn₁b hs0 (by linarith)⟩
  refine le_trans ?_ ((Finset.card_nsmul_le_sum _ _ (K / 4) fun j hj ↦ ?_).trans
    (sum_blocks_prob_le hi alg ν hmn hnT hn₁b))
  · have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h6 : Real.log T / 2 ≤ ((Finset.Ico m n).card : ℝ) := by
      refine le_trans ?_ hcard
      rw [div_le_div_iff₀ two_pos (by positivity)]
      nlinarith
    rw [nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right h6 hK]
  · have h1 := h (2 ^ (j + 1)) (by push_cast; linarith [hblock j hj])
      ((Nat.pow_le_pow_right two_pos (Finset.mem_Ico.1 hj).2).trans hnT)
    push_cast at h1
    linarith

/-- The arithmetic of [INC-P009, proof of Theorem `thm:lower`(iii), Step 1a]: at the end `t` of a
block, `l = log t ≥ L / 2`, a failure has a probability at least `C q L log L / (4 √2 t)`. -/
lemma block_prob_arith {t L l C q B p : ℝ} (ht : 0 < t) (hL : 1 ≤ L) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hl : L / 2 ≤ l) (hBl : l / 2 ≤ B) (hB : q * √l * Real.log L / t ≤ Real.exp (-B))
    (hp : C / 2 * √B * Real.exp (-B) ≤ p) : C * q * L * Real.log L / (4 * √2) ≤ t * p := by
  have hl0 : 0 ≤ l := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hsq : √l / √2 ≤ √B := by
    rw [← Real.sqrt_div hl0]
    exact Real.sqrt_le_sqrt hBl
  calc C * q * L * Real.log L / (4 * √2) = C * q * (L / 2) * Real.log L / (2 * √2) := by ring
    _ ≤ C * q * l * Real.log L / (2 * √2) := by gcongr
    _ = C * q * (√l * √l) * Real.log L / (2 * √2) := by rw [Real.mul_self_sqrt hl0]
    _ = t * (C / 2 * (√l / √2) * (q * √l * Real.log L / t)) := by field_simp
    _ ≤ t * (C / 2 * √B * Real.exp (-B)) := by gcongr
    _ ≤ t * p := by gcongr

/-- The arithmetic of [INC-P009, proof of Theorem `thm:lower`(iii), Step 1c]: the costs of the
failures at the ends of the blocks add up to at least `10 log L`. -/
lemma blocks_cost_arith {L C v w q I S m : ℝ} (hL : 1 ≤ L) (hC : 0 < C) (hv : 0 < v) (hw : 0 < w)
    (hq0 : 0 < q) (hq : q * (C * v * w ^ 2) = 3200 * √2 * Real.exp 4 * Real.log 2)
    (hI : v * (w / (2 * Real.exp 2 * L)) ^ 2 / 2 ≤ I) (hm : 2 * L / (5 * Real.log 2) ≤ m)
    (hS : m * (C * q * L * Real.log L / (4 * √2) / 4) ≤ S) : 10 * Real.log L ≤ I * S := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have h4 : Real.exp 4 = Real.exp 2 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have hI0 : 0 ≤ I := le_trans (by positivity) hI
  calc 10 * Real.log L = 3200 * √2 * Real.exp 4 * Real.log 2 * Real.log L /
        (320 * √2 * Real.exp 4 * Real.log 2) := by field_simp; ring
    _ = v * (w / (2 * Real.exp 2 * L)) ^ 2 / 2 *
        (2 * L / (5 * Real.log 2) * (C * q * L * Real.log L / (4 * √2) / 4)) := by
        rw [← hq, h4]; field_simp; ring
    _ ≤ I * S := by gcongr; exact le_trans (by gcongr) hS

section Segment

variable {𝔪 : Measure ℝ} [SigmaFinite 𝔪] [NeZero 𝔪] {ϑ₀ w₀ vm vp : ℝ}
  {α : Type*} [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] {i₁ i₂ : α}

/-- [INC-P009, proofs of Theorem `thm:lower`(ii) and (iii)] No anytime learner satisfies the class
bound with the budget `B t` at every round `t ∈ [√T, T]`, under the conditions of the paper on
`L = log T`, even on the only instances whose arms `i₁` and `i₂` differ by at most `w₀`. -/
lemma not_class_bound_anytime (h𝔪 : ∀ c : ℝ, ¬ id =ᵐ[𝔪] fun _ ↦ c) (hw₀ : 0 < w₀)
    (hvm : sInf (iteratedDeriv 2 (cgf id 𝔪) '' Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vm)
    (hvp : sSup (iteratedDeriv 2 (cgf id 𝔪) '' Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) = vp)
    {A : Set ℝ} (hA : IsParameterSet 𝔪 A) (hseg : Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) ⊆ A)
    [Fintype α] (hi : i₁ ≠ i₂) (alg : Algorithm Unit α ℝ) {T : ℕ} (hT : 3 ≤ T)
    {r cE cX q L k : ℝ} (hLT : Real.log T = L) (hr : vp / vm = r)
    (hcE : 0.0526 * Real.exp (-10.98 - 4.2 * r) / (r * (1 + 2 * r) ^ (1.1 : ℝ)) = cE)
    (hcE0 : 0 < cE) (hq0 : 0 < q)
    (hq : q * (cE * vm * w₀ ^ 2) = 3200 * √2 * Real.exp 4 * Real.log 2)
    (hcX : vm * w₀ ^ 2 * (3 * Real.exp (-3.5) / (4 * 2.4 * √(2 * Real.pi)) *
      Real.exp (-(5 * r)) / √r) / (64 * √2 * Real.exp 4) = cX) (hcX0 : 0 ≤ cX)
    (hk : ((Fintype.card α : ℝ) - 2) *
      (vp * w₀ ^ 2 / (8 * Real.exp 2) + r / (36 * Real.exp 2)) = k) (hk0 : 0 ≤ k)
    (hL96 : 96 ≤ L) (hl1 : 1 ≤ Real.log L) (hkl : k ≤ Real.log L)
    (hcond : (96 * r ≤ L ∧
        sInf {y₀ : ℝ | 4 * r ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y → 2 * √y ≤ Real.exp (y / (8 * r))} ≤ L / 4 ∧
        16 * Real.exp 2 ≤ 4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2)) ∧
      (2 * ((⌊Real.logb 2 (4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2))⌋₊ : ℝ) + 1) ≤
          Real.exp (L / (256 * r)) ∧
        1.1 * (8 * r * (L / (16 * r) + 2) * Real.exp (-(L / (256 * r)))) +
          Real.exp (-(L / (256 * r))) * Real.log L ≤ Real.log 2) ∧
      2 * (16 * Real.exp 4 * L ^ 4 / (vm * w₀ ^ 2) + 1) * (L + k) ≤ Real.exp (L / 2))
    (hE3 : L + k / L ^ 3 < cX / (16 * Real.exp 4 *
      ((⌊Real.logb 2 (16 * Real.exp 4 * L ^ 4 / (vm * w₀ ^ 2))⌋₊ : ℝ) + 1) ^ 4) *
        L ^ (-7 / 2 : ℝ) * min (q * Real.exp (-1) * L ^ 9) √(Real.exp L))
    {B : ℕ → ℝ} (hB1 : ∀ t : ℕ, √(T : ℝ) ≤ t → t ≤ T → Real.log t / 2 ≤ B t)
    (hB2 : ∀ t : ℕ, √(T : ℝ) ≤ t → t ≤ T → B t ≤ L - 1)
    (hB : ∀ t : ℕ, √(T : ℝ) ≤ t → t ≤ T →
      q * √(Real.log t) * Real.log L / t ≤ Real.exp (-(B t))) :
    ¬ ∀ t : ℕ, √(T : ℝ) ≤ t → t ≤ T →
      ∀ θ : α → ℝ, (∀ k, θ k ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀)) → |θ i₁ - θ i₂| ≤ w₀ →
      ∀ [IsMarkovKernel (expFamilyBandit 𝔪 θ)], ∀ a, θ a < (⨆ k, θ k) →
        (expFamilyKinf 𝔪 θ a).toReal * (∫ ω, (pullCount IT.action a t ω : ℝ)
          ∂(trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))) - 1) ≤
            B t - vp * w₀ ^ 2 / 2 := by
  intro hcl
  obtain ⟨⟨hC0, hlr, hn₁⟩, ⟨hJn, hC1⟩, hE2⟩ := hcond
  have hL0 : 0 < L := by linarith
  have hT0 : (0 : ℝ) < T := by positivity
  have hTexp : Real.exp L = T := by rw [← hLT, Real.exp_log hT0]
  have hsT : Real.exp (L / 2) = √(T : ℝ) := by rw [Real.exp_half, hTexp]
  have hTT : √(T : ℝ) ≤ T := Real.sqrt_le_self_iff.2 (.inr (by exact_mod_cast (by omega : 1 ≤ T)))
  have hclT := hcl T hTT le_rfl
  have hBT := hB2 T hTT le_rfl
  have hJ := hseg.trans hA.subset_interior
  have hϑ : ϑ₀ ∈ Icc (ϑ₀ - 4 * w₀) (ϑ₀ + w₀) := ⟨by linarith, by linarith⟩
  obtain ⟨hvm0, hquad⟩ := sInf_iteratedDeriv_pos_and_toReal_klDiv_mem_Icc h𝔪 (hϑ.1.trans hϑ.2)
    hJ hvm hvp
  have hι : 0 ≤ vp * w₀ ^ 2 / 2 := by
    have := iteratedDeriv_two_cgf_mem_Icc hJ hvm hvp hϑ
    have : 0 ≤ vp := hvm0.le.trans (this.1.trans this.2)
    positivity
  have hE1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hx' : ∀ x ∈ Icc (w₀ / (2 * Real.exp 2 * L)) (w₀ / (2 * Real.exp 1 * L)), 0 < x ∧ x ≤ w₀ :=
    fun x hx ↦ ⟨lt_of_lt_of_le (by positivity) hx.1,
      hx.2.trans (div_le_self hw₀.le (by nlinarith))⟩
  -- the thresholds `n₁ ≤ n₂ ≤ √T / 2 - 1`
  rw [hsT] at hE2
  have hn₂0 : 0 ≤ 16 * Real.exp 4 * L ^ 4 / (vm * w₀ ^ 2) := by positivity
  have hn₁₂ : 4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2) ≤ 16 * Real.exp 4 * L ^ 4 / (vm * w₀ ^ 2) := by
    have : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    gcongr
    norm_num
  have hn₂ : 2 * (16 * Real.exp 4 * L ^ 4 / (vm * w₀ ^ 2) + 1) ≤ √(T : ℝ) := by nlinarith
  obtain ⟨n₁, hn₁e⟩ : ∃ n₁, n₁ = 4 * Real.exp 4 * L ^ 2 / (vm * w₀ ^ 2) := ⟨_, rfl⟩
  -- the blocks
  obtain ⟨a, n, han, hnT, haT, hcard⟩ := exists_dyadic_blocks (hLT ▸ hL96)
  rw [hLT] at hcard
  have hblock : ∀ j ∈ Finset.Ico a n, 2 * √(T : ℝ) ≤ 2 ^ (j + 1) ∧ 2 ^ (j + 1) ≤ T := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact ⟨haT.trans (pow_le_pow_right₀ one_le_two (by omega)),
      (Nat.pow_le_pow_right two_pos (by omega)).trans hnT⟩
  have hn₁b : ∀ j ∈ Finset.Ico a n, n₁ ≤ 2 ^ (j + 1) / 4 := fun j hj ↦ by
    linarith [(hblock j hj).1]
  let F : Set (ℕ → Round Unit α ℝ) :=
    ⋃ j ∈ Finset.Ico a n, {ω | (pullCount IT.action i₁ (2 ^ (j + 1)) ω : ℝ) ≤ n₁}
  have hkL : k / L ≤ k := div_le_self hk0 (by linarith)
  have hgh := (ghosts_cost_le_of_close h𝔪 hw₀ hvm hvp hA hseg hi hT le_rfl alg
    (by linarith) hclT).1
  simp only [hLT, hr, hk] at hgh
  have h2 := stage_two_le_of_close h𝔪 hw₀ hvm hvp hA hseg hi hT alg (B := B T)
    (Γ := 9 * Real.log L) (by linarith) (by linarith) hclT (fun _ ↦ F)
  simp only [hLT, hr, hk, hcX] at h2
  have h3 := h2 (hlr.trans (by linarith)) (le_trans (by linarith [Real.one_le_exp zero_le_two]) hn₁)
    (by linarith)
    (fun x _ ↦ Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_pullCount_le_real i₁ _ n₁)
    (fun x hx _ ↦ by
      -- stage 1, summed over the blocks
      obtain ⟨hx0, hxw⟩ := hx' x hx
      have hprob : ∀ j ∈ Finset.Ico a n, cE * q * L * Real.log L / (4 * √2) / 4 ≤
          2 ^ (j + 1) / 4 * (trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 fun k ↦
            if k = i₁ then ϑ₀ else if k = i₂ then ϑ₀ - x else ϑ₀ - 4 * w₀))).real
              {ω | (pullCount IT.action i₁ (2 ^ (j + 1)) ω : ℝ) ≤ n₁} := by
        intro j hj
        have ht1 : √(T : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
          push_cast; linarith [(hblock j hj).1, Real.sqrt_nonneg (T : ℝ)]
        have ht2 := (hblock j hj).2
        have hl : L / 2 ≤ Real.log ((2 ^ (j + 1) : ℕ) : ℝ) := by
          rw [Real.le_log_iff_exp_le (by positivity), hsT]
          exact ht1
        have hp := stage_one_prob h𝔪 hw₀ hvm hvp hJ (i₁ := i₁) (i₂ := i₂) alg (2 ^ (j + 1)) hr hx
          hC0 hlr hn₁ hJn hC1 (B := B (2 ^ (j + 1))) (by linarith [hB1 _ ht1 ht2])
          (by linarith [hB2 _ ht1 ht2]) fun u hu ↦ by
            have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu.1
            intro ν _
            exact arm_one_cost_le_of_close h𝔪 hw₀ hvm hvp hJ hi alg (hcl _ ht1 ht2)
              (y := ϑ₀ - x - u) (z := ϑ₀ - x)
              (by linarith [hu.2]) (by linarith) (by linarith [hu.2]) (by linarith)
        rw [hcE, ← hn₁e] at hp
        have h5 := block_prob_arith (by positivity) (by linarith) hcE0.le hq0.le hl
          (hB1 _ ht1 ht2) (hB _ ht1 ht2) hp
        push_cast at h5
        linarith
      have hsum := (Finset.card_nsmul_le_sum _ _ _ hprob).trans
        (sum_blocks_prob_le hi alg _ han hnT hn₁b)
      rw [nsmul_eq_mul] at hsum
      have hI : vm * (w₀ / (2 * Real.exp 2 * L)) ^ 2 / 2 ≤ (InformationTheory.klDiv
          (𝔪.expFamily id (ϑ₀ - x)) (𝔪.expFamily id ϑ₀)).toReal := by
        refine le_trans ?_ (hquad (ϑ₀ - x) ⟨by linarith, by linarith⟩ ϑ₀ hϑ).1
        rw [sub_sub_cancel]
        gcongr
        exact hx.1
      have h6 := blocks_cost_arith (by linarith) hcE0 hvm0 hw₀ hq0 hq hI hcard hsum
      rw [mul_add] at h6
      have h7 := hgh x hx
      linarith)
    (fun x hx _ ↦ by
      -- (X2)
      obtain ⟨hx0, hxw⟩ := hx' x hx
      have h4 := mul_le_mul_of_nonneg_left (mul_prob_iUnion_blocks_le hi alg
        (expFamilyBandit 𝔪 fun k ↦ if k = i₁ then ϑ₀ else if k = i₂ then ϑ₀ - x else ϑ₀ - 4 * w₀)
        han hnT hn₁b (by positivity) haT) (ENNReal.toReal_nonneg (a := InformationTheory.klDiv
          (𝔪.expFamily id (ϑ₀ - x)) (𝔪.expFamily id ϑ₀)))
      have h5 := arm_two_cost_le_of_close h𝔪 hw₀ hvm hvp hJ hi alg hclT (y := ϑ₀) (z := ϑ₀ - x)
        (by linarith) (by linarith) (by linarith) (by linarith)
      have h6 := hgh x hx
      rw [mul_add] at h4
      have h8 := h4.trans (add_le_add h5 h6)
      set p := (trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 fun k ↦
        if k = i₁ then ϑ₀ else if k = i₂ then ϑ₀ - x else ϑ₀ - 4 * w₀))).real F
      set I := (InformationTheory.klDiv (𝔪.expFamily id (ϑ₀ - x)) (𝔪.expFamily id ϑ₀)).toReal
      have hIp : 0 ≤ I * p := mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg
      have h9 : I * p * (16 * Real.exp 4 * L ^ 4 / (vm * w₀ ^ 2) + 1) ≤ 1 := by
        refine le_of_mul_le_mul_right ?_ (by linarith : 0 < 2 * (L + k))
        have h10 := mul_le_mul_of_nonneg_left hE2 hIp
        linarith
      calc I * (⌊16 * Real.exp 4 * L ^ 4 / (vm * w₀ ^ 2)⌋₊ + 1) * p
          = I * p * (⌊16 * Real.exp 4 * L ^ 4 / (vm * w₀ ^ 2)⌋₊ + 1) := by ring
        _ ≤ I * p * (16 * Real.exp 4 * L ^ 4 / (vm * w₀ ^ 2) + 1) := by
          gcongr; exact Nat.floor_le hn₂0
        _ ≤ 1 := h9)
  -- the contradiction
  refine absurd (h3.trans (add_le_add_left (by linarith : B T ≤ L) _))
    (not_le.2 (hE3.trans_le ?_))
  rw [hTexp]
  refine mul_le_mul_of_nonneg_left (min_le_min_right _ ?_) (by positivity)
  have h4 := hB T hTT le_rfl
  rw [hLT, div_le_iff₀ hT0] at h4
  have hs1 : 1 ≤ √L := Real.one_le_sqrt.2 (by linarith)
  have h5 : Real.exp (-(B T - 9 * Real.log L) - 1) = Real.exp (-(B T)) * L ^ 9 * Real.exp (-1) := by
    rw [show -(B T - 9 * Real.log L) - 1 = -(B T) + (9 : ℕ) * Real.log L + -1 by push_cast; ring,
      Real.exp_add, Real.exp_add, Real.exp_natCast_mul, Real.exp_log hL0]
  rw [h5]
  calc q * Real.exp (-1) * L ^ 9 = q * 1 * 1 * (L ^ 9 * Real.exp (-1)) := by ring
    _ ≤ q * √L * Real.log L * (L ^ 9 * Real.exp (-1)) := by gcongr
    _ ≤ Real.exp (-(B T)) * T * (L ^ 9 * Real.exp (-1)) := by gcongr
    _ = _ := by ring

end Segment

end Incognita.P009
