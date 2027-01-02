/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.ExplorationRun
public import Incognita.P021.DivergenceMoment

/-! # P021: the best arm is rarely underestimated

The proof of lem:best of [INC-P021] (paper `P021-price-of-unknown-drift`), on the stack model.

## Main statements

* `empiricalLaw_stackHist`, `sourceCount_mul_dInf`: in the stack model, the empirical laws that the
  index reads are those of the first values of the stacks.
* `measurePreserving_arm_stacks`: the target stack and the source stacks of one arm are independent.
* `best_arm_index` (lem:best). The expected number of rounds is bounded without the series of the
  paper: the number `n` of these rounds is at most `T` and at most `e^{W/(1-b)}`, so
  `n = n^b n^{1-b} ≤ T^b e^W`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Bandits Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal

namespace Incognita.P021

/-! ### The empirical laws of a run -/

section Stacks

variable {α : Type*}

/-- In the stack model, a sum over the pulls of an arm is a sum over the first values of its
stack. -/
lemma sum_filter_stackHist [DecidableEq α] {E : Type*} [AddCommMonoid E]
    (f : (n : ℕ) → (Fin n → α × ℝ) → α) (X : α → ℕ → ℝ) (a : α) (g : ℝ → E) : ∀ n,
      ∑ i with (stackHist f X n i).1 = a, g (stackHist f X n i).2 =
        ∑ l ∈ Finset.range (onlineCount a (stackHist f X n)), g (X a l)
  | 0 => by simp [onlineCount]
  | n + 1 => by
    have ih := sum_filter_stackHist f X a g n
    rw [Finset.sum_filter] at ih ⊢
    rw [P018.onlineCount_stackHist_succ, Fin.sum_univ_castSucc]
    simp only [stackHist_succ, Fin.snoc_castSucc, Fin.snoc_last, ih]
    by_cases h : f n (stackHist f X n) = a
    · simp [h, Finset.sum_range_succ]
    · simp [h]

/-- In the stack model, the empirical law of the rewards of an arm is that of the first values of
its stack, as many as its pulls. -/
lemma empiricalLaw_stackHist [DecidableEq α] (f : (n : ℕ) → (Fin n → α × ℝ) → α) (X : α → ℕ → ℝ)
    (a : α) {n : ℕ} (h : onlineCount a (stackHist f X n) ≠ 0) :
    LMLExplore.empiricalLaw Finset.univ (fun i ↦ (stackHist f X n i).1)
      (fun i ↦ (stackHist f X n i).2) a =
        (onlineCount a (stackHist f X n) : ℝ≥0∞)⁻¹ •
          ∑ l ∈ Finset.range (onlineCount a (stackHist f X n)), Measure.dirac (X a l) := by
  have hc : (Finset.univ.filter fun i ↦ (stackHist f X n i).1 = a).card =
      onlineCount a (stackHist f X n) := by
    unfold onlineCount
    congr
  rw [LMLExplore.empiricalLaw_eq_smul_sum (by rwa [hc]), hc,
    sum_filter_stackHist f X a Measure.dirac]

/-- The source term of the index reads the first values of the source stack. -/
lemma sourceCount_mul_dInf (N : SourceSpace α → α → ℕ) (ω : SourceSpace α) (k : α) (s : ℝ) :
    (sourceCount k (sourceData N ω) : ℝ≥0∞) * dInf unitLaws (LMLExplore.empiricalLaw
      (Finset.range (sourceCount k (sourceData N ω))) (fun _ ↦ ()) ((sourceData N ω).2 k) ()) s =
        (N ω k : ℝ≥0∞) * dInf unitLaws
          ((N ω k : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range (N ω k), Measure.dirac (ω.2 k l)) s := by
  change (N ω k : ℝ≥0∞) * dInf unitLaws (LMLExplore.empiricalLaw (Finset.range (N ω k))
    (fun _ ↦ ()) (fun l ↦ if l < N ω k then ω.2 k l else 0) ()) s = _
  rcases eq_or_ne (N ω k) 0 with h | h
  · simp [h]
  · rw [LMLExplore.empiricalLaw_eq_smul_sum (by simpa using h)]
    simp only [Finset.filter_true, Finset.card_range]
    congr 3
    exact Finset.sum_congr rfl fun l hl ↦ by rw [ite_eq_left (Finset.mem_range.1 hl)]

end Stacks

/-! ### The stacks of one arm -/

/-- In the stack model, the target stack of an arm `j` and its source stacks are independent, with
the laws of the instance. -/
lemma measurePreserving_arm_stacks {α σ : Type*} [MeasurableSpace α] [MeasurableSpace σ]
    [Countable σ] {𝒱 : Type*} [MeasurableSpace 𝒱] (Q : Measure 𝒱) [IsProbabilityMeasure Q]
    (ν : Kernel α ℝ) [IsMarkovKernel ν] (ν' : Kernel (α × σ) ℝ) [IsMarkovKernel ν'] (j : α) :
    MeasurePreserving (fun ω : SourceSpace (α × σ) × 𝒱 × (α → ℕ → ℝ) ↦
      (ω.2.2 j, fun i ↦ ω.1.2 (j, i))) (priorStackMeasure (sourceMeasure ν') Q ν)
      ((Measure.infinitePi fun _ : ℕ ↦ ν j).prod
        (Measure.infinitePi fun i : σ ↦ Measure.infinitePi fun _ : ℕ ↦ ν' (j, i))) := by
  have h1 : MeasurePreserving (fun x : α × σ → ℕ → ℝ ↦ fun i ↦ x (j, i))
      (Measure.infinitePi fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν' k)
      (Measure.infinitePi fun i : σ ↦ Measure.infinitePi fun _ : ℕ ↦ ν' (j, i)) := by
    have h := (iIndepFun_infinitePi (P := fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν' k)
      (X := fun _ x ↦ x) fun _ ↦ measurable_id).precomp (Prod.mk_right_injective j)
    refine ⟨by fun_prop, ?_⟩
    rw [h.map_fun_eq_infinitePi_map fun i ↦ by fun_prop]
    congr 1
    funext i
    exact (measurePreserving_eval_infinitePi _ (j, i)).map_eq
  have h2 := h1.comp (measurePreserving_snd
    (μ := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)))
  have h3 := (measurePreserving_eval_infinitePi
    (fun k ↦ Measure.infinitePi fun _ : ℕ ↦ ν k) j).comp (measurePreserving_snd (μ := Q))
  exact Measure.measurePreserving_swap.comp (h2.prod h3)

/-! ### The inclusion -/

/-- [INC-P021, proof of Lemma `lem:best`, Steps 1 and 2] **The true source means, shifted by `ε`,
explain the source data with the true drift.** If the index of a best arm `j` is below `μ⋆ - ε`,
then `log t` is below the evidence of the stacks of `j` plus `β_j(δ_j) log t`. Here `V₀` and `V i`
bound the evidence of the target stack and of the source stacks for all the sample sizes. -/
lemma log_lt_of_robustIndex_lt {α σ : Type*} [MeasurableSpace α] [MeasurableSpace σ] [Fintype σ]
    {β : α → (σ → ℝ) → ℝ} (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ} {ν' : Kernel (α × σ) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α σ) {j : α} (hj : (ν j)[id] = bestMean ν) {ε : ℝ}
    (hε : 0 < ε) (hεμ : ε < bestMean ν) {𝒱 : Type*}
    (f : (n : ℕ) → Source (α × σ) × 𝒱 × (Fin n → α × ℝ) → α)
    (N : SourceSpace (α × σ) → α × σ → ℕ) (ω' : SourceSpace (α × σ)) (v : 𝒱) (X : α → ℕ → ℝ)
    {V₀ : ℝ≥0∞} {V : σ → ℝ≥0∞}
    (hV₀ : ∀ n : ℕ, 1 ≤ n → (n : ℝ≥0∞) * dInf unitLaws
      ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X j l)) (bestMean ν - ε) ≤ V₀)
    (hV : ∀ i, ∀ n : ℕ, 1 ≤ n → (n : ℝ≥0∞) * dInf unitLaws
      ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (ω'.2 (j, i) l))
        (max ((ν' (j, i))[id] - ε) 0) ≤ V i) {t : ℕ}
    (h : robustIndex β t (sourceData N ω', priorStackHist f t (sourceData N ω', v, X)) j <
      bestMean ν - ε) :
    ENNReal.ofReal (Real.log t) <
      V₀ + ∑ i, V i + ENNReal.ofReal (β j (meanDrift ν ν' j) * Real.log t) := by
  classical
  have hμ1 : bestMean ν < 1 := hνν'.2.2
  have hℓ := Real.log_natCast_nonneg t
  set μ := bestMean ν - ε with hμ
  have hμ0 : 0 < μ := sub_pos.2 hεμ
  -- the level `μ` does not satisfy the constraint of the index
  have h1 := lt_of_not_ge fun hle ↦ h.not_ge
    (le_csSup (show BddAbove _ from ⟨1, fun _ h ↦ h.1.2.le⟩) ⟨⟨hμ0.le, by linarith⟩, hle⟩)
  refine h1.trans_le ?_
  rw [add_assoc]
  refine add_le_add ?_ ?_
  · -- the target sample
    rw [priorStackHist]
    set H := stackHist (fun n h ↦ f n (sourceData N ω', v, h)) X t with hH
    rcases eq_or_ne (onlineCount j H) 0 with h0 | h0
    · simp [h0]
    · refine le_trans (le_of_eq ?_) (hV₀ _ (Nat.one_le_iff_ne_zero.2 h0))
      congr 2
      convert empiricalLaw_stackHist (fun n h ↦ f n (sourceData N ω', v, h)) X j h0
  · -- the explanation of the source samples
    set s : σ → ℝ := fun i ↦ min (max ((ν' (j, i))[id] - ε) 0) μ with hs
    have hsmem : s ∈ Set.Icc (0 : σ → ℝ) fun _ ↦ μ :=
      ⟨fun i ↦ le_min (le_max_right _ _) hμ0.le, fun i ↦ min_le_right _ _⟩
    refine (iInf₂_le s hsmem).trans (add_le_add (Finset.sum_le_sum fun i _ ↦ ?_)
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hβ.monotoneOn j
        (sub_mem_Icc_of_mem_Icc (by linarith) hsmem)
        (meanDrift_mem_Icc hνν'.1 hνν'.2.1 j) fun i ↦ ?_) hℓ)))
    · refine (sourceCount_mul_dInf N ω' (j, i) (s i)).le.trans ?_
      rcases eq_or_ne (N ω' (j, i)) 0 with h0 | h0
      · simp [h0]
      · exact (mul_le_mul_right (BatchedBandits.dInf_mono _ _ (min_le_left _ _)) _).trans
          (hV i _ (Nat.one_le_iff_ne_zero.2 h0))
    · simp only [hs, meanDrift, hj]
      rcases min_cases (max ((ν' (j, i))[id] - ε) 0) μ with h2 | h2 <;>
      rcases max_cases ((ν' (j, i))[id] - ε) 0 with h3 | h3 <;>
      rcases max_cases (bestMean ν - (ν' (j, i))[id]) 0 with h4 | h4 <;>
      linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-! ### The exponential moment -/

/-- [INC-P021, proof of Lemma `lem:best`, Step 3] The exponential moment of a sum of functions of
independent variables is at most the product of the moments. The sum is read in `ℝ`, where an
infinite value is `0`. -/
lemma lintegral_exp_toReal_add_sum_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {M : ℕ}
    {P₀ : Measure A} {P : Fin M → Measure B}
    [∀ i, IsProbabilityMeasure (P i)] {V₀ : A → ℝ≥0∞} (hV₀ : Measurable V₀)
    {V : Fin M → B → ℝ≥0∞} (hV : ∀ i, Measurable (V i)) {c : ℝ} (hc : 0 ≤ c) {D : ℝ≥0∞}
    (h₀ : ∫⁻ x, EReal.exp ((c : EReal) * (V₀ x : EReal)) ∂P₀ ≤ D)
    (h : ∀ i, ∫⁻ x, EReal.exp ((c : EReal) * (V i x : EReal)) ∂(P i) ≤ D) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (c * (V₀ y.1 + ∑ i, V i (y.2 i)).toReal))
      ∂(P₀.prod (Measure.infinitePi P)) ≤ D ^ (M + 1) := by
  let e : ℝ≥0∞ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (c * x.toReal))
  have he : Measurable e := by fun_prop
  have hle : ∀ x : ℝ≥0∞, e x ≤ EReal.exp ((c : EReal) * (x : EReal)) := fun x ↦ by
    rcases eq_or_ne x ∞ with rfl | hx
    · simp only [e, ENNReal.toReal_top, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
      rw [← EReal.exp_zero]
      exact EReal.exp_monotone (mul_nonneg (by exact_mod_cast hc) (by simp))
    · lift x to NNReal using hx
      change ENNReal.ofReal (Real.exp (c * (x : ℝ))) ≤ _
      rw [← EReal.exp_coe, EReal.coe_mul]
      exact le_of_eq rfl
  have hsum : ∀ (x : ℝ≥0∞) (z : Fin M → ℝ≥0∞), e (x + ∑ i, z i) ≤ e x * ∏ i, e (z i) :=
    fun x z ↦ by
      have h1 : (x + ∑ i, z i).toReal ≤ x.toReal + ∑ i, (z i).toReal :=
        ENNReal.toReal_add_le.trans (add_le_add le_rfl (Finset.le_sum_of_subadditive
          ENNReal.toReal ENNReal.toReal_zero.le (fun _ _ ↦ ENNReal.toReal_add_le) _ _))
      simp only [e]
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum,
        ← mul_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h1 hc))
  calc _ ≤ ∫⁻ y, e (V₀ y.1) * ∏ i, e (V i (y.2 i)) ∂(P₀.prod (Measure.infinitePi P)) :=
        lintegral_mono fun y ↦ hsum _ _
    _ = (∫⁻ x, e (V₀ x) ∂P₀) * ∏ i, ∫⁻ x, e (V i x) ∂(P i) := by
        rw [lintegral_prod_mul (f := fun x ↦ e (V₀ x))
            (g := fun z : Fin M → B ↦ ∏ i, e (V i (z i)))
          (by fun_prop) (Finset.measurable_prod _ fun i _ ↦ by fun_prop).aemeasurable,
          lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
            (fun i (z : Fin M → B) ↦ e (V i (z i)))
            (iIndepFun_infinitePi (X := fun i x ↦ e (V i x)) fun i ↦ he.comp (hV i))
            fun i ↦ by fun_prop]
        congr 1
        exact Finset.prod_congr rfl fun i _ ↦
          (measurePreserving_eval_infinitePi P i).lintegral_comp (he.comp (hV i))
    _ ≤ D * ∏ _i : Fin M, D := mul_le_mul' ((lintegral_mono fun x ↦ hle _).trans h₀)
        (Finset.prod_le_prod fun i _ ↦ (lintegral_mono fun x ↦ hle _).trans (h i))
    _ = D ^ (M + 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ, mul_comm]

/-- A variable with a finite exponential moment is almost surely finite. -/
lemma ae_lt_top_of_lintegral_exp {A : Type*} [MeasurableSpace A] {P : Measure A} {V : A → ℝ≥0∞}
    (hV : Measurable V) {c : ℝ} (hc : 0 < c)
    (h : ∫⁻ x, EReal.exp ((c : EReal) * (V x : EReal)) ∂P ≠ ∞) : ∀ᵐ x ∂P, V x < ∞ := by
  have hm : Measurable fun x ↦ EReal.exp ((c : EReal) * (V x : EReal)) :=
    EReal.measurable_exp.comp (measurable_const.mul hV.coe_ereal_ennreal)
  filter_upwards [ae_lt_top hm h] with x hx
  refine lt_top_iff_ne_top.2 fun h0 ↦ hx.ne ?_
  rw [h0, EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos hc, EReal.exp_top]

/-! ### The number of rounds -/

/-- At most `e^x` integers `t ≥ 1` have `log t < x`. -/
lemma card_filter_le_exp {K T : ℕ} (hK : 1 ≤ K) {p : ℕ → Prop} [DecidablePred p] {x : ℝ}
    (h : ∀ t, K ≤ t → p t → Real.log t < x) :
    (((Finset.Ico K T).filter p).card : ℝ) ≤ Real.exp x := by
  have h1 : (Finset.Ico K T).filter p ⊆ Finset.Ico 1 (⌊Real.exp x⌋₊ + 1) := fun t ht ↦ by
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
    have hKt := (Finset.mem_Ico.1 ht1).1
    have ht0 : (0 : ℝ) < t := by exact_mod_cast hK.trans hKt
    exact Finset.mem_Ico.2 ⟨hK.trans hKt, Nat.lt_succ_of_le (Nat.le_floor
      ((Real.log_le_iff_le_exp ht0).1 (h t hKt ht2).le))⟩
  have h2 := Finset.card_le_card h1
  rw [Nat.card_Ico, Nat.add_sub_cancel] at h2
  exact (Nat.cast_le.2 h2).trans (Nat.floor_le (Real.exp_pos x).le)

/-- A number `n ≤ T` with `n ≤ e^{w/(1-b)}` is at most `T^b e^w`. -/
lemma natCast_le_rpow_mul_exp {n T : ℕ} (hT : n ≤ T) {b w : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (h : (n : ℝ) ≤ Real.exp (w / (1 - b))) : (n : ℝ) ≤ (T : ℝ) ^ b * Real.exp w := by
  have h1b : 0 < 1 - b := sub_pos.2 hb1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero]; positivity
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    calc (n : ℝ) = (n : ℝ) ^ b * (n : ℝ) ^ (1 - b) := by
          rw [← Real.rpow_add hn0, add_sub_cancel, Real.rpow_one]
      _ ≤ (T : ℝ) ^ b * Real.exp (w / (1 - b)) ^ (1 - b) :=
          mul_le_mul (Real.rpow_le_rpow hn0.le (by exact_mod_cast hT) hb0)
            (Real.rpow_le_rpow hn0.le h h1b.le) (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_mul, div_mul_cancel₀ _ h1b.ne']

/-! ### The theorem -/

/-- [INC-P021, Lemma `lem:best`] **The best arm**: the index of a best arm `j` is below `μ⋆ - ε` at
the round `t` only if `W > (1 - b) log t`, where `W` depends on the stacks of `j` only and has an
exponential moment of order `1 + ρ_ε/2`; so this happens at most `e^{W/(1-b)}` times, and `O(T^b)`
times in expectation. The measurability of the singletons of `α`, an hypothesis of the frozen
statement, is not used. -/
@[nolint unusedArguments]
theorem best_arm_index {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) {M : ℕ} (_hM : 1 ≤ M) {β : α → (Fin M → ℝ) → ℝ}
    (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ} {ν' : Kernel (α × Fin M) ℝ}
    (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {j : α} (hj : (ν j)[id] = bestMean ν) {b : ℝ}
    (hb : b = β j (meanDrift ν ν' j)) (hb1 : b < 1) {ε r C : ℝ}
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hεμ : ε < bestMean ν)
    (hr : r = ε ^ 2 / Real.log (1 / ε)) (hC : C = 1 + (ε ^ 2)⁻¹ * (1 + 2 / r)) :
    ∃ W : (ℕ → ℝ) × (Fin M → ℕ → ℝ) → ℝ, Measurable W ∧ (∀ y, 0 ≤ W y) ∧
      ∫⁻ y, ENNReal.ofReal (Real.exp ((1 + r / 2) * W y))
          ∂((Measure.infinitePi fun _ : ℕ ↦ ν j).prod
            (Measure.infinitePi fun i : Fin M ↦ Measure.infinitePi fun _ : ℕ ↦ ν' (j, i))) ≤
        ENNReal.ofReal (C ^ (M + 1)) ∧
      ∀ {𝒱 : Type*} [MeasurableSpace 𝒱] (Q : Measure 𝒱) [IsProbabilityMeasure Q]
        (f : (n : ℕ) → Source (α × Fin M) × 𝒱 × (Fin n → α × ℝ) → α), (∀ n, Measurable (f n)) →
        IsRobustTransferRule β f →
        ∀ N : SourceSpace (α × Fin M) → α × Fin M → ℕ, Measurable N →
          let P := priorStackMeasure (sourceMeasure ν') Q ν
          let U : SourceSpace (α × Fin M) × 𝒱 × (α → ℕ → ℝ) → ℕ → ℝ := fun ω t ↦
            robustIndex β t
              (sourceData N ω.1, priorStackHist f t (sourceData N ω.1, ω.2.1, ω.2.2)) j
          let w : SourceSpace (α × Fin M) × 𝒱 × (α → ℕ → ℝ) → ℝ := fun ω ↦
            W (ω.2.2 j, fun i ↦ ω.1.2 (j, i))
          (∀ᵐ ω ∂P, ∀ t : ℕ, Fintype.card α ≤ t → U ω t < bestMean ν - ε →
            (1 - b) * Real.log t < w ω) ∧
          (∀ᵐ ω ∂P, ∀ T : ℕ,
            (((Finset.Ico (Fintype.card α) T).filter fun t ↦ U ω t < bestMean ν - ε).card : ℝ) ≤
              Real.exp (w ω / (1 - b))) ∧
          ∀ T : ℕ, ∫⁻ ω,
            (((Finset.Ico (Fintype.card α) T).filter fun t ↦ U ω t < bestMean ν - ε).card : ℝ≥0∞)
              ∂P ≤ ENNReal.ofReal (2 * C ^ (M + 1) / (r * (1 - b)) * (T : ℝ) ^ b) := by
  have h1b : 0 < 1 - b := sub_pos.2 hb1
  have hν := hνν'.1
  have hν' := hνν'.2.1
  have hμ1 : bestMean ν < 1 := hνν'.2.2
  have := hν.1
  have := hν'.1
  have hb0 : 0 ≤ b := hb ▸ (hβ.mem_Icc j _ (meanDrift_mem_Icc hν hν' j)).1
  have hε0 := hε.1
  -- the constants
  have hε2 : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith [hε.2]
  have hL : 1 / 2 < Real.log (1 / ε) :=
    (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 < Real.log 2).trans_le
      (Real.log_le_log two_pos hε2)
  have hr0 : 0 < r := by rw [hr]; exact div_pos (by positivity) (by linarith)
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (by linarith)]
    nlinarith [hε.2]
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hc0 : 0 < 1 + r / 2 := by linarith
  -- the evidence of a stack against a level
  let E : ℝ → (ℕ → ℝ) → ℝ≥0∞ := fun s y ↦ ⨆ n : ℕ, ⨆ _ : 1 ≤ n, (n : ℝ≥0∞) * dInf unitLaws
    ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (y l)) s
  have hE : ∀ {s : ℝ}, s < 1 → Measurable (E s) := fun hs ↦ measurable_iSup_dInf_empirical hs
  have hleE : ∀ (s : ℝ) (y : ℕ → ℝ) (n : ℕ), 1 ≤ n → (n : ℝ≥0∞) * dInf unitLaws
      ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (y l)) s ≤ E s y :=
    fun s y n hn ↦ le_iSup₂ (f := fun (n : ℕ) (_ : 1 ≤ n) ↦ (n : ℝ≥0∞) * dInf unitLaws
      ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (y l)) s) n hn
  have hmom : ∀ {P : Measure ℝ}, P ∈ unitLaws → ∫⁻ y, EReal.exp (((1 + r / 2 : ℝ) : EReal) *
      (E (max (P[id] - ε) 0) y : EReal)) ∂(Measure.infinitePi fun _ : ℕ ↦ P) ≤
        ENNReal.ofReal C := fun {P} hP ↦ by
    have := hP.1
    exact divergence_moment hP (fun n ↦ (measurePreserving_eval_infinitePi (fun _ ↦ P) n).hasLaw)
      (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id) hε hr hC
  have hPj : ν j ∈ unitLaws := ⟨inferInstance, hν.2 j⟩
  have hPi : ∀ i, ν' (j, i) ∈ unitLaws := fun i ↦ ⟨inferInstance, hν'.2 (j, i)⟩
  have hlev : ∀ {P : Measure ℝ}, P ∈ unitLaws → max (P[id] - ε) 0 < 1 := fun hP ↦
    max_lt (by linarith [(BatchedBandits.integral_id_mem_Icc_of_mem_unitLaws hP).2]) one_pos
  have hx : bestMean ν - ε = max ((ν j)[id] - ε) 0 := by
    rw [hj, max_eq_left (sub_nonneg.2 hεμ.le)]
  let V : (ℕ → ℝ) × (Fin M → ℕ → ℝ) → ℝ≥0∞ := fun y ↦
    E (max ((ν j)[id] - ε) 0) y.1 + ∑ i, E (max ((ν' (j, i))[id] - ε) 0) (y.2 i)
  have hVm : Measurable V := ((hE (hlev hPj)).comp measurable_fst).add
    (Finset.measurable_sum _ fun i _ ↦ (hE (hlev (hPi i))).comp (by fun_prop))
  have hmoment : ∫⁻ y, ENNReal.ofReal (Real.exp ((1 + r / 2) * (V y).toReal))
      ∂((Measure.infinitePi fun _ : ℕ ↦ ν j).prod
        (Measure.infinitePi fun i : Fin M ↦ Measure.infinitePi fun _ : ℕ ↦ ν' (j, i))) ≤
      ENNReal.ofReal (C ^ (M + 1)) := by
    rw [ENNReal.ofReal_pow hC0]
    exact lintegral_exp_toReal_add_sum_le (hE (hlev hPj)) (fun i ↦ hE (hlev (hPi i))) hc0.le
      (hmom hPj) fun i ↦ hmom (hPi i)
  refine ⟨fun y ↦ (V y).toReal, hVm.ennreal_toReal, fun _ ↦ ENNReal.toReal_nonneg, hmoment, ?_⟩
  intro 𝒱 _ Q _ f _ _ N _ P U w
  have hmp := measurePreserving_arm_stacks Q ν ν' j
  -- the evidence is finite, almost surely
  have hfin : ∀ᵐ ω ∂P, V (ω.2.2 j, fun i ↦ ω.1.2 (j, i)) < ∞ := by
    refine hmp.quasiMeasurePreserving.ae (p := fun y ↦ V y < ∞) ?_
    have h0 := Measure.quasiMeasurePreserving_fst (ν := Measure.infinitePi fun i : Fin M ↦
      Measure.infinitePi fun _ : ℕ ↦ ν' (j, i)) |>.ae
        (ae_lt_top_of_lintegral_exp (hE (hlev hPj)) hc0
          ((hmom hPj).trans_lt ENNReal.ofReal_lt_top).ne)
    have h1 : ∀ i, ∀ᵐ y ∂((Measure.infinitePi fun _ : ℕ ↦ ν j).prod (Measure.infinitePi
        fun i : Fin M ↦ Measure.infinitePi fun _ : ℕ ↦ ν' (j, i))),
          E (max ((ν' (j, i))[id] - ε) 0) (y.2 i) < ∞ := fun i ↦
      Measure.quasiMeasurePreserving_snd.ae ((measurePreserving_eval_infinitePi
        (fun i : Fin M ↦ Measure.infinitePi fun _ : ℕ ↦ ν' (j, i)) i).quasiMeasurePreserving.ae
          (ae_lt_top_of_lintegral_exp (hE (hlev (hPi i))) hc0
            ((hmom (hPi i)).trans_lt ENNReal.ofReal_lt_top).ne))
    filter_upwards [h0, ae_all_iff.2 h1] with y hy0 hy1
    exact ENNReal.add_lt_top.2 ⟨hy0, ENNReal.sum_lt_top.2 fun i _ ↦ hy1 i⟩
  -- the inclusion
  have hincl : ∀ᵐ ω ∂P, ∀ t : ℕ, Fintype.card α ≤ t → U ω t < bestMean ν - ε →
      (1 - b) * Real.log t < w ω := by
    filter_upwards [hfin] with ω hω t _ hU
    have h1 := log_lt_of_robustIndex_lt hβ hνν' hj hε0 hεμ f N ω.1 ω.2.1 ω.2.2
      (fun n hn ↦ by rw [hx]; exact hleE _ (ω.2.2 j) n hn) (fun i ↦ hleE _ (ω.1.2 (j, i))) hU
    have hℓ := Real.log_natCast_nonneg t
    change _ < V (ω.2.2 j, fun i ↦ ω.1.2 (j, i)) + _ at h1
    rw [← hb, ← ENNReal.ofReal_toReal hω.ne, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
      (mul_nonneg hb0 hℓ)] at h1
    have h2 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hℓ).1 h1
    change _ < (V (ω.2.2 j, fun i ↦ ω.1.2 (j, i))).toReal
    linarith
  have hcount : ∀ᵐ ω ∂P, ∀ T : ℕ,
      (((Finset.Ico (Fintype.card α) T).filter fun t ↦ U ω t < bestMean ν - ε).card : ℝ) ≤
        Real.exp (w ω / (1 - b)) := by
    filter_upwards [hincl] with ω hω T
    exact card_filter_le_exp (by omega) fun t ht hU ↦ by
      rw [lt_div_iff₀ h1b, mul_comm]
      exact hω t ht hU
  refine ⟨hincl, hcount, fun T ↦ ?_⟩
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal ((T : ℝ) ^ b) *
        ENNReal.ofReal (Real.exp ((1 + r / 2) * w ω)) ∂P := by
        refine lintegral_mono_ae (hcount.mono fun ω hω ↦ ?_)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ((natCast_le_rpow_mul_exp ?_ hb0 hb1 (hω T)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)))
        · exact (Finset.card_filter_le _ _).trans (by simp)
        · have hw : 0 ≤ w ω := ENNReal.toReal_nonneg
          nlinarith
    _ ≤ ENNReal.ofReal ((T : ℝ) ^ b) * ENNReal.ofReal (C ^ (M + 1)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul_right (le_trans (le_of_eq ?_) hmoment) _
        exact hmp.lintegral_comp
          (f := fun y ↦ ENNReal.ofReal (Real.exp ((1 + r / 2) * (V y).toReal)))
          (by have := hVm.ennreal_toReal; fun_prop)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [le_div_iff₀ (mul_pos hr0 h1b), mul_comm]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hC0 _)

end Incognita.P021
