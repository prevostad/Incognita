/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P010.OnlineTerm

/-! # P010, `lem:termC`: a suboptimal arm sampled enough is not overestimated

Proof of [INC-P010, Lemma `lem:termC`], in LML's canonical interaction as for `lem:termA`
(`Incognita.P010.OnlineTerm`): the law `Q^T_{π(s),ν}` is LML's law of the trajectory of a bandit
algorithm playing `π(s)`. As in the paper, the rounds counted by `E_sub` have distinct counts
`u = N_a(t) ∈ [ℓ, T)` (P007's `sum_filter_action_le`), at such a round the sum of the `u` rewards
of `a` exceeds `u μ_a + u Δ_a / 2`, and Hoeffding's inequality at a fixed count (P007's
`prob_exists_pullCount_eq_and_le_sumRewards_sub_le`) bounds its probability by
`e^{-u Δ_a² / 2} ≤ T^{-4}`; there are at most `T` values of `u`. The bound does not use the
learner.

## Main statements

* `measurable_subTerm`: `E_sub` is a measurable function of the online history.
* `subTerm_histPairs_le`: along an LML trajectory, `E_sub ≤ ∑_{u ∈ [ℓ, T)} 1(B_u)`.
* `Incognita.P010.sub_term`: the frozen statement `Incognita.Statements.P010.sub_term`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Learning Bandits Incognita.TransferBandits

open scoped ENNReal NNReal

namespace Incognita.P010

section Steps

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- `E_sub` is a measurable function of the online history. -/
lemma measurable_subTerm [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) (m : ℝ)
    (ℓ T : ℕ) : Measurable fun h : Fin T → α × ℝ ↦ (subTerm a m ℓ h : ℝ) := by
  classical
  refine measurable_from_nat.comp ?_
  have : subTerm (T := T) a m ℓ = fun h ↦ ∑ t : Fin T,
      if Fintype.card α ≤ (t : ℕ) ∧ (h t).1 = a ∧
        ℓ ≤ onlineCount a (Fin.take t t.isLt.le h) ∧
        m ≤ BatchedBandits.ucbIndex (pairsHist (Fin.take t t.isLt.le h)) a then 1 else 0 := by
    funext h
    rw [subTerm, card_filter]
  rw [this]
  refine Finset.measurable_sum _ fun t _ ↦ Measurable.ite ?_ measurable_const measurable_const
  simp only [Set.ofPred_and]
  refine (MeasurableSet.const _).inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · exact (by fun_prop : Measurable fun h : Fin T → α × ℝ ↦ (h t).1) (measurableSet_singleton a)
  · exact measurableSet_le measurable_const
      ((measurable_onlineCount a).comp (measurable_take _))
  · exact measurableSet_le measurable_const ((BatchedBandits.measurable_ucbIndex a).comp
      ((measurable_pairsHist t).comp (measurable_take _)))

/-- [INC-P010, proof of Lemma `lem:termC`, pointwise] Along an LML trajectory, with
`Δ = m - μ_a > 0`, `ℓ ≥ 1` and `8 log T ≤ ℓ Δ²`, `E_sub` is at most the number of counts
`u ∈ [ℓ, T)` such that, at some round at which `a` has `u` samples, their sum exceeds
`u μ_a + u Δ / 2`. -/
lemma subTerm_histPairs_le (a : α) {m μ : ℝ} (hΔ : μ < m) {ℓ T : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓT : 8 * Real.log T ≤ ℓ * (m - μ) ^ 2) (ω : ℕ → Round Unit α ℝ) :
    (subTerm a m ℓ (histPairs (IT.hist T ω)) : ℝ) ≤
      ∑ u ∈ Ico ℓ T, {ω | ∃ n, pullCount IT.action a n ω = u ∧
        u * (m - μ) / 2 ≤ sumRewards IT.action IT.feedback a n ω - u * μ}.indicator 1 ω := by
  classical
  set B : ℕ → Set (ℕ → Round Unit α ℝ) := fun u ↦ {ω | ∃ n, pullCount IT.action a n ω = u ∧
    u * (m - μ) / 2 ≤ sumRewards IT.action IT.feedback a n ω - u * μ} with hB
  have hind : ∀ u, 0 ≤ (B u).indicator (1 : (ℕ → Round Unit α ℝ) → ℝ) ω :=
    fun u ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  set f : ℕ → ℝ := fun u ↦ if ℓ ≤ u then (B u).indicator 1 ω else 0 with hf
  have hf0 : ∀ u, 0 ≤ f u := fun u ↦ by simp only [hf]; split_ifs; exacts [hind u, le_rfl]
  have key : ∀ (p : Prop) [Decidable p] (x : ℝ), 0 ≤ x → (p → 1 ≤ x) →
      (if p then (1 : ℝ) else 0) ≤ x := by
    intro p _ x h0 h1
    split_ifs with hp
    exacts [h1 hp, h0]
  rw [subTerm, card_filter]
  push_cast
  calc ∑ t : Fin T, (if Fintype.card α ≤ (t : ℕ) ∧ (histPairs (IT.hist T ω) t).1 = a ∧
        ℓ ≤ onlineCount a (Fin.take t t.isLt.le (histPairs (IT.hist T ω))) ∧
        m ≤ BatchedBandits.ucbIndex
          (pairsHist (Fin.take t t.isLt.le (histPairs (IT.hist T ω)))) a then (1 : ℝ) else 0)
      ≤ ∑ t : Fin T, (if IT.action t ω = a then f (pullCount IT.action a t ω) else 0) := by
        refine sum_le_sum fun t _ ↦ key _ _ ?_ fun h1 ↦ ?_
        · split_ifs
          exacts [hf0 _, le_rfl]
        obtain ⟨-, h2, hℓt, hmt⟩ := h1
        have h2' : IT.action t ω = a := h2
        simp only [h2', ↓reduceIte]
        rw [pairsHist_take_histPairs_hist] at hmt
        have hcount : onlineCount a (Fin.take t t.isLt.le (histPairs (IT.hist T ω))) =
            pullCount IT.action a t ω := onlineCount_histPairs_hist a t ω
        rw [hcount] at hℓt
        set u := pullCount IT.action a t ω with hu
        have hu0 : (1 : ℝ) ≤ u := by exact_mod_cast hℓ.trans hℓt
        rw [ucbIndex_history, max_eq_left hu0] at hmt
        have hmem : ω ∈ B u := by
          refine ⟨t, rfl, ?_⟩
          have hu' : (0 : ℝ) < u := by linarith
          have htu : (u : ℝ) ≤ t := by exact_mod_cast pullCount_le a (t : ℕ) ω
          have hlog : Real.log t ≤ Real.log T :=
            Real.log_le_log (by linarith) (by exact_mod_cast t.isLt.le)
          have hℓu : (ℓ : ℝ) ≤ u := by exact_mod_cast hℓt
          have hsqrt : √(2 * Real.log t / u) ≤ (m - μ) / 2 := by
            rw [Real.sqrt_le_iff]
            refine ⟨by linarith, ?_⟩
            rw [div_le_iff₀ hu']
            nlinarith [sq_nonneg (m - μ)]
          have hmean : empMean IT.action IT.feedback a t ω =
              sumRewards IT.action IT.feedback a t ω / u := rfl
          have h1 : m - (m - μ) / 2 ≤ sumRewards IT.action IT.feedback a t ω / u := by
            rw [← hmean]
            linarith
          rw [le_div_iff₀ hu'] at h1
          linarith
        simp only [hf, hℓt, ↓reduceIte, Set.indicator_of_mem hmem, Pi.one_apply, le_refl]
    _ = ∑ t ∈ (range T).filter (fun t ↦ IT.action t ω = a), f (pullCount IT.action a t ω) := by
        rw [Fin.sum_univ_eq_sum_range (fun t ↦ if IT.action t ω = a then
          f (pullCount IT.action a t ω) else 0), sum_filter]
    _ ≤ ∑ u ∈ range T, f u := P007.sum_filter_action_le a T hf0
    _ = ∑ u ∈ Ico ℓ T, (B u).indicator 1 ω := by
        rw [hf, ← sum_filter]
        congr 1
        ext u
        simp only [mem_filter, mem_range, mem_Ico]
        omega

/-- `e^{-u Δ² / 2} ≤ T^{-4}` when `u Δ² ≥ 8 log T` and `T ≥ 1`, written as in Hoeffding's bound:
`e^{-2 (u Δ / 2)² / u}`. -/
lemma exp_neg_le_inv_pow_four {Δ : ℝ} {u T : ℕ} (hu : u ≠ 0) (hT : 1 ≤ T)
    (huT : 8 * Real.log T ≤ u * Δ ^ 2) :
    Real.exp (-2 * (u * Δ / 2) ^ 2 / u) ≤ 1 / (T : ℝ) ^ 4 := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast Nat.pos_of_ne_zero hu
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have heq : -2 * (u * Δ / 2) ^ 2 / u = -(u * Δ ^ 2 / 2) := by
    field_simp
  rw [heq, one_div, ← Real.exp_log (pow_pos hT' 4), ← Real.exp_neg, Real.log_pow]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  linarith

end Steps

/-- [INC-P010, Lemma `lem:termC`] Let `K ≥ 2`, `L ∈ (0,1)^K`, `(ν, ν') ∈ 𝒫_L`, `a` a suboptimal
arm, `k⋆` an optimal arm and `T ≥ 3`, with `ℓ = ⌈8 log T / Δ_a²⌉`. For every source data `s`,
`E_{π(s),ν}[E_sub] ≤ T^{-3}`, where `π` is `BC-UCB`. The proof reads `Q^T_{π(s),ν}` as LML's law of
the trajectory of a bandit algorithm playing `π(s)` (instead of the paper's stack model, Lemma
`lem:stack`); it uses neither the learner, nor `K ≥ 2`, `L`, `ν'` and `k⋆`. -/
@[nolint unusedArguments]
theorem sub_term {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α)
    (e : Fin (Fintype.card α) ≃ α) {L : α → ℝ} (_hL : ∀ k, L k ∈ Set.Ioo (0 : ℝ) 1)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ meanBand L) {a k₀ : α}
    (ha : ∃ b, (ν a)[id] < (ν b)[id]) (_hk₀ : (ν k₀)[id] = bestMean ν) {T : ℕ} (hT : 3 ≤ T)
    (s : Source α) :
    ∫ h, (subTerm a (bestMean ν) ⌈8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2⌉₊ h : ℝ)
        ∂(onlineKernel (TransferAlgorithm.bcucb e L) ν T s) ≤ 1 / (T : ℝ) ^ 3 := by
  have hν := hνν'.1
  have : IsMarkovKernel ν := hν.1
  have hΔ0 : 0 < bestMean ν - (ν a)[id] := by
    obtain ⟨b, hb⟩ := ha
    have := P008.integral_id_le_bestMean ν b
    linarith
  set ℓ := ⌈8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2⌉₊ with hℓ
  have hT' : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hlogT : 0 < Real.log T := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hℓT : 8 * Real.log T ≤ ℓ * (bestMean ν - (ν a)[id]) ^ 2 := by
    have := Nat.le_ceil (8 * Real.log T / (bestMean ν - (ν a)[id]) ^ 2)
    rwa [div_le_iff₀ (by positivity)] at this
  obtain ⟨alg, halg⟩ := exists_algorithm_section (TransferAlgorithm.bcucb e L) s
  rw [integral_onlineKernel_eq_integral_trajMeasure halg (measurable_subTerm a _ ℓ T)]
  set P := trajMeasure alg (Environment.bandit ν) with hP
  set B : ℕ → Set (ℕ → Round Unit α ℝ) := fun u ↦ {ω | ∃ n, pullCount IT.action a n ω = u ∧
    u * (bestMean ν - (ν a)[id]) / 2 ≤
      sumRewards IT.action IT.feedback a n ω - u * (ν a)[id]} with hB
  have hBm : ∀ u, MeasurableSet (B u) := fun u ↦ by
    simp only [hB, Set.ofPred_exists]
    refine MeasurableSet.iUnion fun n ↦ ?_
    simp only [measurableSet_setOfPred]
    fun_prop
  have hintB : ∀ u, Integrable ((B u).indicator (1 : (ℕ → Round Unit α ℝ) → ℝ)) P :=
    fun u ↦ (integrable_const 1).indicator (hBm u)
  have hbound := subTerm_histPairs_le a (m := bestMean ν) (μ := (ν a)[id]) (by linarith) hℓ1
    hℓT (T := T)
  have hprob : ∀ u ∈ Ico ℓ T, P.real (B u) ≤ 1 / (T : ℝ) ^ 4 := by
    intro u hu
    have hu' : ℓ ≤ u := (mem_Ico.mp hu).1
    have h1 := P007.prob_exists_pullCount_eq_and_le_sumRewards_sub_le (alg := alg)
      (Relations.mem_unitBandits_iff_forall_mem_unitLaws.1 hν a) u
      (y := u * (bestMean ν - (ν a)[id]) / 2)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔ0.le) zero_le_two)
    have h2 : Real.exp (-2 * (u * (bestMean ν - (ν a)[id]) / 2) ^ 2 / u) ≤ 1 / (T : ℝ) ^ 4 :=
      exp_neg_le_inv_pow_four (by omega) (by omega)
        (hℓT.trans (by gcongr))
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans (ENNReal.ofReal_le_ofReal h2))
  calc ∫ ω, (subTerm a (bestMean ν) ℓ (histPairs (IT.hist T ω)) : ℝ) ∂P
      ≤ ∫ ω, ∑ u ∈ Ico ℓ T, (B u).indicator 1 ω ∂P :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
          (integrable_finsetSum _ fun u _ ↦ hintB u) (.of_forall hbound)
    _ = ∑ u ∈ Ico ℓ T, P.real (B u) := by
        rw [integral_finsetSum _ fun u _ ↦ hintB u]
        simp only [integral_indicator_one (hBm _)]
    _ ≤ ∑ u ∈ Ico ℓ T, 1 / (T : ℝ) ^ 4 := sum_le_sum hprob
    _ ≤ T * (1 / (T : ℝ) ^ 4) := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
        gcongr
        exact_mod_cast Nat.sub_le T ℓ
    _ = 1 / (T : ℝ) ^ 3 := by
        field_simp

end Incognita.P010
