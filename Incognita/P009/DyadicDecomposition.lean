/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P009.HkUpperKlucb

/-! # P009, `thm:anytime-upper`(ii), Step 1: decomposition by dyadic blocks of time

The decomposition (`eq:2a-kl-dec`) of the proof of [INC-P009, Theorem `thm:anytime-upper`(ii)]. The
index of `KL-UCB-R_𝒜` is non-decreasing in the round, so a pull of `a` at a round `t` of the block
`[2^j, 2^{j+1})` compares the index of `a` at the round `2^{j+1}` with that of the optimal arm at
the round `2^j`: two frozen indices per block.

* `dyadic_cases_of_index_le`: the cases of a pull, for any pair of indices monotone in the round;
* `klucbR_decomposition`: the bound on `E N_a(T) - 1`. The paper's minimum `m_j` of the index of the
  optimal arm is replaced by the two events `{m_j < θ⋆}` and `{m_j < w}` that its Step 3 uses, and
  the rounds before `2^{j₁}` are counted together, by `2^{j₁}` (Step 4f).
-/

@[expose] public section

open MeasureTheory Finset Learning Bandits Incognita.StochasticBandits

open ProbabilityTheory (IndepFun integrableExpSet IsMarkovKernel)

open scoped ENNReal

namespace Incognita.P009

/-- [INC-P009, proof of Theorem `thm:anytime-upper`(ii), Step 1] The cases of a pull at a round
`1 ≤ t < T`, for two indices `V` (of the arm pulled, at the count `s`) and `V'` (of the optimal arm,
at the count `n`) that are monotone in the round: the final index of the arm pulled is at least `γ`,
or `s < 2^{j₁}`, or in a block `j ≥ j₁` one of the two failures of the optimal arm occurs. -/
lemma dyadic_cases_of_index_le {V V' : ℕ → ℕ → ℝ} (hV : ∀ n, Monotone fun t ↦ V t n)
    (hV' : ∀ n, Monotone fun t ↦ V' t n) {t s n T : ℕ} (j₁ : ℕ) (γ w : ℝ) (ht : 1 ≤ t)
    (htT : t < T) (hst : s ≤ t) (hn : 1 ≤ n) (hnt : n ≤ t) (hle : V' t n ≤ V t s) :
    γ ≤ V (2 * T) s ∨ s < 2 ^ j₁ ∨ ∃ j ∈ Ico j₁ T,
      ((∃ m, 1 ≤ m ∧ m ≤ 2 ^ (j + 1) ∧ V' (2 ^ j) m < γ) ∧ w ≤ V (2 ^ (j + 1)) s) ∨
        ((∃ m, 1 ≤ m ∧ V' (2 ^ j) m < w) ∧ s < 2 ^ (j + 1)) := by
  rcases le_or_gt γ (V (2 * T) s) with h1 | h1
  · exact Or.inl h1
  rcases lt_or_ge t (2 ^ j₁) with h2 | h2
  · exact Or.inr (Or.inl (hst.trans_lt h2))
  have hj1 : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 (by omega)
  have hj2 : t < 2 ^ (Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self one_lt_two t
  set j := Nat.log 2 t
  have hj3 : 2 ^ (j + 1) ≤ 2 * T := by rw [pow_succ]; omega
  have hjm : j ∈ Ico j₁ T := mem_Ico.2 ⟨Nat.le_log_of_pow_le one_lt_two h2,
    (Nat.lt_two_pow_self).trans_le (hj1.trans htT.le)⟩
  have h3 : V' (2 ^ j) n ≤ V (2 ^ (j + 1)) s := (hV' n hj1).trans (hle.trans (hV s hj2.le))
  refine Or.inr (Or.inr ⟨j, hjm, ?_⟩)
  rcases le_or_gt w (V (2 ^ (j + 1)) s) with h4 | h4
  · exact Or.inl ⟨⟨n, hn, by omega, (h3.trans (hV s hj3)).trans_lt h1⟩, h4⟩
  · exact Or.inr ⟨⟨n, hn, h3.trans_lt h4⟩, by omega⟩

/-- **[INC-P009, proof of Theorem `thm:anytime-upper`(ii), (`eq:2a-kl-dec`) and
(`eq:2a-kl-split`)]** For `KL-UCB-R_𝒜`, two arms `a ≠ b`, reals `γ`, `w` and `j₁`: with
`U_k(t, n)` the index of the first `n` samples of `k` at the round `t`,
`E N_a(T) - 1 ≤ ∑_{s < T} P(U_a(2T, s) ≥ γ) + 2^{j₁} + ∑_{j₁ ≤ j < T} (P(F_j) ∑_{s < T}
P(U_a(2^{j+1}, s) ≥ w) + 2^{j+1} P(E_j))`, `F_j = {∃ m ≤ 2^{j+1}, U_b(2^j, m) < γ}` and
`E_j = {∃ m, U_b(2^j, m) < w}`. -/
lemma klucbR_decomposition {𝔪 : Measure ℝ} {a₁ a₂ : ℝ} (h₁₂ : a₁ < a₂)
    (hA : Set.Icc a₁ a₂ ⊆ interior (integrableExpSet id 𝔪)) {ϑ κ ℓmin : ℝ} (hϑ : 0 ≤ ϑ)
    (hℓmin : 0 < ℓmin) {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {alg : Algorithm Unit α ℝ}
    (halg : IsIndexPolicy alg (klIndex 𝔪 a₁ a₂ (raisedLevel (1 / 2) κ ℓmin ϑ))) (θ : α → ℝ)
    [IsMarkovKernel (expFamilyBandit 𝔪 θ)] {a b : α} (hab : a ≠ b) (γ w : ℝ) (j₁ T : ℕ) :
    let P := trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))
    let Q := P.prod (streamMeasure (expFamilyBandit 𝔪 θ))
    let U : α → ℕ → ℕ → (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ := fun k t n ω ↦
      glrIndex 𝔪 a₁ a₂ (raisedLevel (1 / 2) κ ℓmin ϑ t n) n
        ((∑ i ∈ range n, rewardByCount IT.action IT.feedback k (i + 1) ω) / n)
    ENNReal.ofReal (∫ ω, (pullCount IT.action a T ω : ℝ) ∂P - 1) ≤
      ∑ s ∈ Ico 1 T, Q {ω | γ ≤ U a (2 * T) s ω} + 2 ^ j₁ +
        ∑ j ∈ Ico j₁ T, (Q {ω | ∃ m, 1 ≤ m ∧ m ≤ 2 ^ (j + 1) ∧ U b (2 ^ j) m ω < γ} *
            ∑ s ∈ Ico 1 T, Q {ω | w ≤ U a (2 ^ (j + 1)) s ω} +
          2 ^ (j + 1) * Q {ω | ∃ m, 1 ≤ m ∧ U b (2 ^ j) m ω < w}) := by
  intro P Q U
  have : Nonempty α := ⟨a⟩
  have h := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit (expFamilyBandit 𝔪 θ))
  have hAm := h.measurable_action
  have hRm := h.measurable_feedback
  -- the index of a stack `x`
  let J : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun t n x ↦
    glrIndex 𝔪 a₁ a₂ (raisedLevel (1 / 2) κ ℓmin ϑ t n) n ((∑ i ∈ range n, x i) / n)
  have hJm : ∀ t n, Measurable (J t n) := fun t n ↦
    (monotone_glrIndex hA _ n).measurable.comp (by fun_prop)
  let S : α → (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℕ → ℝ :=
    fun k ω i ↦ rewardByCount IT.action IT.feedback k (i + 1) ω
  have hSm : ∀ k, Measurable (S k) := fun k ↦
    Measurable.of_eval fun i ↦ measurable_rewardByCount hAm hRm k (i + 1)
  have hind : IndepFun (S b) (S a) Q := by
    have hdisj : Disjoint {p : α × ℕ | p.1 = b} {p : α × ℕ | p.1 = a} :=
      Set.disjoint_left.2 fun p hp hp' ↦ hab (hp'.symm.trans hp)
    have h1 := (iIndepFun_rewardByCount_add_one h).indepFun_set _ _ hdisj fun p ↦
      measurable_rewardByCount hAm hRm p.1 (p.2 + 1)
    let φ : ∀ k : α, ({p : α × ℕ | p.1 = k} → ℝ) → ℕ → ℝ := fun k y i ↦ y ⟨(k, i), rfl⟩
    exact h1.comp (φ := φ b) (ψ := φ a) (by fun_prop) (by fun_prop)
  -- the index is monotone in the round
  have hUmono : ∀ k n ω, Monotone fun t ↦ U k t n ω := fun k n ω t t' htt' ↦ by
    have h0 : 0 ≤ anytimeLevel (1 / 2) κ ℓmin t := hℓmin.le.trans (le_max_left _ _)
    exact glrIndex_mono_level h₁₂.le (add_nonneg h0 (mul_nonneg hϑ Real.posLog_nonneg))
      (add_mul_posLog_div_le hϑ h0 (monotone_anytimeLevel (by norm_num) htt')
        (Nat.cast_nonneg n)) n _
  -- the events
  let F : ℕ → Set (ℕ → ℝ) := fun j ↦ {x | ∃ m, 1 ≤ m ∧ m ≤ 2 ^ (j + 1) ∧ J (2 ^ j) m x < γ}
  let H : ℕ → ℕ → Set (ℕ → ℝ) := fun j s ↦ {x | w ≤ J (2 ^ (j + 1)) s x}
  let E : ℕ → Set (ℕ → ℝ) := fun j ↦ {x | ∃ m, 1 ≤ m ∧ J (2 ^ j) m x < w}
  have hFm : ∀ j, MeasurableSet (F j) := fun j ↦ by
    have : F j = ⋃ m : ℕ, {x | 1 ≤ m ∧ m ≤ 2 ^ (j + 1) ∧ J (2 ^ j) m x < γ} := by
      ext x; simp [F]
    rw [this]
    exact MeasurableSet.iUnion fun m ↦ (MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter (measurableSet_lt (hJm _ m) measurable_const))
  have hEm : ∀ j, MeasurableSet (E j) := fun j ↦ by
    have : E j = ⋃ m : ℕ, {x | 1 ≤ m ∧ J (2 ^ j) m x < w} := by
      ext x; simp [E]
    rw [this]
    exact MeasurableSet.iUnion fun m ↦ (MeasurableSet.const _).inter
      (measurableSet_lt (hJm _ m) measurable_const)
  have hHm : ∀ j s, MeasurableSet (H j s) := fun j s ↦
    measurableSet_le measurable_const (hJm _ s)
  let G : ℕ → Set ((ℕ → Round Unit α ℝ) × (ℕ → α → ℝ)) := fun s ↦ {ω | γ ≤ U a (2 * T) s ω}
  have hGm : ∀ s, MeasurableSet (G s) := fun s ↦
    measurableSet_le measurable_const ((hJm _ s).comp (hSm a))
  let B : ℕ → Set ((ℕ → Round Unit α ℝ) × (ℕ → α → ℝ)) := fun s ↦
    (G s ∪ (Set.univ ∩ {_ω | s < 2 ^ j₁})) ∪ ⋃ j ∈ Ico j₁ T,
      ((S b ⁻¹' F j ∩ S a ⁻¹' H j s) ∪ (S b ⁻¹' E j ∩ {_ω | s < 2 ^ (j + 1)}))
  have hBm : ∀ s, MeasurableSet (B s) := fun s ↦
    ((hGm s).union (MeasurableSet.univ.inter (MeasurableSet.const _))).union
      (Finset.measurableSet_biUnion _ fun j _ ↦
        ((hSm b (hFm j)).inter (hSm a (hHm j s))).union
          ((hSm b (hEm j)).inter (MeasurableSet.const _)))
  -- the pulls of `a`, counted along the run
  have hae : ∀ᵐ ω ∂Q, (pullCount IT.action a T ω.1 : ℝ) ≤
      1 + ∑ s ∈ Ico 1 T, (B s).indicator 1 ω := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P)
      (ν := streamMeasure (expFamilyBandit 𝔪 θ))).ae (ae_index_le_action_of_isIndexPolicy halg
        (measurable_klIndex hA _) (Environment.bandit (expFamilyBandit 𝔪 θ)))] with ω hω
    have hmean : ∀ k t, (∑ i ∈ range (pullCount IT.action k t ω.1),
        rewardByCount IT.action IT.feedback k (i + 1) ω) / (pullCount IT.action k t ω.1 : ℝ) =
          empMean IT.action IT.feedback k t ω.1 := by
      intro k t
      rw [empMean, ← sum_rewardByCount_eq_sumRewards (A := IT.action) (R := IT.feedback) k t ω,
        ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp [add_comm]
    have key := Incognita.P006.pullCount_le_add_sum_indicator_of_forall
      (A := fun n (ω' : (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ)) ↦ IT.action n ω'.1) (ω := ω) (a := a)
      (T := T) (u := 1) (fun _ ↦ ∅) B fun t ht hAt hs ↦ Or.inr <| by
        replace hs : 1 ≤ pullCount IT.action a t ω.1 := hs
        change ω ∈ B (pullCount IT.action a t ω.1)
        have hle := hω t b
        rw [hAt, klIndex_history_of_ne_zero (b := a) (by omega)] at hle
        have hb : pullCount IT.action b t ω.1 ≠ 0 := by
          intro h0
          rw [pullCount_eq_pullCount' (O := IT.obs) (R' := IT.feedback)] at h0
          rw [klIndex_eq_top_iff.2 h0] at hle
          exact EReal.coe_ne_top _ (top_le_iff.mp hle)
        rw [klIndex_history_of_ne_zero hb, EReal.coe_le_coe_iff, ← hmean, ← hmean] at hle
        have hst : pullCount IT.action a t ω.1 ≤ t := pullCount_le a t ω.1
        rcases dyadic_cases_of_index_le (V := fun t n ↦ U a t n ω) (V' := fun t n ↦ U b t n ω)
          (fun n ↦ hUmono a n ω) (fun n ↦ hUmono b n ω) j₁ γ w (hs.trans hst) ht hst
          (Nat.one_le_iff_ne_zero.2 hb) (pullCount_le b t ω.1) hle with h1 | h1 | ⟨j, hj, h1⟩
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr ⟨Set.mem_univ _, h1⟩)
        · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 hj) h1)
    simp only [Set.indicator_empty, sum_const_zero, add_zero, Nat.cast_one] at key
    exact key
  have hint : Integrable (fun ω : (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) ↦
      (pullCount IT.action a T ω.1 : ℝ)) Q := (integrable_pullCount hAm a T).comp_fst _
  have hindB : ∀ s, Integrable ((B s).indicator
      (1 : (ℕ → Round Unit α ℝ) × (ℕ → α → ℝ) → ℝ)) Q :=
    fun s ↦ (integrable_const (1 : ℝ)).indicator (hBm s)
  have hE : ∫ ω, (pullCount IT.action a T ω : ℝ) ∂P ≤ 1 + ∑ s ∈ Ico 1 T, Q.real (B s) := by
    have e1 := integral_fun_fst (μ := P) (ν := streamMeasure (expFamilyBandit 𝔪 θ))
      fun ω ↦ (pullCount IT.action a T ω : ℝ)
    rw [probReal_univ, one_smul] at e1
    rw [← e1]
    refine (integral_mono_ae hint ((integrable_const _).add
      (integrable_finsetSum _ fun s _ ↦ hindB s)) hae).trans_eq ?_
    rw [integral_add' (integrable_const _) (integrable_finsetSum _ fun s _ ↦ hindB s),
      integral_finsetSum _ fun s _ ↦ hindB s]
    simp [integral_indicator_one (hBm _)]
  -- the counts below `M` cost at most `M`
  have hcount : ∀ (D : Set ((ℕ → Round Unit α ℝ) × (ℕ → α → ℝ))) (M : ℕ),
      ∑ s ∈ Ico 1 T, Q (D ∩ {_ω | s < M}) ≤ M * Q D := by
    intro D M
    calc _ ≤ ∑ s ∈ Ico 1 T, if s < M then Q D else 0 := sum_le_sum fun s _ ↦ by
          split_ifs with hs
          · exact measure_mono Set.inter_subset_left
          · simp [hs]
      _ = ∑ s ∈ (Ico 1 T).filter (· < M), Q D := (sum_filter _ _).symm
      _ ≤ ∑ _s ∈ range M, Q D := sum_le_sum_of_subset fun s hs ↦
          mem_range.2 (mem_filter.1 hs).2
      _ = _ := by simp
  have hBle : ∀ s ∈ Ico 1 T, Q (B s) ≤ Q (G s) + Q (Set.univ ∩ {_ω | s < 2 ^ j₁}) +
      ∑ j ∈ Ico j₁ T, (Q (S b ⁻¹' F j) * Q (S a ⁻¹' H j s) +
        Q (S b ⁻¹' E j ∩ {_ω | s < 2 ^ (j + 1)})) := fun s _ ↦ by
    refine (measure_union_le _ _).trans (add_le_add (measure_union_le _ _)
      ((measure_biUnion_finset_le _ _).trans (sum_le_sum fun j _ ↦
        (measure_union_le _ _).trans (add_le_add (le_of_eq ?_) le_rfl))))
    exact hind.measure_inter_preimage_eq_mul _ _ (hFm j) (hHm j s)
  calc ENNReal.ofReal (∫ ω, (pullCount IT.action a T ω : ℝ) ∂P - 1)
      ≤ ENNReal.ofReal (∑ s ∈ Ico 1 T, Q.real (B s)) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∑ s ∈ Ico 1 T, Q (B s) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
        exact sum_congr rfl fun s _ ↦ ofReal_measureReal (measure_ne_top _ _)
    _ ≤ _ := sum_le_sum hBle
    _ = ∑ s ∈ Ico 1 T, Q (G s) + ∑ s ∈ Ico 1 T, Q (Set.univ ∩ {_ω | s < 2 ^ j₁}) +
          ∑ j ∈ Ico j₁ T, (Q (S b ⁻¹' F j) * ∑ s ∈ Ico 1 T, Q (S a ⁻¹' H j s) +
            ∑ s ∈ Ico 1 T, Q (S b ⁻¹' E j ∩ {_ω | s < 2 ^ (j + 1)})) := by
        rw [sum_add_distrib, sum_add_distrib, sum_comm]
        simp_rw [sum_add_distrib, mul_sum]
    _ ≤ _ := by
        refine add_le_add (add_le_add le_rfl ?_) (sum_le_sum fun j _ ↦ add_le_add le_rfl ?_)
        · simpa using hcount Set.univ (2 ^ j₁)
        · have h1 := hcount (S b ⁻¹' E j) (2 ^ (j + 1))
          rw [Nat.cast_pow, Nat.cast_ofNat] at h1
          exact h1

end Incognita.P009
