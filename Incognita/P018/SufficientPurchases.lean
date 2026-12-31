/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P018.SafeEstimates
import Incognita.P018.ExactUpper
import Incognita.TransferBandits.PlanTestCommitMeasurable

/-! # P018, `lem:purchases`: the purchases are sufficient

The target of a safe epoch `u` is an average of the paths of the estimates. The recent estimates
have nearly all the weight, and each of their paths buys the missing evidence up to an error that
the margin `ζ_u` compensates. So the test succeeds, and the cost is at most the largest of theirs.

## Main statements

* `exists_test_fails_of_playsUCB`: if UCB1 is played, counts that reach the goals fail the test.
* `logEpoch_le_totalEvidence`: such counts give enough evidence in a safe epoch.
* `sufficient_purchases` [INC-P018, lem:purchases]. -/

@[expose] public section

open MeasureTheory Bandits Filter Topology Incognita.TransferBandits

open scoped ENNReal NNReal

namespace Incognita.P018

section Test

variable {Θ α ι : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [Fintype ι]
  [MeasurableSpace ι] {M : StructuredModel Θ α ι} {S : Schedule α}

/-- [INC-P018, proof of Lemma `lem:purchases`, Step 5] **If UCB1 is played in the epoch `u`, whose
estimate is `θ'`**, then the test fails for some counts between `n_{0,u}` and `m_u` that reach the
goals of (E3). -/
lemma exists_test_fails_of_playsUCB (hS : M.IsSlowSchedule S) (e : Fin (Fintype.card α) ≃ α)
    (s : Source ι) (X : α → ℕ → ℝ) {u : ℕ} (hu : 1 ≤ u) {θ' : Θ}
    (hθ' : M.runEstimate S e s X u = some θ') (h : M.PlaysUCB S e s X u) :
    ∃ N : α → ℕ, (∀ k, N k ∈ Set.Icc (initialPulls (S.epochHorizon u))
        (S.maxPulls (S.epochHorizon u))) ∧
      N (bestArm (M.target θ')) = S.maxPulls (S.epochHorizon u) ∧
      (∀ k ≠ bestArm (M.target θ'), M.runTarget S e s X u k ≤ N k) ∧
      ∃ ϑ ∈ M.suboptimalAt (bestArm (M.target θ')),
        M.totalEvidence (S.level (S.epochHorizon u)) (M.sourceEvidence (S.level (S.epochHorizon u))
          (S.maxPulls (S.epochHorizon u)) s) X N ϑ < (S.logEpoch u : EReal) := by
  classical
  obtain ⟨n, hn, τ, hp⟩ := h
  have hn0 := initialPulls_le_of_not_explore (epochOf_eq hn) hu
    (by rintro ⟨g, hg⟩; rw [hp] at hg; cases hg)
  have hE {v : ℕ} (hv : v ∈ Set.Icc 1 u) := aptEstimate_eq_runEstimate e s X hS hv hn.1 hn0
  have htar : M.aptTarget S s.1 (M.aptEstimate S s (M.aptHist S e s X n)) u =
      M.runTarget S e s X u := by
    funext k
    rw [runTarget_eq e s X hS]
    exact Finset.sum_congr rfl fun v hv ↦ by rw [hE (Finset.mem_Icc.1 hv)]
  unfold StructuredModel.aptPhase at hp
  simp only [epochOf_eq hn, hE ⟨hu, le_rfl⟩, hθ', htar] at hp
  split_ifs at hp with h1 h2 h3 h4
  push Not at h3 h4
  obtain ⟨ϑ, hϑ, hlt⟩ := h4
  -- the time of the test, and the counts at this time
  obtain ⟨τ₀, h5, h6, h7, h8⟩ := exists_goalTime (fun _ h ↦ M.aptArm S e s h) X hn.1 hn0
  have hτ₀ : StructuredModel.estimateTime S (M.aptHist S e s X n) u = τ₀ := h8 n h6
  obtain ⟨τ₁, h9, h10, h11, h12⟩ := exists_goalTime (fun _ h ↦ M.aptArm S e s h) X h6 h3
  have hτ₁ := h12 n h10
  change goalTime (M.aptHist S e s X n) τ₀ _ = τ₁ at hτ₁
  have hcount (k : α) : countAt (M.aptHist S e s X n) τ₁ k = onlineCount k (M.aptHist S e s X τ₁) :=
    countAt_stackHist _ X h10 k
  simp only [hτ₀, hτ₁, hcount] at hlt
  have hm := S.initialPulls_le _ (S.start_le_epochHorizon u)
  refine ⟨fun k ↦ min (onlineCount k (M.aptHist S e s X τ₁)) (S.maxPulls (S.epochHorizon u)),
    fun k ↦ ⟨le_min ((h7 k).trans (onlineCount_stackHist_mono _ X k h9)) hm, min_le_right _ _⟩,
    ?_, fun k hk ↦ ?_, ϑ, hϑ, lt_of_eq_of_lt ?_ hlt⟩
  · have := h11 (bestArm (M.target θ'))
    rw [StructuredModel.aptGoal, ite_eq_left rfl] at this
    exact min_eq_right this
  · have h13 := h11 k
    rw [StructuredModel.aptGoal, ite_eq_right hk] at h13
    rw [Nat.cast_min]
    refine le_min ((Nat.le_ceil _).trans (by exact_mod_cast h13)) ?_
    exact (aptTarget_le _ _ u k).trans (sqrt_mul_logEpoch_le hS u)
  · unfold StructuredModel.totalEvidence
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ laplaceEvidence_congr _ fun i hi ↦ ?_
    rw [StructuredModel.aptHist, observedStack_stackHist]
    exact (hi.trans_le (min_le_left _ _)).trans_le (onlineCount_stackHist_mono _ X k h10)

end Test

section Evidence

variable {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Fintype α] [Nonempty α]
  [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] {M : StructuredModel Θ α ι} {S : Schedule α}

open Classical in
/-- [INC-P018, proof of Lemma `lem:purchases`, Step 5] **The test succeeds**: counts that reach
`m_u` for `k⋆` and `∑_v a_v z_v` for the other arms give an evidence of at least `L_u`, when each
`z_v` buys the missing evidence up to `(C_2 + 1) L_u / w_u²` and the weight `1 - ∑_v a_v` is small.
The evidence is that of `lem:evid` for the arms, and of `lem:source` for the sources. -/
lemma logEpoch_le_totalEvidence (hK : 2 ≤ Fintype.card α) (hM : M.HasContinuousDivergences)
    (hS : M.IsSlowSchedule S) (θ : Θ) (n : SourceSpace ι → ι → ℕ) {ω : SourceSpace ι}
    {X : α → ℕ → ℝ} {u : ℕ} (hgood : M.IsGoodEpoch S θ ω.2 X u) {N : α → ℕ}
    (hN : ∀ k, N k ∈ Set.Icc (initialPulls (S.epochHorizon u)) (S.maxPulls (S.epochHorizon u)))
    (hbest : N (bestArm (M.target θ)) = S.maxPulls (S.epochHorizon u))
    {V : Finset ℕ} {a : ℕ → ℝ} (ha : ∀ v ∈ V, 0 ≤ a v) (ha1 : ∑ v ∈ V, a v ≤ 1)
    (hr : (1 - ∑ v ∈ V, a v) * S.width (S.epochHorizon u) ^ 2 ≤ (3 * Fintype.card α +
      Fintype.card ι * (3 + 2 * M.divergenceBound.toReal) + 2)⁻¹) {z : ℕ → α → ℝ}
    (hz : ∀ k ≠ bestArm (M.target θ), ∑ v ∈ V, a v * z v k ≤ N k) {ϑ : Θ}
    (hmiss : ∀ v ∈ V, M.missingEvidence S (n ω) u θ ϑ -
        (2 * (1 + Fintype.card ι) + 2 * Fintype.card ι * M.divergenceBound.toReal + 1) *
          (S.width (S.epochHorizon u) ^ 2)⁻¹ * S.logEpoch u ≤
      ∑ k ∈ Finset.univ.erase (bestArm (M.target θ)), z v k * (M.targetKL k θ ϑ).toReal) :
    (S.logEpoch u : EReal) ≤
      M.totalEvidence (S.level (S.epochHorizon u)) (M.sourceEvidence (S.level (S.epochHorizon u))
        (S.maxPulls (S.epochHorizon u)) (sourceData n ω)) X N ϑ := by
  have hT := S.start_le_epochHorizon u
  obtain ⟨h1, h2, -⟩ := evidence_ge hK hM hS θ hT
  rw [S.log_epochHorizon] at h1
  have hev : ((∑ k, (N k * (M.targetKL k θ ϑ).toReal -
        3 * S.logEpoch u / S.width (S.epochHorizon u) ^ 2) +
      ∑ j, (min (n ω j / S.logEpoch u) (S.width (S.epochHorizon u)) *
          (M.sourceKL j θ ϑ).toReal * S.logEpoch u - (3 + 2 * M.divergenceBound.toReal) /
            S.width (S.epochHorizon u) ^ 2 * S.logEpoch u) : ℝ) : EReal) ≤
      M.totalEvidence (S.level (S.epochHorizon u)) (M.sourceEvidence (S.level (S.epochHorizon u))
        (S.maxPulls (S.epochHorizon u)) (sourceData n ω)) X N ϑ := by
    rw [StructuredModel.totalEvidence, sourceEvidence_sourceData, EReal.coe_add,
      EReal.coe_finsetSum, EReal.coe_finsetSum]
    refine add_le_add (Finset.sum_le_sum fun k _ ↦ le_trans ?_ (h2 X hgood.2 k ϑ (N k) (hN k)))
      (Finset.sum_le_sum fun j _ ↦ ?_)
    · rw [← ENNReal.ofReal_toReal (hM.targetKL_ne_top k θ ϑ), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), EReal.coe_ennreal_ofReal,
        max_eq_left (by positivity), ← EReal.coe_sub, EReal.coe_le_coe_iff,
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      linarith
    · have h3 := sub_le_laplaceEvidence_source hK hM hS θ hT hgood.1 (n ω j) j ϑ
      rwa [S.log_epochHorizon] at h3
  refine (EReal.coe_le_coe_iff.2 ?_).trans hev
  clear hev h1 h2
  have hL : 0 < S.logEpoch u := zero_lt_one.trans_le (S.one_le_logEpoch u)
  have hw := S.one_le_width _ hT
  have hm : S.width (S.epochHorizon u) * S.logEpoch u ≤ N (bestArm (M.target θ)) := by
    rw [hbest, hS.maxPulls_eq hT, S.log_epochHorizon]
    exact Nat.le_ceil _
  set w := S.width (S.epochHorizon u)
  set L := S.logEpoch u
  set b := bestArm (M.target θ) with hb
  set B := M.divergenceBound.toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  set K : ℝ := (Fintype.card α : ℝ)
  set J : ℝ := (Fintype.card ι : ℝ)
  set Q := (w ^ 2)⁻¹ with hQ
  have hQ0 : 0 < Q := by positivity
  have hQ1 : Q ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hw)
  set W := ∑ v ∈ V, a v
  set C₁ : ℝ := 3 * K + J * (3 + 2 * B)
  have hC₁ : 0 ≤ C₁ := by positivity
  -- the evidence of `k⋆` and of the sources
  set D : ℝ := w * L * (M.targetKL b θ ϑ).toReal +
    ∑ j, min (n ω j : ℝ) (w * L) * (M.sourceKL j θ ϑ).toReal with hD
  have hD0 : 0 ≤ D := add_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by positivity)
  have hneed : M.missingEvidence S (n ω) u θ ϑ =
      (1 + (3 * K + 4 + J * (5 + 4 * B)) * Q) * L - D := by
    rw [StructuredModel.missingEvidence, StructuredModel.epochMargin, div_eq_mul_inv, hD]
    ring
  -- the evidence of the other arms
  have hothers : W * ((1 + (C₁ + 1) * Q) * L - D) ≤
      ∑ k ∈ Finset.univ.erase b, N k * (M.targetKL k θ ϑ).toReal := by
    calc W * ((1 + (C₁ + 1) * Q) * L - D)
        = ∑ v ∈ V, a v * ((1 + (C₁ + 1) * Q) * L - D) := (Finset.sum_mul _ _ _)
      _ ≤ ∑ v ∈ V, a v * ∑ k ∈ Finset.univ.erase b, z v k * (M.targetKL k θ ϑ).toReal := by
          refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left ?_ (ha v hv)
          exact (by rw [hneed]; ring : _ = _).trans_le (hmiss v hv)
      _ = ∑ k ∈ Finset.univ.erase b, (∑ v ∈ V, a v * z v k) * (M.targetKL k θ ϑ).toReal := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
      _ ≤ _ := Finset.sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_right (hz k (Finset.ne_of_mem_erase hk)) ENNReal.toReal_nonneg
  have h1 (j : ι) : min (n ω j / L) w * (M.sourceKL j θ ϑ).toReal * L =
      min (n ω j : ℝ) (w * L) * (M.sourceKL j θ ϑ).toReal := by
    rw [mul_right_comm, min_mul_of_nonneg _ _ hL.le, div_mul_cancel₀ _ hL.ne']
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
  have h2 := mul_le_mul_of_nonneg_right hm (ENNReal.toReal_nonneg (a := M.targetKL b θ ϑ))
  have h3 : C₁ * Q * L = K * (3 * L / w ^ 2) + J * ((3 + 2 * B) / w ^ 2 * L) := by ring
  -- the weight `r = 1 - W` is small
  have hr1 : (1 - W) * (C₁ + 2) ≤ Q := by
    rw [hQ, ← one_div, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hr (show 0 ≤ C₁ + 2 by positivity)
    rw [inv_mul_cancel₀ (by positivity)] at this
    linarith
  have hW0 : 0 ≤ 1 - W := sub_nonneg.2 ha1
  have h4 : (1 - W) * (1 + (C₁ + 1) * Q) ≤ Q := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hW0) hr1
    linarith [mul_le_mul_of_nonneg_left hQ1 (show 0 ≤ C₁ + 1 by positivity)]
  linarith [mul_le_mul_of_nonneg_right h4 hL.le, mul_nonneg hW0 hD0]

end Evidence

/-- [INC-P018, Lemma `lem:purchases`] Let the sizes be size rules and `θ ∈ Θ_1`, and consider
`Anytime Plan-Test-Commit` with a slow schedule. There are `C ≥ 1` and `u_2`, which depend on the
model, the schedule and `θ` only, such that the following holds for every safe epoch `u ≥ u_2`.
(a) `k̂ = k⋆`, and UCB1 is not played in the epoch `u`.
(b) `z̄_{u,k} ≤ C L_u` for every `k ≠ k⋆`.
(c) For every `ε > 0` there is `u'_ε`, which depends on the model, the schedule, `θ` and `ε` only,
such that, if `u ≥ u'_ε`, `∑_{k ≠ k⋆} Δ_k z̄_{u,k} ≤ (Γ_{K-1} V̄_θ(N'(T) / L_u) + ε) L_u`. That the
sizes are size rules is not used. -/
@[nolint unusedArguments]
theorem sufficient_purchases {Θ α ι : Type*} [MetricSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (hK : 2 ≤ Fintype.card α)
    {M : StructuredModel Θ α ι} (hM : M.HasContinuousDivergences) {S : Schedule α}
    (hS : M.IsSlowSchedule S)
    {θ : Θ} (hθ : θ ∈ M.uniqueOptimal) :
    ∃ (C : ℝ) (u₂ : ℕ) (uε : ℝ → ℕ), 1 ≤ C ∧
      ∀ (e : Fin (Fintype.card α) ≃ α) (ρ : ℕ → SourceSpace ι → ι → ℕ), IsSourceStrategy ρ →
      ∀ (T : ℕ) (ω : SourceSpace ι) (X : α → ℕ → ℝ) (u : ℕ), 1 ≤ u → u₂ ≤ u →
      M.IsSafeEpoch S θ ω.2 X u →
        ((∃ θ', M.runEstimate S e (sourceData (ρ T) ω) X u = some θ' ∧
            bestArm (M.target θ') = bestArm (M.target θ)) ∧
          ¬ M.PlaysUCB S e (sourceData (ρ T) ω) X u) ∧
        (∀ k ≠ bestArm (M.target θ),
          M.runTarget S e (sourceData (ρ T) ω) X u k ≤ C * S.logEpoch u) ∧
        ∀ ε, 0 < ε → uε ε ≤ u →
          ENNReal.ofReal (∑ k, gap (M.target θ) k *
              M.runTarget S e (sourceData (ρ T) ω) X u k) ≤
            (priceOfGoods (Fintype.card α - 1) *
                M.closedValue θ (fun j ↦ ENNReal.ofReal (ρ T ω j / S.logEpoch u)) +
              ENNReal.ofReal ε) * ENNReal.ofReal (S.logEpoch u) := by
  classical
  obtain ⟨C, u₂, uε, hC, hpaths⟩ := exists_recent_paths hK hM hS hθ
  have hK0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hr {c : ℝ} (hc : 0 < c) := eventually_atTop.1
    (eventually_one_sub_sum_epochWeight_le hS hc)
  obtain ⟨u₃, hu₃⟩ := hr (c := (3 * Fintype.card α +
    Fintype.card ι * (3 + 2 * M.divergenceBound.toReal) + 2 : ℝ)⁻¹) (by positivity)
  choose! Nε hNε using fun (ε : ℝ) (hε : 0 < ε) ↦
    hr (c := ε / 2 / Fintype.card α) (by positivity)
  refine ⟨C + 1, max u₂ u₃, fun ε ↦ max (uε (ε / 2)) (Nε ε), by linarith,
    fun e ρ _ T ω X u hu1 hu hsafe ↦ ?_⟩
  have hu₃' := hu₃ u ((le_max_right _ _).trans hu)
  have hL : 0 < S.logEpoch u := zero_lt_one.trans_le (S.one_le_logEpoch u)
  have hLu : √(S.logEpoch u) ≤ S.logEpoch u := Real.sqrt_le_self_iff.2 (.inr (S.one_le_logEpoch u))
  have hw := S.one_le_width _ (S.start_le_epochHorizon u)
  have hsw : √(S.width (S.epochHorizon u)) ≤ S.width (S.epochHorizon u) ^ 2 :=
    (Real.sqrt_le_self_iff.2 (.inr hw)).trans (le_self_pow₀ hw two_ne_zero)
  set s := sourceData (ρ T) ω
  set V := (Finset.Icc 1 u).filter fun v ↦ √(S.logEpoch u) ≤ S.logEpoch v with hV
  -- the paths of the estimates of the run
  set z : ℕ → α → ℝ≥0 := fun v ↦ M.estimatePath S (ρ T ω) v (M.runEstimate S e s X v) u
  have hrecent (v : ℕ) (hv : v ∈ V) := hpaths e (ρ T) ω X u ((le_max_left _ _).trans hu) hsafe v
    (Finset.mem_Icc.1 (Finset.mem_filter.1 hv).1) (Finset.mem_filter.1 hv).2 (z v) rfl
  set W := ∑ v ∈ V, S.epochWeight u v
  set P : α → ℝ := fun k ↦ ∑ v ∈ Finset.Icc 1 u with ¬√(S.logEpoch u) ≤ S.logEpoch v,
    S.epochWeight u v * z v k
  have htarget (k : α) : M.runTarget S e s X u k = ∑ v ∈ V, S.epochWeight u v * z v k + P k := by
    rw [runTarget_eq e s X hS]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsum1 : W + ∑ v ∈ Finset.Icc 1 u with ¬√(S.logEpoch u) ≤ S.logEpoch v,
      S.epochWeight u v ≤ 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, S.sum_epochWeight]
    exact sub_le_self _ (Finset.prod_nonneg fun v _ ↦ sub_nonneg.2 (epochStep_mem v).2)
  have hW1 : W ≤ 1 := le_trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun v _ ↦ epochWeight_nonneg u v)) hsum1
  have hP0 (k : α) : 0 ≤ P k := Finset.sum_nonneg fun v _ ↦
    mul_nonneg (epochWeight_nonneg u v) (NNReal.coe_nonneg _)
  -- the old estimates
  have hP (k : α) : P k ≤ (1 - W) * S.width (S.epochHorizon u) ^ 2 * S.logEpoch u := by
    refine (Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ((estimatePath_le _ v _ u k).trans
      (mul_le_mul_of_nonneg_right hsw hL.le)) (epochWeight_nonneg u v)).trans ?_
    rw [← Finset.sum_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_sub_iff_add_le'.2 hsum1) (by positivity)
  -- an average over the recent estimates
  have havg {y : ℕ → ℝ} {Y : ℝ} (hY : 0 ≤ Y) (h : ∀ v ∈ V, y v ≤ Y) :
      ∑ v ∈ V, S.epochWeight u v * y v ≤ Y := by
    refine (Finset.sum_le_sum fun v hv ↦
      mul_le_mul_of_nonneg_left (h v hv) (epochWeight_nonneg u v)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left hY hW1
  refine ⟨?_, fun k _ ↦ ?_, fun ε hε hu' ↦ ?_⟩
  · obtain ⟨⟨θ', hθ', hb⟩, -⟩ := hrecent u (by simp [hV, hu1, hLu])
    refine ⟨⟨θ', hθ', hb⟩, fun hucb ↦ ?_⟩
    obtain ⟨N, hN, hbest, hothers, ϑ, hϑ, hlt⟩ :=
      exists_test_fails_of_playsUCB hS e s X hu1 hθ' hucb
    rw [hb] at hbest hothers hϑ
    refine hlt.not_ge (logEpoch_le_totalEvidence hK hM hS θ (ρ T) (hsafe u ⟨hu1, le_rfl⟩ hLu) hN
      hbest (V := V) (a := S.epochWeight u) (fun v _ ↦ epochWeight_nonneg u v) hW1 hu₃'
      (z := fun v k ↦ z v k) (fun k hk ↦ ?_) fun v hv ↦ (hrecent v hv).2.2.1 ϑ hϑ)
    refine le_trans ?_ (hothers k hk)
    rw [htarget]
    exact le_add_of_nonneg_right (hP0 k)
  · rw [htarget, add_mul, one_mul]
    refine add_le_add (havg (by positivity) fun v hv ↦ (hrecent v hv).2.1 k) ((hP k).trans
      (mul_le_of_le_one_left hL.le (hu₃'.trans
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_of_le (by positivity) one_le_two)))))
  · have hV0 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (closedValue_le_valueBound hK hM hθ
      fun j ↦ ENNReal.ofReal (ρ T ω j / S.logEpoch u))
    have hΓ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (priceOfGoods_le_exp (Fintype.card α - 1))
    set Y := (priceOfGoods (Fintype.card α - 1)).toReal *
      (M.closedValue θ fun j ↦ ENNReal.ofReal (ρ T ω j / S.logEpoch u)).toReal
    have hY : 0 ≤ Y := by positivity
    have h1 : ∑ v ∈ V, S.epochWeight u v * ∑ k, gap (M.target θ) k * z v k ≤
        (Y + ε / 2) * S.logEpoch u := havg (by positivity) fun v hv ↦
      (hrecent v hv).2.2.2 (ε / 2) (half_pos hε) ((le_max_left _ _).trans hu')
    have h2 : ∑ k, gap (M.target θ) k * P k ≤ ε / 2 * S.logEpoch u := by
      have h3 (k : α) : gap (M.target θ) k * P k ≤ ε / 2 / Fintype.card α * S.logEpoch u := by
        have h4 : gap (M.target θ) k ≤ 1 := by
          simpa using gap_le_of_mem_Icc (a := k) (mean_mem_Icc (M.target_mem θ))
        exact (mul_le_of_le_one_left (hP0 k) h4).trans ((hP k).trans
          (mul_le_mul_of_nonneg_right (hNε ε hε u ((le_max_right _ _).trans hu')) hL.le))
      refine (Finset.sum_le_sum fun k _ ↦ h3 k).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    have h3 : ∑ k, gap (M.target θ) k * M.runTarget S e s X u k ≤ (Y + ε) * S.logEpoch u := by
      have h4 : ∑ k, gap (M.target θ) k * M.runTarget S e s X u k =
          ∑ v ∈ V, S.epochWeight u v * ∑ k, gap (M.target θ) k * z v k +
            ∑ k, gap (M.target θ) k * P k := by
        simp only [htarget, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    refine (ENNReal.ofReal_le_ofReal h3).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hY hε.le,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hΓ, ENNReal.ofReal_toReal hV0]

end Incognita.P018
