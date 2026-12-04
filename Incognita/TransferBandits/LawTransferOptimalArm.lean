/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.TransferBandits.LawTransferReduction
public import Incognita.TransferBandits.LawTransferRate
public import Incognita.TransferBandits.LawDriftDeviation

/-! # The optimal arm, for a fixed source sample

[INC-P002, lem:optimal-arm] (paper `P002-transfer-drift-between-laws`), for a fixed source data
`s`: the expected number of rounds `t ∈ [K, T)` at which the index of an arm `i` (the optimal arm
`i⋆` of the paper) is at most `m(ν_i) - ε` is at most
`e^Λ + ∑_{t < T} ∑_{m ≤ t} (m + 1)^|S| exp (-(δ_t - Λ - 1) - m θ κ)`, `θ = min (ε/2, ϱ)`,
`κ = θ² / 2`, as soon as the source sample of `i` admits a law `q'` with `d(ν_i, q') ≤ L_i - ϱ` and
`N'_i KL(ν̂'_i, q') ≤ Λ`. The paper's `q̄'` of lem:source, with `ϱ = η / 2`, is such a law, and
`Λ` is then its `Λ`; integrating over the source data with lem:source gives lem:optimal-arm.

## Main statements

* `explorationRate_le_or_lt_mul_deviation`: Steps 1–2 of the proof, pathwise: if the index of
  `i` at round `t` is at most `m(ν_i) - ε`, then `δ_t ≤ Λ`, or
  `N_i(t) H(ν̂_i(t)) > δ_t - Λ - 1`, where `H` is the infimum of lem:deviation for `p = ν_i`, the
  level `ε / 2` and the radius `ϱ`.
* `sum_measure_statIndex_le_le`: Step 3, the expected number of such rounds.

## Implementation notes

The paper takes a minimiser `q` of `H(ν̂_i(t))`; here `N_i(t) H < δ_t - Λ` gives some `q` of the
constraint set with `N_i(t) KL(ν̂_i(t), q) < δ_t - Λ` without one. The pair `(q, q')` is then
feasible in the index, of mean at least `m(ν_i) - ε / 2 > m(ν_i) - ε`: the level `ε / 2` of the
deviation bound, instead of the paper's `ε`, makes the index strictly above the threshold, as the
decomposition `pullCount_le_one_add_card_add_card` needs (`U_i(t) ≤ c`). Hence the event of the
deviation bound is `N H > δ_t - Λ - 1` rather than `N H ≥ δ_t - Λ`, which costs the factor `e`.
The rounds with `δ_t ≤ Λ` are at most `e^Λ` (lem:delta). The sum over `t` of the second term is
bounded with lem:delta by the caller.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset

open scoped ENNReal

namespace Incognita.TransferBandits

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {S : Finset ℝ} {𝓕 : Set (S → ℝ)} {L : α → ℝ} {s : Source α}
  {ν : Kernel α ℝ} [IsMarkovKernel ν] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {alg : Algorithm Unit α ℝ}
  {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- **The optimal arm, Steps 1–2** [INC-P002, proof of lem:optimal-arm], pathwise. Let `p ∈ 𝒫_S`
(the law of `i`), `q' ∈ 𝒫_S` with `d(p, q') ≤ L_i - ϱ` and `N'_i KL(ν̂'_i, q') ≤ Λ`, `Λ ≥ 0`. If
the index of `i` computed from `n = N_i(t)` pulls with empirical law `r` is at most
`m(p) - ε`, then `δ_t ≤ Λ`, or `n H(r) > δ_t - Λ - 1`, where `H(r)` is the infimum of `KL(r, q)`
over the `q ∈ 𝒫_S` with `m(q) ≥ m(p) - ε / 2` and `d(q, p) ≤ ϱ`. -/
lemma explorationRate_le_or_lt_mul_deviation (h𝓕 : IsTestClass 𝓕) {p q' r r' : S → ℝ}
    (hp : p ∈ probVecs S) (hq' : q' ∈ probVecs S) {l ε ϱ Λ : ℝ} (hε : 0 < ε) (hϱ : 0 < ϱ)
    (hd : ipm 𝓕 p q' ≤ l - ϱ) (hΛ : 0 ≤ Λ) {n n' t : ℕ}
    (hsrc : (n' : ℝ≥0∞) * vecKL r' q' ≤ ENNReal.ofReal Λ)
    (hU : lawIndex 𝓕 l n r n' r' (explorationRate t) ≤ ((vecMean p - ε : ℝ) : EReal)) :
    explorationRate t ≤ Λ ∨ ENNReal.ofReal (explorationRate t - Λ - 1) <
      n * ⨅ q ∈ {q ∈ probVecs S | vecMean p - ε / 2 ≤ vecMean q ∧ ipm 𝓕 q p ≤ ϱ},
        vecKL r q := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hδ, hH⟩ := hcon
  set C := {q ∈ probVecs S | vecMean p - ε / 2 ≤ vecMean q ∧ ipm 𝓕 q p ≤ ϱ} with hC
  -- a law of `C` with a target cost below `δ_t - Λ`
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (explorationRate t - Λ) :=
    ENNReal.ofReal_pos.2 (by linarith)
  have hlt : (n : ℝ≥0∞) * ⨅ q ∈ C, vecKL r q < ENNReal.ofReal (explorationRate t - Λ) :=
    hH.trans_lt (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.2 (by linarith))
  obtain ⟨q, hqC, hq⟩ : ∃ q ∈ C, (n : ℝ≥0∞) * vecKL r q <
      ENNReal.ofReal (explorationRate t - Λ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · refine ⟨p, ⟨hp, by linarith, by rw [ipm_self]; linarith⟩, ?_⟩
      simpa using hpos
    have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
    rw [mul_comm, ← ENNReal.lt_div_iff_mul_lt (Or.inl hn')
      (Or.inl (ENNReal.natCast_ne_top n))] at hlt
    obtain ⟨q, hq⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hqC, hq⟩ := iInf_lt_iff.1 hq
    refine ⟨q, hqC, ?_⟩
    rw [mul_comm]
    exact ENNReal.mul_lt_of_lt_div hq
  -- the pair `(q, q')` is feasible in the index, of mean above the threshold
  have hfeas : (q, q') ∈ {pr : (S → ℝ) × (S → ℝ) | pr.1 ∈ probVecs S ∧ pr.2 ∈ probVecs S ∧
      ipm 𝓕 pr.1 pr.2 ≤ l ∧ (n : ℝ≥0∞) * vecKL r pr.1 + (n' : ℝ≥0∞) * vecKL r' pr.2 ≤
        ENNReal.ofReal (explorationRate t)} := by
    refine ⟨hqC.1, hq', ?_, ?_⟩
    · linarith [ipm_triangle h𝓕 q p q', hqC.2.2]
    · calc (n : ℝ≥0∞) * vecKL r q + (n' : ℝ≥0∞) * vecKL r' q'
      _ ≤ ENNReal.ofReal (explorationRate t - Λ) + ENNReal.ofReal Λ := add_le_add hq.le hsrc
      _ = ENNReal.ofReal (explorationRate t) := by
        rw [← ENNReal.ofReal_add (by linarith) hΛ, sub_add_cancel]
  have hge : ((vecMean q : ℝ) : EReal) ≤ lawIndex 𝓕 l n r n' r' (explorationRate t) :=
    le_sSup ⟨(q, q'), hfeas, rfl⟩
  have := hge.trans hU
  rw [EReal.coe_le_coe_iff] at this
  linarith [hqC.2.1]

/-- **The optimal arm, for a fixed source sample** [INC-P002, lem:optimal-arm, Step 3]. Along a run
of any algorithm against the bandit `ν` on `S` (for example a section of KL-UCB-`d`-Transfer at
the source data `s`), let `i` be an arm, `p = ν_i`, and `q' ∈ 𝒫_S` with `d(p, q') ≤ L_i - ϱ` and
`N'_i KL(ν̂'_i, q') ≤ Λ` (read on `s`). Then the expected number of rounds `t ∈ [K, T)` at which
the index of `i` is at most `m(p) - ε` is at most
`e^Λ + ∑_{t < T} ∑_{m ≤ t} (m + 1)^|S| exp (-(δ_t - Λ - 1) - m θ κ)`, with `θ = min (ε / 2, ϱ)`
and `κ = θ² / 2`. -/
lemma sum_measure_statIndex_le_le [Nonempty α] (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1)
    (h𝓕 : IsTestClass 𝓕) (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) {i : α}
    (hνi : ν i (↑S : Set ℝ)ᶜ = 0) {ε ϱ Λ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hϱ : 0 < ϱ)
    {q' : S → ℝ} (hq' : q' ∈ probVecs S) (hd : ipm 𝓕 (lawVec S (ν i)) q' ≤ L i - ϱ)
    (hΛ : 0 ≤ Λ) (hsrc : (s.1 i : ℝ≥0∞) * vecKL (empVec (fun z : S ↦ ∑ j ∈ range (s.1 i),
      if s.2 i j = (z : ℝ) then 1 else 0) (s.1 i)) q' ≤ ENNReal.ofReal Λ) (T : ℕ) :
    ∑ t ∈ Ico (Fintype.card α) T, P {ω |
      statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) i ≤
        ((vecMean (lawVec S (ν i)) - ε : ℝ) : EReal)} ≤
    ENNReal.ofReal (Real.exp Λ) + ∑ t ∈ range T, ∑ m ∈ range (t + 1), (m + 1) ^ S.card *
      ENNReal.ofReal (Real.exp (-(explorationRate t - Λ - 1 +
        m * (min (ε / 2) ϱ * (min (ε / 2) ϱ ^ 2 / 2))))) := by
  classical
  set p := lawVec S (ν i) with hp_def
  have hp : p ∈ probVecs S := lawVec_mem_probVecs hνi
  -- the deviation event on `m` observations, at the round `t`
  set C := {q ∈ probVecs S | vecMean p - ε / 2 ≤ vecMean q ∧ ipm 𝓕 q p ≤ ϱ} with hC
  set D : ℕ → (m : ℕ) → (Fin m → ℝ) → Prop := fun t m y ↦
    ENNReal.ofReal (explorationRate t - Λ - 1) <
      m * ⨅ q ∈ C, vecKL (empVec (fun z : S ↦ ∑ j, if y j = (z : ℝ) then 1 else 0) m) q
    with hD_def
  -- the bound of one round
  have hround (t : ℕ) : P {ω | statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) i ≤
        ((vecMean p - ε : ℝ) : EReal)} ≤
      (if explorationRate t ≤ Λ then 1 else 0) + ∑ m ∈ range (t + 1), (m + 1) ^ S.card *
        ENNReal.ofReal (Real.exp (-(explorationRate t - Λ - 1 +
          m * (min (ε / 2) ϱ * (min (ε / 2) ϱ ^ 2 / 2))))) := by
    by_cases hδ : explorationRate t ≤ Λ
    · simp only [hδ, ite_true]
      exact prob_le_one.trans le_self_add
    simp only [hδ, ite_false, zero_add]
    calc P {ω | statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) i ≤
        ((vecMean p - ε : ℝ) : EReal)}
    _ ≤ P {ω | ∃ t' < t + 1, D t (pullCount A i t' ω) (LMLExplore.armObs A R i t' ω)} := by
      refine measure_mono fun ω hω ↦ ⟨t, lt_add_one t, ?_⟩
      rw [Set.mem_ofPred_eq] at hω
      simp only [statIndex] at hω
      have hdev := (explorationRate_le_or_lt_mul_deviation h𝓕 hp hq' hε hϱ hd hΛ
        (by simpa [lawStat, sourceCount] using hsrc) hω).resolve_left hδ
      simp only [lawStat, onlineCount_histPairs_history] at hdev
      simp only [hD_def]
      convert hdev using 5
      congr 2
      funext z
      convert (sum_ite_histPairs_history i t ω z).symm
    _ ≤ Bandits.streamMeasure ν {x | ∃ m < t + 1, D t m fun j ↦ x j i} :=
      LMLExplore.measure_exists_lt_pullCount_armObs_le h i (t + 1) (D t)
    _ ≤ ∑ m ∈ range (t + 1), Bandits.streamMeasure ν {x | D t m fun j ↦ x j i} := by
      refine le_trans (measure_mono fun x hx ↦ ?_) (measure_biUnion_finset_le _ _)
      obtain ⟨m, hm, hx⟩ := hx
      exact Set.mem_biUnion (mem_range.2 hm) hx
    _ ≤ _ := by
      refine sum_le_sum fun m _ ↦ ?_
      have hdev := measure_lt_mul_deviation_le (μ := Bandits.streamMeasure ν) (P := ν i)
        (X := fun j x ↦ x j i) hS hνi (fun j ↦ by fun_prop)
        (fun j ↦ (Bandits.hasLaw_eval_eval_streamMeasure ν j i).map_eq)
        (Bandits.iIndepFun_eval_streamMeasure'' ν i) h𝓕 (half_pos hε) (by linarith) hϱ m
        (explorationRate t - Λ - 1)
      refine le_of_eq_of_le ?_ hdev
      simp only [hD_def, hC, hp_def, Finset.sum_range]
  -- the sum over the rounds
  have hK : 1 ≤ Fintype.card α := Fintype.card_pos
  calc ∑ t ∈ Ico (Fintype.card α) T, P {ω |
      statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) i ≤
        ((vecMean p - ε : ℝ) : EReal)}
  _ ≤ ∑ t ∈ Ico (Fintype.card α) T, ((if explorationRate t ≤ Λ then 1 else 0) +
      ∑ m ∈ range (t + 1), (m + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(explorationRate t -
        Λ - 1 + m * (min (ε / 2) ϱ * (min (ε / 2) ϱ ^ 2 / 2)))))) :=
    sum_le_sum fun t _ ↦ hround t
  _ ≤ ENNReal.ofReal (Real.exp Λ) + ∑ t ∈ range T, ∑ m ∈ range (t + 1), (m + 1) ^ S.card *
      ENNReal.ofReal (Real.exp (-(explorationRate t - Λ - 1 +
        m * (min (ε / 2) ϱ * (min (ε / 2) ϱ ^ 2 / 2))))) := by
    rw [sum_add_distrib]
    refine add_le_add ?_ (sum_le_sum_of_subset fun t ht ↦ mem_range.2 (mem_Ico.1 ht).2)
    -- at most `e^Λ` rounds `t ≥ 1` have `δ_t ≤ Λ` (lem:delta)
    rw [← sum_filter, sum_const, nsmul_one]
    have hsub : {t ∈ Ico (Fintype.card α) T | explorationRate t ≤ Λ} ⊆
        {t ∈ Icc 1 T | explorationRate t ≤ Λ} :=
      filter_subset_filter _ fun t ht ↦ mem_Icc.2 ⟨hK.trans (mem_Ico.1 ht).1, (mem_Ico.1 ht).2.le⟩
    calc (#{t ∈ Ico (Fintype.card α) T | explorationRate t ≤ Λ} : ℝ≥0∞)
    _ ≤ (#{t ∈ Icc 1 T | explorationRate t ≤ Λ} : ℝ≥0∞) := by exact_mod_cast card_le_card hsub
    _ = ENNReal.ofReal (#{t ∈ Icc 1 T | explorationRate t ≤ Λ} : ℝ) :=
      (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal (Real.exp Λ) := ENNReal.ofReal_le_ofReal (card_explorationRate_le Λ T)

omit [MeasurableSingletonClass α] [IsMarkovKernel ν] [IsProbabilityMeasure P] in
/-- **The optimal arm, the sum over the rounds** [INC-P002, proof of lem:optimal-arm, Step 3, with
lem:delta]: for `T ≥ 3`,
`∑_{t < T} ∑_{m ≤ t} (m + 1)^k exp (-(δ_t - Λ - 1 + m κ)) ≤ e^{Λ + 1} (2 + log log T) C₂`, with
`C₂ = ∑_m (m + 1)^k e^{-m κ}` (the term `t = 0` of `∑_t e^{-δ_t}` is at most `1`). -/
lemma sum_sum_exp_neg_explorationRate_le {T : ℕ} (hT : 3 ≤ T) (k : ℕ) (Λ κ : ℝ) :
    ∑ t ∈ range T, ∑ m ∈ range (t + 1), ((m : ℝ≥0∞) + 1) ^ k *
      ENNReal.ofReal (Real.exp (-(explorationRate t - Λ - 1 + m * κ))) ≤
    ENNReal.ofReal (Real.exp (Λ + 1)) * ENNReal.ofReal (2 + Real.log (Real.log T)) *
      ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ k * ENNReal.ofReal (Real.exp (-(m * κ))) := by
  set C := ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ k * ENNReal.ofReal (Real.exp (-(m * κ))) with hC
  have hsplit (t m : ℕ) : ((m : ℝ≥0∞) + 1) ^ k *
      ENNReal.ofReal (Real.exp (-(explorationRate t - Λ - 1 + m * κ))) =
      ENNReal.ofReal (Real.exp (Λ + 1)) * ENNReal.ofReal (Real.exp (-explorationRate t)) *
        (((m : ℝ≥0∞) + 1) ^ k * ENNReal.ofReal (Real.exp (-(m * κ)))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_left_comm,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  -- `∑_{t < T} e^{-δ_t} ≤ 2 + log log T`
  have hδ : ∑ t ∈ range T, Real.exp (-explorationRate t) ≤ 2 + Real.log (Real.log T) := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < T), zero_add]
    have h0 : Real.exp (-explorationRate 0) ≤ 1 := by
      rw [exp_neg_explorationRate, Nat.cast_zero, max_eq_right (by norm_num : (0 : ℝ) ≤ 3),
        div_le_one (by positivity)]
      have h2 := Real.log_two_gt_d9
      have h23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
      linarith
    linarith [sum_exp_neg_explorationRate_le hT]
  calc ∑ t ∈ range T, ∑ m ∈ range (t + 1), ((m : ℝ≥0∞) + 1) ^ k *
      ENNReal.ofReal (Real.exp (-(explorationRate t - Λ - 1 + m * κ)))
  _ ≤ ∑ t ∈ range T, ENNReal.ofReal (Real.exp (Λ + 1)) *
      ENNReal.ofReal (Real.exp (-explorationRate t)) * C := by
    refine sum_le_sum fun t _ ↦ ?_
    simp_rw [hsplit t, ← mul_sum]
    gcongr
    exact _root_.sum_le_tsum _
  _ = ENNReal.ofReal (Real.exp (Λ + 1)) *
      ENNReal.ofReal (∑ t ∈ range T, Real.exp (-explorationRate t)) * C := by
    rw [← sum_mul, ← mul_sum,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  _ ≤ _ := by gcongr

/-- **The optimal arm, for a fixed source sample** [INC-P002, lem:optimal-arm, the paper's
`E[A_T | source] ≤ e^Λ + e^Λ C₂ (1 + log log T)`]: under the hypotheses of
`sum_measure_statIndex_le_le` and for `T ≥ 3`, the expected number of rounds `t ∈ [K, T)` at which
the index of `i` is at most `m(ν_i) - ε` is at most `e^Λ + e^{Λ + 1} (2 + log log T) C₂`, with
`C₂ = ∑_m (m + 1)^|S| e^{-m θ κ}`, `θ = min (ε / 2, ϱ)`, `κ = θ² / 2`. -/
lemma sum_measure_statIndex_le_le_log_log [Nonempty α] (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1)
    (h𝓕 : IsTestClass 𝓕) (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) {i : α}
    (hνi : ν i (↑S : Set ℝ)ᶜ = 0) {ε ϱ Λ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hϱ : 0 < ϱ)
    {q' : S → ℝ} (hq' : q' ∈ probVecs S) (hd : ipm 𝓕 (lawVec S (ν i)) q' ≤ L i - ϱ)
    (hΛ : 0 ≤ Λ) (hsrc : (s.1 i : ℝ≥0∞) * vecKL (empVec (fun z : S ↦ ∑ j ∈ range (s.1 i),
      if s.2 i j = (z : ℝ) then 1 else 0) (s.1 i)) q' ≤ ENNReal.ofReal Λ) {T : ℕ} (hT : 3 ≤ T) :
    ∑ t ∈ Ico (Fintype.card α) T, P {ω |
      statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) i ≤
        ((vecMean (lawVec S (ν i)) - ε : ℝ) : EReal)} ≤
    ENNReal.ofReal (Real.exp Λ) + ENNReal.ofReal (Real.exp (Λ + 1)) *
      ENNReal.ofReal (2 + Real.log (Real.log T)) * ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ S.card *
        ENNReal.ofReal (Real.exp (-(m * (min (ε / 2) ϱ * (min (ε / 2) ϱ ^ 2 / 2))))) :=
  (sum_measure_statIndex_le_le hS h𝓕 h hνi hε hε1 hϱ hq' hd hΛ hsrc T).trans
    (add_le_add le_rfl (sum_sum_exp_neg_explorationRate_le hT _ _ _))

end Incognita.TransferBandits
