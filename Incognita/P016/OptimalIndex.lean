/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.LogInequalities
public import Incognita.P013.OptimalArmRound
public import Incognita.P013.SuboptimalArm
public import Incognita.TransferBandits.CappedTransferEvents

/-! # P016: the index of the optimal arms

`optimal_index_block` [INC-P016, Lemma `lem:opt`]: the probability that the index of an optimal arm
is below `μ⋆ - σ_t` at some round `t ≥ K` of the block `2^j ≤ t < 2^{j+1}` is at most
`K / (2^j (j log 2)²)` for `j ≥ j₀`. The threshold `j₀` depends on the schedule only
(`exists_forall_optimal_index_block_le`), as in the paper.

The proof is that of the paper. Steps 1 and 2 are `Incognita.P013.exists_sourceCost_rounds`, the
argument of [INC-P013, Lemma `lem:opt-fast`] for all the rounds of the block at once: on the block
the grid `S_M` and the enlarged bounds `L_k + σ` do not change, and the rate is at least its value
at `2^j`. Here the margin between `d(ν_i, ν'_i) ≤ L_i` and the drift bound, and the precision of the
index, are both `σ`. Step 3 is `one_div_sq_le_exp_bonus`: the bonus `ψ(M)` absorbs `σ → 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P016

/-- [INC-P016, proof of Lemma `lem:opt`, Step 3] The bonus absorbs the precision: if
`log (1/σ) ≤ ψ/8 + C` and `ψ ≥ 24 C + 8 log 8`, then `(1 - e^{-σ³/4})^{-2} ≤ e^ψ`. -/
lemma one_div_sq_le_exp_bonus {σ ψ C : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hC : Real.log (1 / σ) - ψ / 8 ≤ C) (hψ : 24 * C + 8 * Real.log 8 ≤ ψ) :
    1 / (1 - Real.exp (-(σ ^ 3 / 4))) ^ 2 ≤ Real.exp ψ := by
  have hb0 : 0 < σ ^ 3 / 4 := by positivity
  have h1 : σ ^ 3 / 8 ≤ 1 - Real.exp (-(σ ^ 3 / 4)) := by
    have h := BatchedBandits.min_div_two_le_one_sub_exp_neg hb0.le
    rw [min_eq_left (by linarith [pow_le_one₀ (n := 3) hσ.le hσ1])] at h
    linarith
  calc 1 / (1 - Real.exp (-(σ ^ 3 / 4))) ^ 2 ≤ 1 / (σ ^ 3 / 8) ^ 2 := by gcongr
    _ = Real.exp (6 * Real.log (1 / σ) + 2 * Real.log 8) := by
        rw [Real.exp_add, show 6 * Real.log (1 / σ) = (6 : ℕ) * Real.log (1 / σ) by norm_num,
          show 2 * Real.log 8 = (2 : ℕ) * Real.log 8 by norm_num, Real.exp_natCast_mul,
          Real.exp_natCast_mul, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
        field_simp
    _ ≤ Real.exp ψ := Real.exp_le_exp.2 (by linarith)

/-- [INC-P016, proof of Lemma `lem:opt`, Step 3] At the round `2^j`, `j ≥ 2`, the bound of Step 2
with the rate `δ⁺` is at most `1 / (2^j (j log 2)²)`, as soon as the bonus absorbs the precision. -/
lemma mul_exp_neg_cappedRate_le {ψ : ℕ → ℝ} {M : ℕ → ℕ} {j : ℕ} (hj : 2 ≤ j) {c : ℝ} (hc : 0 < c)
    (h : 1 / c ^ 2 ≤ Real.exp (ψ (M (2 ^ j)))) :
    1 / c ^ (M (2 ^ j) + 1) * (Real.exp (-cappedRate ψ M (2 ^ j)) * (1 / c ^ (M (2 ^ j) + 1))) ≤
      1 / (2 ^ j * (j * Real.log 2) ^ 2) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2j : ((2 ^ j : ℕ) : ℝ) = 2 ^ j := by push_cast; rfl
  have h3 : (3 : ℝ) ≤ 2 ^ j := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ j := pow_le_pow_right₀ one_le_two hj
    linarith
  have hrate : Real.exp (-cappedRate ψ M (2 ^ j)) = 1 / (2 ^ j * (j * Real.log 2) ^ 2) *
      Real.exp (-(((M (2 ^ j) + 1 : ℕ) : ℝ) * ψ (M (2 ^ j)))) := by
    rw [cappedRate, h2j, max_eq_left h3, Real.log_pow, neg_add, neg_add, Real.exp_add, Real.exp_add]
    have e1 : Real.exp (-(j * Real.log 2)) = 1 / 2 ^ j := by
      rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log two_pos, one_div]
    have e2 : Real.exp (-(2 * Real.log (j * Real.log 2))) = 1 / (j * Real.log 2) ^ 2 := by
      rw [Real.exp_neg, show 2 * Real.log (j * Real.log 2) = (2 : ℕ) * Real.log (j * Real.log 2) by
        norm_num, Real.exp_natCast_mul, Real.exp_log (by positivity), one_div]
    rw [e1, e2, one_div_mul_one_div]
    push_cast
    rfl
  set m := M (2 ^ j) + 1
  have hpow : 1 / c ^ m * (1 / c ^ m) ≤ Real.exp ((m : ℝ) * ψ (M (2 ^ j))) := by
    rw [Real.exp_natCast_mul]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) h m)
    rw [one_div_mul_one_div, one_div_pow, ← pow_mul, ← pow_add]
    congr 2
    ring
  calc _ = 1 / (2 ^ j * (j * Real.log 2) ^ 2) *
        (Real.exp (-((m : ℝ) * ψ (M (2 ^ j)))) * (1 / c ^ m * (1 / c ^ m))) := by rw [hrate]; ring
    _ ≤ 1 / (2 ^ j * (j * Real.log 2) ^ 2) *
        (Real.exp (-((m : ℝ) * ψ (M (2 ^ j)))) * Real.exp ((m : ℝ) * ψ (M (2 ^ j)))) := by gcongr
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The rate `δ⁺` is nondecreasing. -/
lemma monotoneOn_cappedRate (S : CappedSchedule) :
    MonotoneOn (cappedRate S.bonus S.grid) (Set.Ici 1) := by
  intro s hs t ht hst
  have h1 : (s : ℝ) ≤ t := by exact_mod_cast hst
  have h2 : (1 : ℝ) < Real.log (max (s : ℝ) 3) := (Real.lt_log_iff_exp_lt (by positivity)).2
    (Real.exp_one_lt_three.trans_le (le_max_right _ _))
  have h3 := (P013.isRoundedSchedule_properties
    (.inr ⟨S.bonus, S.isBonus, S.isFastGridSchedule, rfl⟩)).2.2.2.1 hs ht hst
  rw [cappedRate_eq_bonusRate_add, cappedRate_eq_bonusRate_add]
  gcongr

section Block

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- [INC-P016, proof of Lemma `lem:opt`] One arm `i` with `d(ν_i, ν'_i) ≤ L_i`, one block: the
probability that the index of `i` is below `μ_i - σ_t` at some round `t` of the block
`2^j ≤ t < 2^{j+1}` is at most `1 / (2^j (j log 2)²)`, when the bonus of the block is at least
`24 C + 8 log 8`, where `C` bounds the `log (1/σ_t) - ψ(M_t)/8`. -/
lemma lintegral_exists_cappedIndex_lt_le {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    (L : α → ℝ) (S : CappedSchedule) {ν ν' : Kernel α ℝ} (hν : ν ∈ unitBandits α)
    (hν' : ν' ∈ unitBandits α) {i : α} (hd : unitIpm 𝓕 (ν i) (ν' i) ≤ L i) {C : ℝ}
    (hC : ∀ t, 1 ≤ t → Real.log (1 / S.width t) - S.bonus (S.grid t) / 8 ≤ C) {j : ℕ} (hj : 2 ≤ j)
    (hψ : 24 * C + 8 * Real.log 8 ≤ S.bonus (S.grid (2 ^ j))) (T : ℕ)
    {N : SourceSpace α → α → ℕ} (hN : Measurable N) :
    ∫⁻ w, gameMeasure ν' N ν (seededCapped h𝓕 L S w) T
        {x | ∃ t ∈ Set.Ico (2 ^ j) (2 ^ (j + 1)), ∃ ht : t ≤ T,
          cappedIndex 𝓕 L S w t (x.1, Fin.take t ht x.2) i <
            (((ν i)[id] - S.width (2 ^ j) : ℝ) : EReal)} ∂(seedMeasure α) ≤
      ENNReal.ofReal (1 / (2 ^ j * (j * Real.log 2) ^ 2)) := by
  have hν1 : IsMarkovKernel ν := hν.1
  have hν'1 : IsMarkovKernel ν' := hν'.1
  have h1j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  set σ := S.width (2 ^ j) with hσ
  have hσ0 : 0 < σ := S.width_pos _ h1j
  have hσ1 : σ ≤ 1 := S.width_le_one _ h1j
  have hθ : σ / 2 = min σ (σ / 2) := (min_eq_right (by linarith)).symm
  obtain ⟨Λ, -, hmom, hΛ⟩ := P013.exists_sourceCost_rounds (M := S.grid)
    (δ := cappedRate S.bonus S.grid) (l := L i + σ) h𝓕 (measurable_seededCapped h𝓕 L S) (hν.2 i)
    (hν'.2 i) hN ⟨hσ0, hσ1⟩ hσ0 hσ1 (by linarith) hθ (S.isFastGridSchedule.one_le _ h1j)
  refine (hΛ T (Set.Ico (2 ^ j) (2 ^ (j + 1))) (fun t k ↦ L k + S.width t)
    (cappedRate S.bonus S.grid (2 ^ j)) (fun t ht ↦ (S.const_block j t ht.1 ht.2).1)
    (fun t ht ↦ by rw [(S.const_block j t ht.1 ht.2).2])
    fun t ht ↦ monotoneOn_cappedRate S h1j (h1j.trans ht.1) ht.1).trans ?_
  have h2 : 2 * (σ / 2) ^ 3 = σ ^ 3 / 4 := by ring
  rw [h2]
  have hb : 0 < σ ^ 3 / 4 := by positivity
  have hq : 0 < 1 - Real.exp (-(σ ^ 3 / 4)) :=
    sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_iff_pos.2 hb))
  refine (P013.lintegral_ite_add_exp_mul_le hmom
    (P013.one_le_one_div_one_sub_exp_pow _ hb) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_exp_neg_cappedRate_le hj hq
    (one_div_sq_le_exp_bonus hσ0 hσ1 (hC _ h1j) hψ))

end Block

/-- [INC-P016, Lemma `lem:opt`], with a threshold `j₀` that depends on the schedule only: neither on
the instance nor on `K`, `d` and `L`. -/
lemma exists_forall_optimal_index_block_le (S : CappedSchedule) :
    ∃ j₀ : ℕ, 2 ≤ j₀ ∧ ∀ {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
      [MeasurableSingletonClass α] {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ)
      {ν ν' : Kernel α ℝ}, (ν, ν') ∈ unitClosedDriftClass 𝓕 L → ∀ j : ℕ, j₀ ≤ j →
      ∀ (T : ℕ) (N : SourceSpace α → α → ℕ), Measurable N →
        ∫⁻ w, gameMeasure ν' N ν (seededCapped h𝓕 L S w) T
            {x | ∃ (t : ℕ) (ht : t ≤ T), 2 ^ j ≤ t ∧ t < 2 ^ (j + 1) ∧ Fintype.card α ≤ t ∧
              HasLowOptimalIndex 𝓕 L S ν w t (x.1, Fin.take t ht x.2)} ∂(seedMeasure α) ≤
          ENNReal.ofReal (Fintype.card α / (2 ^ j * (j * Real.log 2) ^ 2)) := by
  classical
  obtain ⟨C, hC⟩ := S.bddAbove_width
  replace hC (t : ℕ) (ht : 1 ≤ t) : Real.log (1 / S.width t) - S.bonus (S.grid t) / 8 ≤ C :=
    hC ⟨t, ht, rfl⟩
  obtain ⟨j₁, hj₁⟩ := Filter.eventually_atTop.1
    ((S.isBonus.tendsto_atTop.comp (S.isFastGridSchedule.tendsto_atTop.comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))).eventually_ge_atTop
        (24 * C + 8 * Real.log 8))
  refine ⟨max 2 j₁, le_max_left _ _, fun {α} _ _ _ _ 𝓕 h𝓕 L ν ν' hνν' j hj T N hN ↦ ?_⟩
  obtain ⟨hν, hν', hd⟩ := hνν'
  have hν1 : IsMarkovKernel ν := hν.1
  have hν'1 : IsMarkovKernel ν' := hν'.1
  have hj2 : 2 ≤ j := (le_max_left _ _).trans hj
  set c := 1 / (2 ^ j * (j * Real.log 2) ^ 2)
  -- the event of each arm, on the seed and the game
  set B : α → Set (RoundingSeed α × (Source α × (Fin T → α × ℝ))) := fun i ↦
    {p | ∃ t ∈ Set.Ico (2 ^ j) (2 ^ (j + 1)), ∃ ht : t ≤ T,
      cappedIndex 𝓕 L S p.1 t (p.2.1, Fin.take t ht p.2.2) i <
        (((ν i)[id] - S.width (2 ^ j) : ℝ) : EReal)}
  have hB (i : α) : MeasurableSet (B i) := P013.measurableSet_exists_gridIndex_lt T
    (Set.Ico (2 ^ j) (2 ^ (j + 1))) (fun t k ↦ L k + S.width t) i _
  calc _ ≤ ∫⁻ w, ∑ i, gameMeasure ν' N ν (seededCapped h𝓕 L S w) T {x | (w, x) ∈ B i}
        ∂(seedMeasure α) := by
        refine lintegral_mono fun w ↦ (measure_mono ?_).trans (measure_iUnion_fintype_le _ _)
        rintro x ⟨t, ht, h1, h2, -, i, hi, hU⟩
        refine Set.mem_iUnion.2 ⟨i, t, ⟨h1, h2⟩, ht, ?_⟩
        rw [hi, ← (S.const_block j t h1 h2).2]
        exact hU
    _ = ∑ i, ∫⁻ w, gameMeasure ν' N ν (seededCapped h𝓕 L S w) T {x | (w, x) ∈ B i}
        ∂(seedMeasure α) := lintegral_finsetSum _ fun i _ ↦
          P013.measurable_gameMeasure_section (measurable_seededCapped h𝓕 L S) hN (hB i)
    _ ≤ ∑ _i : α, ENNReal.ofReal c := sum_le_sum fun i _ ↦
        lintegral_exists_cappedIndex_lt_le h𝓕 L S hν hν' (hd i) hC hj2
          (hj₁ j ((le_max_right _ _).trans hj)) T hN
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]

/-- [INC-P016, Lemma `lem:opt`] On the closed class `Θ`, uniformly in the horizon and in the source
sizes, the probability that the index of an optimal arm is below `μ⋆ - σ_t` at some round `t ≥ K` of
the block `2^j ≤ t < 2^{j+1}` is at most `K / (2^j (j log 2)²)` for `j` large. `K ≥ 2` and `L > 0`
are not used (`nolint unusedArguments`: the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem optimal_index_block {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) {L : α → ℝ} (_hL : ∀ k, 0 < L k) (S : CappedSchedule)
    {ν ν' : Kernel α ℝ} (hνν' : (ν, ν') ∈ unitClosedDriftClass 𝓕 L) :
    ∃ j₀ : ℕ, 2 ≤ j₀ ∧ ∀ j : ℕ, j₀ ≤ j →
      ∀ (T : ℕ) (N : SourceSpace α → α → ℕ), Measurable N →
        ∫⁻ w, gameMeasure ν' N ν (seededCapped h𝓕 L S w) T
            {x | ∃ (t : ℕ) (ht : t ≤ T), 2 ^ j ≤ t ∧ t < 2 ^ (j + 1) ∧ Fintype.card α ≤ t ∧
              HasLowOptimalIndex 𝓕 L S ν w t (x.1, Fin.take t ht x.2)} ∂(seedMeasure α) ≤
          ENNReal.ofReal (Fintype.card α / (2 ^ j * (j * Real.log 2) ^ 2)) := by
  obtain ⟨j₀, h2, h⟩ := exists_forall_optimal_index_block_le S
  exact ⟨j₀, h2, h h𝓕 L hνν'⟩

end Incognita.P016
