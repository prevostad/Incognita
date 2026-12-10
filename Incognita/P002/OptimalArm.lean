/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P002.Deviation
public import Incognita.P002.Index
public import Incognita.P002.SourceMoment
public import Incognita.TransferBandits.LawTransferUpper
public import Mathlib.Data.Fin.Tuple.Take

/-! # P002, lem:optimal-arm: the rounds at which the index of the optimal arm is low

Proof of [INC-P002, Lemma (lem:optimal-arm)] (`optimal_arm`) with the paper's constants
`C₁` (lem:source) and `C₂ = ∑_{s ≥ 1} (s + 1)^|S| e^{-s θ κ_{ν_{i⋆}}(θ)}`.

The paper's argument. Fix the source data, and let `q̄'` be the analysis law of lem:source, with
`Λ = N'_{i⋆} KL(ν̂'_{i⋆}, q̄')`. At a round `t ≥ K` with `U_{i⋆}(t) < μ⋆ - ε` and `δ_t > Λ`, a
minimiser `q` of `H(ν̂_{i⋆}(t))` (lem:deviation, the infimum of `KL(ν̂_{i⋆}(t), q)` over the `q`
with `m(q) ≥ μ⋆ - ε` and `d(q, ν_{i⋆}) ≤ η/2`) with `N_{i⋆}(t) H ≤ δ_t - Λ` would make `(q, q̄')`
feasible in the index, of mean at least `μ⋆ - ε`: so `N_{i⋆}(t) H > δ_t - Λ`
(`lt_mul_iInf_vecKL_of_lawIndex_lt`). A union bound over the number of pulls `m ≥ 1` (LMLExplore's
`measure_exists_lt_pullCount_armObs_le`) and lem:deviation give the probability
`e^{-(δ_t - Λ)} C₂`; the rounds with `δ_t ≤ Λ` are at most `e^Λ` (lem:delta), and
`∑_{t=1}^{T-1} e^{-δ_t} ≤ 1 + log log T` (lem:delta):
`E[A_T | source] ≤ e^Λ (1 + C₂ (1 + log log T))`
(`sum_measure_statIndex_lt_le`). Integrating over the source with lem:source (`E e^Λ ≤ C₁`) gives
the lemma.

## Implementation notes

The library's `Incognita.TransferBandits.sum_measure_statIndex_le_le` proves the bound for the event
`U_{i⋆}(t) ≤ μ⋆ - ε` (as the library's decomposition needs), with the level `ε / 2`, Pinsker's rate
and an extra factor `e`; the frozen statement has the strict event of the paper, so the paper's
argument is done here, with the minimiser of `H` (attained for every nonnegative vector,
`exists_mem_vecKL_eq_iInf_of_nonneg`, as the empirical vector of `0` pulls is `0`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P002

variable {S : Finset ℝ} {𝓕 : Set (S → ℝ)}

/-- The infimum `H(r)` of lem:deviation, of `KL(r, q)` over the `q ∈ 𝒫_S` with
`m(q) ≥ m(p) - ε` and `d(q, p) ≤ ϱ`, is attained for every nonnegative vector `r`. -/
lemma exists_mem_vecKL_eq_iInf_of_nonneg (h𝓕 : IsTestClass 𝓕) {p r : S → ℝ}
    (hp : p ∈ probVecs S) (hr : ∀ y, 0 ≤ r y) {ε ϱ : ℝ} (hε : 0 ≤ ε) (hϱ : 0 ≤ ϱ) :
    ∃ q ∈ {q ∈ probVecs S | vecMean p - ε ≤ vecMean q ∧ ipm 𝓕 q p ≤ ϱ},
      vecKL r q = ⨅ q' ∈ {q ∈ probVecs S | vecMean p - ε ≤ vecMean q ∧ ipm 𝓕 q p ≤ ϱ},
        vecKL r q' := by
  set C : Set (S → ℝ) := {q ∈ probVecs S | vecMean p - ε ≤ vecMean q ∧ ipm 𝓕 q p ≤ ϱ}
  have hC_comp : IsCompact C := isCompact_probVecs.inter_right <|
    (isClosed_le continuous_const continuous_vecMean).inter
      (isClosed_le ((continuous_ipm h𝓕).comp (continuous_id.prodMk continuous_const))
        continuous_const)
  have hC_ne : C.Nonempty := ⟨p, hp, by linarith, by rw [ipm_self]; exact hϱ⟩
  obtain ⟨q, hq, hmin⟩ := hC_comp.exists_isMinOn hC_ne
    ((continuousOn_vecKL_of_nonneg hr).mono fun _ hq ↦ hq.1)
  exact ⟨q, hq, le_antisymm (le_iInf₂ fun q' hq' ↦ hmin hq') (biInf_le _ hq)⟩

/-- **The optimal arm, Steps 1–2** [INC-P002, proof of lem:optimal-arm], pathwise, with the paper's
strict event. Let `p ∈ 𝒫_S` (the law of `i⋆`), `q' ∈ 𝒫_S` with `d(p, q') ≤ l - ϱ` and
`n' KL(r', q') ≤ Λ`. If the index computed from `n` pulls with empirical vector `r ≥ 0` is
strictly below `m(p) - ε` and `δ > Λ`, then `n H(r) > δ - Λ`, where `H(r)` is the infimum of
`KL(r, q)` over the `q ∈ 𝒫_S` with `m(q) ≥ m(p) - ε` and `d(q, p) ≤ ϱ`. -/
lemma lt_mul_iInf_vecKL_of_lawIndex_lt (h𝓕 : IsTestClass 𝓕) {p q' r r' : S → ℝ}
    (hp : p ∈ probVecs S) (hq' : q' ∈ probVecs S) (hr : ∀ y, 0 ≤ r y) {l ε ϱ Λ δ : ℝ}
    (hε : 0 ≤ ε) (hϱ : 0 ≤ ϱ) (hd : ipm 𝓕 p q' ≤ l - ϱ) (hΛ : 0 ≤ Λ) (hδ : Λ < δ) {n n' : ℕ}
    (hsrc : (n' : ℝ≥0∞) * vecKL r' q' ≤ ENNReal.ofReal Λ)
    (hU : lawIndex 𝓕 l n r n' r' δ < ((vecMean p - ε : ℝ) : EReal)) :
    ENNReal.ofReal (δ - Λ) <
      n * ⨅ q ∈ {q ∈ probVecs S | vecMean p - ε ≤ vecMean q ∧ ipm 𝓕 q p ≤ ϱ}, vecKL r q := by
  by_contra hcon
  push Not at hcon
  obtain ⟨q, hqC, hq⟩ := exists_mem_vecKL_eq_iInf_of_nonneg h𝓕 hp hr hε hϱ
  rw [← hq] at hcon
  -- the pair `(q, q')` is feasible in the index
  have hfeas : (q, q') ∈ {pr : (S → ℝ) × (S → ℝ) | pr.1 ∈ probVecs S ∧ pr.2 ∈ probVecs S ∧
      ipm 𝓕 pr.1 pr.2 ≤ l ∧ (n : ℝ≥0∞) * vecKL r pr.1 + (n' : ℝ≥0∞) * vecKL r' pr.2 ≤
        ENNReal.ofReal δ} := by
    refine ⟨hqC.1, hq', ?_, ?_⟩
    · linarith [ipm_triangle h𝓕 q p q', hqC.2.2]
    · calc (n : ℝ≥0∞) * vecKL r q + (n' : ℝ≥0∞) * vecKL r' q'
      _ ≤ ENNReal.ofReal (δ - Λ) + ENNReal.ofReal Λ := add_le_add hcon hsrc
      _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by linarith) hΛ, sub_add_cancel]
  have hge : ((vecMean q : ℝ) : EReal) ≤ lawIndex 𝓕 l n r n' r' δ :=
    le_sSup ⟨(q, q'), hfeas, rfl⟩
  have := hge.trans_lt hU
  rw [EReal.coe_lt_coe_iff] at this
  linarith [hqC.2.1]

/-- The constant `C₂ = ∑_{s ≥ 1} (s + 1)^|S| e^{-s θ κ_p(θ)}` of lem:optimal-arm is finite for
`p ∈ 𝒫_S` and `θ > 0`: `κ_p(θ) ≥ θ² / 2` (Pinsker, `ofReal_sq_div_two_le_tvRate`). -/
lemma tsum_add_one_pow_mul_ereal_exp_mul_tvRate_lt_top {p : S → ℝ} (hp : p ∈ probVecs S)
    {θ : ℝ} (hθ : 0 < θ) :
    (∑' s : ℕ, ((s : ℝ≥0∞) + 1 + 1) ^ S.card *
      EReal.exp (-((((s : ℝ≥0∞) + 1) * ENNReal.ofReal θ * tvRate p θ : ℝ≥0∞) : EReal))) < ∞ := by
  set c : ℝ := θ * (θ ^ 2 / 2)
  have hc : 0 < c := by positivity
  set g : ℕ → ℝ≥0∞ := fun m ↦ ((m : ℝ≥0∞) + 1) ^ S.card * ENNReal.ofReal (Real.exp (-(m * c)))
  have hle : (∑' s : ℕ, ((s : ℝ≥0∞) + 1 + 1) ^ S.card *
      EReal.exp (-((((s : ℝ≥0∞) + 1) * ENNReal.ofReal θ * tvRate p θ : ℝ≥0∞) : EReal))) ≤
      ∑' s : ℕ, g (s + 1) := by
    refine tsum_le_tsum fun s ↦ ?_
    simp only [g, Nat.cast_add, Nat.cast_one]
    gcongr
    have hpin : ENNReal.ofReal (((s : ℝ) + 1) * c) ≤
        ((s : ℝ≥0∞) + 1) * ENNReal.ofReal θ * tvRate p θ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one, ENNReal.ofReal_mul hθ.le, ← mul_assoc]
      gcongr
      exact ofReal_sq_div_two_le_tvRate hp hθ.le
    calc EReal.exp (-((((s : ℝ≥0∞) + 1) * ENNReal.ofReal θ * tvRate p θ : ℝ≥0∞) : EReal))
        ≤ EReal.exp (-((ENNReal.ofReal (((s : ℝ) + 1) * c) : ℝ≥0∞) : EReal)) :=
          EReal.exp_monotone (EReal.neg_le_neg_iff.2
            (EReal.coe_ennreal_le_coe_ennreal_iff.2 hpin))
      _ = ENNReal.ofReal (Real.exp (-(((s : ℝ) + 1) * c))) := by
          rw [ereal_exp_neg_coe_ennreal_eq ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (by positivity)]
  exact hle.trans_lt ((tsum_comp_le_tsum_of_injective (add_left_injective 1) g).trans_lt
    (tsum_add_one_pow_mul_exp_neg_ne_top S.card hc).lt_top)

section Run

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {L : α → ℝ} {s : Source α} {ν : Kernel α ℝ} [IsMarkovKernel ν]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {alg : Algorithm Unit α ℝ} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ}

omit [Fintype α] in
/-- **The optimal arm, one round** [INC-P002, proof of lem:optimal-arm, Step 3]. Along a run of any
algorithm against the bandit `ν` on `S`, for a fixed source data `s`, let `i` be an arm,
`p = ν_i`, and `q' ∈ 𝒫_S` with `d(p, q') ≤ L_i - ϱ` and `N'_i KL(ν̂'_i, q') ≤ Λ`. At a round
`t` with `δ_t > Λ`, the probability that the index of `i` is strictly below `m(p) - ε` is at most
`e^{-(δ_t - Λ)} C₂`, `C₂ = ∑_{s ≥ 1} (s + 1)^|S| e^{-s θ κ_p(θ)}`, `θ = min (ε, ϱ)`. -/
lemma measure_statIndex_lt_le [Countable α] (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card)
    (h𝓕 : IsTestClass 𝓕) (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P) {i : α}
    (hνi : ν i (↑S : Set ℝ)ᶜ = 0) {ε ϱ Λ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hϱ : 0 < ϱ)
    (hϱ1 : ϱ ≤ 1) {q' : S → ℝ} (hq' : q' ∈ probVecs S)
    (hd : ipm 𝓕 (lawVec S (ν i)) q' ≤ L i - ϱ) (hΛ : 0 ≤ Λ)
    (hsrc : (s.1 i : ℝ≥0∞) * vecKL (empVec (fun z : S ↦ ∑ j ∈ range (s.1 i),
      if s.2 i j = (z : ℝ) then 1 else 0) (s.1 i)) q' ≤ ENNReal.ofReal Λ) {t : ℕ}
    (hδ : Λ < explorationRate t) :
    P {ω | statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) i <
        ((vecMean (lawVec S (ν i)) - ε : ℝ) : EReal)} ≤
      ENNReal.ofReal (Real.exp (-(explorationRate t - Λ))) *
        ∑' m : ℕ, ((m : ℝ≥0∞) + 1 + 1) ^ S.card *
          EReal.exp (-((((m : ℝ≥0∞) + 1) * ENNReal.ofReal (min ε ϱ) *
            tvRate (lawVec S (ν i)) (min ε ϱ) : ℝ≥0∞) : EReal)) := by
  classical
  set p := lawVec S (ν i) with hp_def
  have hp : p ∈ probVecs S := lawVec_mem_probVecs hνi
  set C := {q ∈ probVecs S | vecMean p - ε ≤ vecMean q ∧ ipm 𝓕 q p ≤ ϱ} with hC
  set u := explorationRate t - Λ with hu
  set D : (m : ℕ) → (Fin m → ℝ) → Prop := fun m y ↦ ENNReal.ofReal u <
    m * ⨅ q ∈ C, vecKL (empVec (fun z : S ↦ ∑ j, if y j = (z : ℝ) then 1 else 0) m) q with hD
  set g : ℕ → ℝ≥0∞ := fun m ↦ ((m : ℝ≥0∞) + 1 + 1) ^ S.card *
    EReal.exp (-((((m : ℝ≥0∞) + 1) * ENNReal.ofReal (min ε ϱ) * tvRate p (min ε ϱ) : ℝ≥0∞) :
      EReal)) with hg
  calc P {ω | statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) i <
        ((vecMean p - ε : ℝ) : EReal)}
  _ ≤ P {ω | ∃ t' < t + 1, D (pullCount A i t' ω) (LMLExplore.armObs A R i t' ω)} := by
    refine measure_mono fun ω hω ↦ ⟨t, lt_add_one t, ?_⟩
    rw [Set.mem_ofPred_eq] at hω
    simp only [statIndex] at hω
    have hdev := lt_mul_iInf_vecKL_of_lawIndex_lt h𝓕 hp hq'
      (fun y ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hε.le hϱ.le hd hΛ hδ
      (by simpa [lawStat, sourceCount] using hsrc) hω
    simp only [lawStat, onlineCount_histPairs_history] at hdev
    simp only [hD]
    convert hdev using 5
    congr 2
    funext z
    convert (sum_ite_histPairs_history i t ω z).symm
  _ ≤ Bandits.streamMeasure ν {x | ∃ m < t + 1, D m fun j ↦ x j i} :=
    LMLExplore.measure_exists_lt_pullCount_armObs_le h i (t + 1) D
  _ ≤ ∑ m ∈ range (t + 1), Bandits.streamMeasure ν {x | D m fun j ↦ x j i} := by
    refine le_trans (measure_mono fun x hx ↦ ?_) (measure_biUnion_finset_le _ _)
    obtain ⟨m, hm, hx⟩ := hx
    exact Set.mem_biUnion (mem_range.2 hm) hx
  _ = ∑ m ∈ range t, Bandits.streamMeasure ν {x | D (m + 1) fun j ↦ x j i} := by
    rw [sum_range_succ']
    have h0 : {x : ℕ → α → ℝ | D 0 fun j ↦ x j i} = ∅ := by
      ext x
      simp [hD]
    rw [h0, measure_empty, add_zero]
  _ ≤ ∑ m ∈ range t, ENNReal.ofReal (Real.exp (-u)) * g m := by
    refine sum_le_sum fun m _ ↦ ?_
    have hdev := (deviation hS hS2 h𝓕 (μ := Bandits.streamMeasure ν) (P := ν i) hνi
      (X := fun j x ↦ x j i) (fun j ↦ by fun_prop)
      (fun j ↦ (Bandits.hasLaw_eval_eval_streamMeasure ν j i).map_eq)
      (Bandits.iIndepFun_eval_streamMeasure'' ν i) hε hε1 hϱ hϱ1).2 (m + 1) (by omega) u
      (by linarith)
    refine le_of_eq_of_le ?_ (hdev.trans_eq ?_)
    · simp only [hD, hC, hp_def, Finset.sum_range]
    · simp only [hg, Nat.cast_add, Nat.cast_one]
      ring
  _ ≤ ENNReal.ofReal (Real.exp (-u)) * ∑' m, g m := by
    rw [← mul_sum]
    gcongr
    exact _root_.sum_le_tsum _

/-- **The optimal arm, for a fixed source sample** [INC-P002, lem:optimal-arm, the paper's
`E[A_T | source] ≤ e^Λ (1 + C₂ (1 + log log T))`]: under the hypotheses of
`measure_statIndex_lt_le` and for `T ≥ 3`, the expected number of rounds `t ∈ [K, T)` at which
the index of `i` is strictly below `m(ν_i) - ε` is at most `e^Λ (1 + C₂ (1 + log log T))`. -/
lemma sum_measure_statIndex_lt_le [Nonempty α] (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1)
    (hS2 : 2 ≤ S.card) (h𝓕 : IsTestClass 𝓕) (h : IsAlgEnvSeq O A R alg (Environment.bandit ν) P)
    {i : α} (hνi : ν i (↑S : Set ℝ)ᶜ = 0) {ε ϱ Λ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hϱ : 0 < ϱ)
    (hϱ1 : ϱ ≤ 1) {q' : S → ℝ} (hq' : q' ∈ probVecs S)
    (hd : ipm 𝓕 (lawVec S (ν i)) q' ≤ L i - ϱ) (hΛ : 0 ≤ Λ)
    (hsrc : (s.1 i : ℝ≥0∞) * vecKL (empVec (fun z : S ↦ ∑ j ∈ range (s.1 i),
      if s.2 i j = (z : ℝ) then 1 else 0) (s.1 i)) q' ≤ ENNReal.ofReal Λ) {T : ℕ} (hT : 3 ≤ T) :
    ∑ t ∈ Ico (Fintype.card α) T, P {ω |
      statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) i <
        ((vecMean (lawVec S (ν i)) - ε : ℝ) : EReal)} ≤
    ENNReal.ofReal (Real.exp Λ) * (1 + (∑' m : ℕ, ((m : ℝ≥0∞) + 1 + 1) ^ S.card *
      EReal.exp (-((((m : ℝ≥0∞) + 1) * ENNReal.ofReal (min ε ϱ) *
        tvRate (lawVec S (ν i)) (min ε ϱ) : ℝ≥0∞) : EReal))) *
      (1 + ENNReal.ofReal (Real.log (Real.log T)))) := by
  set C₂ := ∑' m : ℕ, ((m : ℝ≥0∞) + 1 + 1) ^ S.card *
    EReal.exp (-((((m : ℝ≥0∞) + 1) * ENNReal.ofReal (min ε ϱ) *
      tvRate (lawVec S (ν i)) (min ε ϱ) : ℝ≥0∞) : EReal)) with hC₂
  set E : ℕ → Set Ω := fun t ↦ {ω |
    statIndex 𝓕 L t (lawStat S t (s, histPairs (history O A R t ω))) i <
      ((vecMean (lawVec S (ν i)) - ε : ℝ) : EReal)} with hE
  have hround (t : ℕ) : P (E t) ≤ (if explorationRate t ≤ Λ then 1 else 0) +
      ENNReal.ofReal (Real.exp Λ) * ENNReal.ofReal (Real.exp (-explorationRate t)) * C₂ := by
    by_cases hδ : explorationRate t ≤ Λ
    · simp only [hδ, ite_true]
      exact prob_le_one.trans le_self_add
    simp only [hδ, ite_false, zero_add]
    refine (measure_statIndex_lt_le hS hS2 h𝓕 h hνi hε hε1 hϱ hϱ1 hq' hd hΛ hsrc
      (not_le.1 hδ)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  have hK : 1 ≤ Fintype.card α := Fintype.card_pos
  have hlogT : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h3 : (3 : ℝ) ≤ T := by exact_mod_cast hT
    linarith [Real.exp_one_lt_d9]
  have hll : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hlogT
  calc ∑ t ∈ Ico (Fintype.card α) T, P (E t)
  _ ≤ ∑ t ∈ Ico (Fintype.card α) T, ((if explorationRate t ≤ Λ then 1 else 0) +
      ENNReal.ofReal (Real.exp Λ) * ENNReal.ofReal (Real.exp (-explorationRate t)) * C₂) :=
    sum_le_sum fun t _ ↦ hround t
  _ ≤ ENNReal.ofReal (Real.exp Λ) +
      ENNReal.ofReal (Real.exp Λ) * ENNReal.ofReal (1 + Real.log (Real.log T)) * C₂ := by
    rw [sum_add_distrib]
    refine add_le_add ?_ ?_
    · -- at most `e^Λ` rounds `t ≥ 1` have `δ_t ≤ Λ` (lem:delta)
      rw [← sum_filter, sum_const, nsmul_one]
      have hsub : {t ∈ Ico (Fintype.card α) T | explorationRate t ≤ Λ} ⊆
          {t ∈ Icc 1 T | explorationRate t ≤ Λ} :=
        filter_subset_filter _ fun t ht ↦
          mem_Icc.2 ⟨hK.trans (mem_Ico.1 ht).1, (mem_Ico.1 ht).2.le⟩
      calc (#{t ∈ Ico (Fintype.card α) T | explorationRate t ≤ Λ} : ℝ≥0∞)
      _ ≤ (#{t ∈ Icc 1 T | explorationRate t ≤ Λ} : ℝ≥0∞) := by
        exact_mod_cast card_le_card hsub
      _ = ENNReal.ofReal (#{t ∈ Icc 1 T | explorationRate t ≤ Λ} : ℝ) :=
        (ENNReal.ofReal_natCast _).symm
      _ ≤ ENNReal.ofReal (Real.exp Λ) := ENNReal.ofReal_le_ofReal (card_explorationRate_le Λ T)
    · -- `∑_{t=1}^{T-1} e^{-δ_t} ≤ 1 + log log T` (lem:delta)
      rw [← sum_mul, ← mul_sum,
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
      gcongr
      exact (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left hK)
        fun _ _ _ ↦ (Real.exp_pos _).le).trans (sum_exp_neg_explorationRate_le hT)
  _ = ENNReal.ofReal (Real.exp Λ) * (1 + C₂ * (1 + ENNReal.ofReal (Real.log (Real.log T)))) := by
    rw [ENNReal.ofReal_add zero_le_one hll, ENNReal.ofReal_one]
    ring

end Run

/-- [INC-P002, Lemma `lem:optimal-arm`] For every admissible `ε`, `C₂ < ∞` and, for every `T ≥ 3`
and every sequence of source sizes, `E A_T ≤ C₁ (1 + C₂ (1 + log log T))`. Source by source
(a section of the learner), `E[A_T | source] ≤ e^Λ (1 + C₂ (1 + log log T))` with
`Λ = N'_{i⋆} KL(ν̂'_{i⋆}, q̄')` (`sum_measure_statIndex_lt_le`, with `ϱ = η / 2`), then
`E e^Λ ≤ C₁` (lem:source, `source_moment`). `K ≥ 2`, `L > 0`, `μ_a < μ⋆` and `ε < μ⋆ - μ_a` are not
used (`nolint unusedArguments`: the signature is fixed by the frozen statement). -/
@[nolint unusedArguments]
theorem optimal_arm
    {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (_hK : 2 ≤ Fintype.card α) {S : Finset ℝ}
    (hS : ∀ y ∈ S, y ∈ Set.Icc (0 : ℝ) 1) (hS2 : 2 ≤ S.card) {𝓕 : Set (S → ℝ)}
    (h𝓕 : IsTestClass 𝓕) {L : α → ℝ} (_hL : ∀ k, 0 < L k)
    {ν ν' : Kernel α ℝ} (hν : ν ∈ supportBandits S α) (hν' : ν' ∈ supportBandits S α)
    {i : α} (hi : (ν i)[id] = bestMean ν)
    (hid : ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) < L i)
    {a : α} (_ha : (ν a)[id] < bestMean ν)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (_hεa : ε < bestMean ν - (ν a)[id]) :
    let η : ℝ := min 1 (L i - ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)))
    let θ : ℝ := min ε (η / 2)
    let C₁ : ℝ≥0∞ := 1 + ⨆ m : ℕ, ((m : ℝ≥0∞) + 1) ^ S.card *
      EReal.exp (-(((m : ℝ≥0∞) * ENNReal.ofReal (η / 2) *
        tvRate (lawVec S (ν' i)) (η / 2) : ℝ≥0∞) : EReal))
    let C₂ : ℝ≥0∞ := ∑' s : ℕ, ((s : ℝ≥0∞) + 1 + 1) ^ S.card *
      EReal.exp (-((((s : ℝ≥0∞) + 1) * ENNReal.ofReal θ * tvRate (lawVec S (ν i)) θ : ℝ≥0∞) :
        EReal))
    C₂ < ∞ ∧ ∀ (N' : ℕ → α → ℕ) (T : ℕ), 3 ≤ T →
      ∫⁻ x, ((Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧
          statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) i <
            ((bestMean ν - ε : ℝ) : EReal)).card : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize (N' T)) ν (klucbLawTransfer 𝓕 L) T) ≤
      C₁ * (1 + C₂ * (1 + ENNReal.ofReal (Real.log (Real.log T)))) := by
  intro η θ C₁ C₂
  classical
  obtain ⟨hνm, hνS⟩ := hν
  obtain ⟨hν'm, hν'S⟩ := hν'
  have hη0 : 0 < η := lt_min one_pos (sub_pos.2 hid)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηL : ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)) ≤ L i - η := by
    have := min_le_right 1 (L i - ipm 𝓕 (lawVec S (ν i)) (lawVec S (ν' i)))
    linarith
  have hθ : 0 < θ := lt_min hε (half_pos hη0)
  have hp : lawVec S (ν i) ∈ probVecs S := lawVec_mem_probVecs (hνS i)
  refine ⟨tsum_add_one_pow_mul_ereal_exp_mul_tvRate_lt_top hp hθ, fun N' T hT ↦ ?_⟩
  set n := N' T with hn_def
  set c : EReal := ((bestMean ν - ε : ℝ) : EReal) with hc
  set K : ℝ≥0∞ := 1 + C₂ * (1 + ENNReal.ofReal (Real.log (Real.log T))) with hK_def
  have hK : K ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top
      (tsum_add_one_pow_mul_ereal_exp_mul_tvRate_lt_top hp hθ).ne ?_⟩
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
  have hmi : vecMean (lawVec S (ν i)) = bestMean ν :=
    (integral_id_eq_vecMean (hνS i)).symm.trans hi
  -- the analysis law `q̄'` and the exponential moment of lem:source
  set p' := lawVec S (ν' i) with hp'_def
  have hp' : p' ∈ probVecs S := lawVec_mem_probVecs (hν'S i)
  set ph : SourceSpace α → S → ℝ := fun ω ↦
    empVec (fun y : S ↦ ∑ j ∈ range (n i), if ω.2 i j = (y : ℝ) then 1 else 0) (n i) with hph
  set qbar : SourceSpace α → S → ℝ := fun ω ↦
    if n i = 0 then p'
    else if ipm 𝓕 (ph ω) p' ≤ η / 2 then ph ω
    else (1 - η / 2) • p' + (η / 2) • ph ω with hqbar_def
  set Λ : SourceSpace α → ℝ≥0∞ := fun ω ↦ (n i : ℝ≥0∞) * vecKL (ph ω) (qbar ω) with hΛ_def
  obtain ⟨hqbar, hmom, -⟩ := source_moment hS hS2 h𝓕 (μ := sourceMeasure ν') (P := ν' i)
    (hν'S i) (X := fun j ω ↦ ω.2 i j) (fun j ↦ by fun_prop)
    (fun j ↦ map_eval_sourceMeasure ν' i j) (iIndepFun_stack_sourceMeasure ν' i) hη0 hη1 (n i)
  -- the events `A_T` counts, on the law of the game
  set G : Fin T → Set (Source α × (Fin T → α × ℝ)) := fun t ↦ {x | Fintype.card α ≤ (t : ℕ) ∧
    statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) i < c} with hG_def
  have hGm (t : Fin T) : MeasurableSet (G t) := by
    let f : Source α × (Fin T → α × ℝ) → (α → ℕ) × (α → S → ℕ) × (α → ℕ) × (α → S → ℕ) :=
      fun x ↦ lawStat S t (x.1, Fin.take t t.isLt.le x.2)
    have hf : Measurable f := (measurable_lawStat S t).comp (measurable_fst.prodMk
      ((Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.castLE t.isLt.le j)).comp
        measurable_snd))
    exact (Set.to_countable {z | Fintype.card α ≤ (t : ℕ) ∧ statIndex 𝓕 L t z i < c}).measurableSet
      |>.preimage hf
  set F : Source α × (Fin T → α × ℝ) → ℝ≥0∞ := fun x ↦ ∑ t : Fin T,
    (G t).indicator (1 : Source α × (Fin T → α × ℝ) → ℝ≥0∞) x with hF_def
  have hcard (x : Source α × (Fin T → α × ℝ)) :
      ((Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧
          statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) i < c).card : ℝ≥0∞) =
        F x := by
    rw [hF_def, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    simp only [Set.indicator_apply, hG_def, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> simp
  have hFm : Measurable F :=
    Finset.measurable_sum _ fun t _ ↦ measurable_one.indicator (hGm t)
  -- the bound at a source sample, almost surely
  have hpt : ∀ᵐ ω ∂(sourceMeasure ν'), ∫⁻ h, F (sourceData (constSize n) ω, h)
      ∂(onlineKernel (klucbLawTransfer 𝓕 L) ν T (sourceData (constSize n) ω))
        ≤ EReal.exp ((Λ ω : ℝ≥0∞) : EReal) * K := by
    filter_upwards [hqbar, ae_forall_mem_lawVec_pos (hν'S i) (X := fun j ω ↦ ω.2 i j)
      (μ := sourceMeasure ν') (fun j ↦ by fun_prop) (fun j ↦ map_eval_sourceMeasure ν' i j)]
      with ω hqω hω
    -- an infinite `Λ` gives nothing to prove
    rcases eq_or_ne (Λ ω) ∞ with hΛtop | hΛtop
    · rw [hΛtop, EReal.coe_ennreal_top, EReal.exp_top, ENNReal.top_mul
        (ne_of_gt (lt_of_lt_of_le one_pos le_self_add))]
      exact le_top
    set lam := (Λ ω).toReal with hlam
    have hlam0 : 0 ≤ lam := ENNReal.toReal_nonneg
    have hexp : EReal.exp ((Λ ω : ℝ≥0∞) : EReal) = ENNReal.ofReal (Real.exp lam) := by
      have h1 : ((Λ ω : ℝ≥0∞) : EReal) = ((lam : ℝ) : EReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hΛtop]
        rw [EReal.coe_ennreal_ofReal, max_eq_left hlam0]
      rw [h1, EReal.exp_coe]
    rw [hexp]
    -- `q̄'` is a law within `L_i - η / 2` of `ν_i`
    have hph : n i ≠ 0 → ph ω ∈ probVecs S := fun hn ↦
      empVec_mem_probVecs hn fun j ↦ (hω j).imp fun _ h ↦ h.1
    have hqbar_mem : qbar ω ∈ probVecs S := by
      simp only [hqbar_def]
      split_ifs with hn hd
      · exact hp'
      · exact hph hn
      · exact smul_add_smul_mem_probVecs hp' (hph hn) (by positivity) (by linarith)
    have hcomm : ipm 𝓕 p' (qbar ω) = ipm 𝓕 (qbar ω) p' := by
      refine iSup_congr fun f ↦ ?_
      rw [← abs_neg, ← sum_neg_distrib]
      exact congrArg _ (sum_congr rfl fun y _ ↦ by ring)
    have hd : ipm 𝓕 (lawVec S (ν i)) (qbar ω) ≤ L i - η / 2 := by
      linarith [ipm_triangle h𝓕 (lawVec S (ν i)) p' (qbar ω)]
    -- the section of the learner at the source data
    set s := sourceData (constSize n) ω with hs
    obtain ⟨alg, halg⟩ := exists_algorithm_section (klucbLawTransfer 𝓕 L) s
    have hseq := IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)
    have hsrcvec : (fun z : S ↦ ∑ j ∈ range (s.1 i), if s.2 i j = (z : ℝ) then 1 else 0) =
        fun z : S ↦ ∑ j ∈ range (n i), if ω.2 i j = (z : ℝ) then 1 else 0 := by
      funext z
      refine sum_congr rfl fun j hj ↦ ?_
      simp [hs, sourceData_constSize, mem_range.1 hj]
    have hsrc : (s.1 i : ℝ≥0∞) * vecKL (empVec (fun z : S ↦ ∑ j ∈ range (s.1 i),
        if s.2 i j = (z : ℝ) then 1 else 0) (s.1 i)) (qbar ω) ≤ ENNReal.ofReal lam := by
      rw [hsrcvec, hlam, ENNReal.ofReal_toReal hΛtop]
      exact le_rfl
    have hopt := sum_measure_statIndex_lt_le (L := L) (s := s) hS hS2 h𝓕 hseq (hνS i) hε hε1
      (half_pos hη0) (by linarith) hqbar_mem hd hlam0 hsrc hT
    rw [hmi] at hopt
    -- the expected count is the sum of the probabilities of the rounds
    set E : ℕ → Set (ℕ → Round Unit α ℝ) := fun t ↦ {ω' | statIndex 𝓕 L t (lawStat S t
      (s, histPairs (history IT.obs IT.action IT.feedback t ω'))) i < c} with hE
    have hEm (t : ℕ) : MeasurableSet (E t) :=
      measurableSet_lt (measurable_statIndex_history hseq t i) measurable_const
    have hsum (ω' : ℕ → Round Unit α ℝ) : F (s, histPairs (IT.hist T ω')) =
        ∑ t ∈ Ico (Fintype.card α) T, (E t).indicator (1 : (ℕ → Round Unit α ℝ) → ℝ≥0∞) ω' := by
      calc F (s, histPairs (IT.hist T ω'))
      _ = ∑ t : Fin T, (fun m : ℕ ↦ if Fintype.card α ≤ m then (E m).indicator
          (1 : (ℕ → Round Unit α ℝ) → ℝ≥0∞) ω' else 0) t := by
        refine sum_congr rfl fun t _ ↦ ?_
        by_cases htK : Fintype.card α ≤ (t : ℕ)
        · simp only [htK, ite_true, Set.indicator_apply, hG_def, hE, Set.mem_ofPred_eq, true_and]
          rfl
        · simp [htK, hG_def]
      _ = ∑ m ∈ range T, if Fintype.card α ≤ m then (E m).indicator
          (1 : (ℕ → Round Unit α ℝ) → ℝ≥0∞) ω' else 0 :=
        Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ if Fintype.card α ≤ m then (E m).indicator
          (1 : (ℕ → Round Unit α ℝ) → ℝ≥0∞) ω' else 0) T
      _ = _ := by
        rw [← sum_filter]
        congr 1
        ext m
        simp only [mem_filter, mem_range, mem_Ico]
        omega
    have hQ : Measurable fun ω' : ℕ → Round Unit α ℝ ↦ histPairs (IT.hist T ω') :=
      (measurable_histPairs T).comp (IT.measurable_hist T)
    rw [onlineKernel_apply_eq_map_trajMeasure _ ν s alg halg T,
      lintegral_map (f := fun h ↦ F (s, h)) (hFm.comp measurable_prodMk_left) hQ]
    simp_rw [hsum]
    rw [lintegral_finsetSum _ fun t _ ↦ measurable_one.indicator (hEm t)]
    simp only [lintegral_indicator_one (hEm _)]
    exact hopt
  -- integrate over the source space, with lem:source
  calc ∫⁻ x, ((Finset.univ.filter fun t : Fin T ↦ Fintype.card α ≤ (t : ℕ) ∧
          statIndex 𝓕 L t (lawStat S t (x.1, Fin.take t t.isLt.le x.2)) i < c).card : ℝ≥0∞)
        ∂(gameMeasure ν' (constSize n) ν (klucbLawTransfer 𝓕 L) T)
  _ = ∫⁻ s, ∫⁻ h, F (s, h)
        ∂(onlineKernel (klucbLawTransfer 𝓕 L) ν T s) ∂(sourceLaw ν' (constSize n)) := by
    simp_rw [hcard]
    rw [gameMeasure, Measure.lintegral_compProd hFm]
  _ ≤ ∫⁻ ω, ∫⁻ h, F (sourceData (constSize n) ω, h)
        ∂(onlineKernel (klucbLawTransfer 𝓕 L) ν T (sourceData (constSize n) ω))
          ∂(sourceMeasure ν') :=
    lintegral_map_le _ (measurable_sourceData measurable_const).aemeasurable
  _ ≤ ∫⁻ ω, EReal.exp ((Λ ω : ℝ≥0∞) : EReal) * K ∂(sourceMeasure ν') := lintegral_mono_ae hpt
  _ = (∫⁻ ω, EReal.exp ((Λ ω : ℝ≥0∞) : EReal) ∂(sourceMeasure ν')) * K :=
    lintegral_mul_const' _ _ hK
  _ ≤ C₁ * K := by gcongr

end Incognita.P002
