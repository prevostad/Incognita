/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P021.BestArm
public import Incognita.P021.Constant
public import Incognita.TransferBandits.UnitStacks

/-! # P021: what a pull of a suboptimal arm costs

The proof of lem:sub of [INC-P021] (paper `P021-price-of-unknown-drift`), on each run of the stack
model.

## Main statements

* `pulls_mul_le_of_le_robustIndex` (Steps 1 to 3): when the index of `a` is above `μ⋆ - 2ε`, the
  number of its pulls is at most what the source data leave of `log T`.
* `suboptimal_arm_pulls` (lem:sub). The last round of the paper's proof is replaced by an induction
  on the rounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory LMLExplore.Bandits Incognita.TransferBandits
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal

namespace Incognita.P021

/-- [INC-P021, proof of Lemma `lem:sub`, Step 2] **From the empirical to the true law of a source**:
`n (𝒦_inf(P, s) - η)_+ ≤ n 𝒦_inf(P̂_n, s) + τ' log(1/(1 - m))`, for `s ∈ [0, x]` and `x ≤ m < 1`. -/
lemma mul_max_sub_le_evidence {P : Measure ℝ} (hP : P ∈ unitLaws) {x m η : ℝ} (hxm : x ≤ m)
    (hm : m < 1) (hη : 0 ≤ η) {y : ℕ → ℝ} (hτ : lastUnderestimate P x η y ≠ ⊤) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc 0 x) (hfin : (n : ℝ≥0∞) * dInf unitLaws
      ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (y l)) s ≠ ∞) :
    (n : ℝ) * max ((dInf unitLaws P s).toReal - η) 0 ≤
      ((n : ℝ≥0∞) * dInf unitLaws
        ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (y l)) s).toReal +
      Real.log (1 / (1 - m)) * ((lastUnderestimate P x η y : ℝ≥0∞)).toReal := by
  have hL0 : 0 ≤ Real.log (1 / (1 - m)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith [hs.1, hs.2])
  have hlog := toReal_dInf_le_log hP hs.1 (hs.2.trans hxm) hm
  rcases lt_or_ge (lastUnderestimate P x η y) n with h | h
  · have hn : n ≠ 0 := fun h0 ↦ by simp [h0] at h
    have h1 : dInf unitLaws ((n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (y l)) s ≠ ∞ :=
      fun h0 ↦ hfin (by rw [h0, ENNReal.mul_top (by exact_mod_cast hn)])
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, ENNReal.ofReal_ne_top⟩)
      (dInf_le_add_of_lastUnderestimate_lt h hs)
    rw [ENNReal.toReal_add h1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη] at h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
    refine (mul_le_mul_of_nonneg_left (max_le (by linarith) ENNReal.toReal_nonneg)
      (Nat.cast_nonneg n)).trans (le_add_of_nonneg_right (mul_nonneg hL0 ENNReal.toReal_nonneg))
  · have h1 : (n : ℝ) ≤ ((lastUnderestimate P x η y : ℝ≥0∞)).toReal := by
      have h2 : ((n : ℕ∞) : ℝ≥0∞) ≤ (lastUnderestimate P x η y : ℝ≥0∞) :=
        ENat.toENNReal_le.2 h
      simpa using ENNReal.toReal_mono (by simpa using hτ) h2
    refine le_trans ?_ (le_add_of_nonneg_left ENNReal.toReal_nonneg)
    rw [mul_comm]
    exact mul_le_mul (max_le (by linarith) hL0) h1 (Nat.cast_nonneg n) hL0

section Run

variable {α σ : Type*} [MeasurableSpace α] [MeasurableSpace σ] [Fintype σ]
  {β : α → (σ → ℝ) → ℝ} {ν : Kernel α ℝ} {ν' : Kernel (α × σ) ℝ} {a : α} {ε η : ℝ}

/-- [INC-P021, proof of Lemma `lem:sub`, Steps 1 to 3] **The price of a large index**: if the index
of `a` at the round `t ≤ T` is above `x = μ⋆ - 2ε` and `a` has been pulled more than `τ` times, then
`N_a(t) (𝒦_inf(ν_a, x) - η) ≤ Φ_{ε,η}(N'_a/log T) log T + log(1/(1 - μ⋆)) ∑_i τ'_i`. -/
lemma pulls_mul_le_of_le_robustIndex (hβ : IsRobustnessProfile β)
    (hνν' : (ν, ν') ∈ unitSourceInstances α σ) (hε : 0 < ε)
    (ha : (ν a)[id] < bestMean ν - 2 * ε) (hη : 0 < η) {𝒱 : Type*}
    (f : (n : ℕ) → Source (α × σ) × 𝒱 × (Fin n → α × ℝ) → α)
    (N : SourceSpace (α × σ) → α × σ → ℕ) (ω' : SourceSpace (α × σ)) (v : 𝒱) (X : α → ℕ → ℝ)
    (hτ' : ∀ i, lastUnderestimate (ν' (a, i)) (bestMean ν - 2 * ε) η (ω'.2 (a, i)) ≠ ⊤) {t T : ℕ}
    (hT : 1 < T) (htT : t ≤ T)
    (hτ : lastUnderestimate (ν a) (bestMean ν - 2 * ε) η (X a) <
      onlineCount a (priorStackHist f t (sourceData N ω', v, X)))
    (h : bestMean ν - 2 * ε <
      robustIndex β t (sourceData N ω', priorStackHist f t (sourceData N ω', v, X)) a) :
    (onlineCount a (priorStackHist f t (sourceData N ω', v, X)) : ℝ) *
        ((dInf unitLaws (ν a) (bestMean ν - 2 * ε)).toReal - η) ≤
      perturbedRobustConstant β ν ν' a ε η (fun i ↦ N ω' (a, i) / Real.log T) * Real.log T +
        Real.log (1 / (1 - bestMean ν)) * ∑ i, ((lastUnderestimate (ν' (a, i))
          (bestMean ν - 2 * ε) η (ω'.2 (a, i)) : ℝ≥0∞)).toReal := by
  classical
  have hμ1 : bestMean ν < 1 := hνν'.2.2
  have hx0 : 0 < bestMean ν - 2 * ε := (mean_mem_Icc hνν'.1 a).1.trans_lt ha
  have hL : 0 < Real.log T := Real.log_pos (by exact_mod_cast hT)
  have hℓ := Real.log_natCast_nonneg t
  have hℓL : Real.log t ≤ Real.log T := by
    rcases Nat.eq_zero_or_pos t with rfl | h0
    · simpa using hL.le
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast htT)
  set H := priorStackHist f t (sourceData N ω', v, X) with hH
  set n := onlineCount a H with hn
  have hn0 : n ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  set x := bestMean ν - 2 * ε with hx
  set Q := (n : ℝ≥0∞)⁻¹ • ∑ l ∈ Finset.range n, Measure.dirac (X a l) with hQ
  -- Step 1: the constraint of the index holds at the level `x`
  obtain ⟨q, ⟨hq1, hq2⟩, hle⟩ := (lt_robustLevelIndex_iff (hβ.monotoneOn a) hℓ hx0.le).1 h
  have hemp : LMLExplore.empiricalLaw Finset.univ (fun i ↦ (H i).1) (fun i ↦ (H i).2) a = Q := by
    rw [hQ, hn, hH]
    exact empiricalLaw_stackHist (fun n h ↦ f n (sourceData N ω', v, h)) X a hn0
  rw [hemp] at hle
  have hle' := (add_le_add (mul_le_mul_right (BatchedBandits.dInf_mono _ _ hq1.le) _)
    (cheapestExplanation_mono (hβ.monotoneOn a) hℓ _ hx0.le hq1.le hq2.le)).trans hle
  have hfin := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle')
  have hQtop : dInf unitLaws Q x ≠ ∞ := fun h0 ↦
    hfin.1 (by rw [h0, ENNReal.mul_top (by exact_mod_cast hn0)])
  -- Step 2, for the target law
  have h1 : (dInf unitLaws (ν a) x).toReal - η ≤ (dInf unitLaws Q x).toReal := by
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hQtop, ENNReal.ofReal_ne_top⟩)
      (dInf_le_add_of_lastUnderestimate_lt hτ ⟨hx0.le, le_rfl⟩)
    rw [ENNReal.toReal_add hQtop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hη.le] at h2
    linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  -- a nearly cheapest explanation `s`
  obtain ⟨s, hs, hsδ⟩ : ∃ s ∈ Set.Icc (0 : σ → ℝ) fun _ ↦ x,
      ∑ i, (N ω' (a, i) : ℝ≥0∞) * dInf unitLaws ((N ω' (a, i) : ℝ≥0∞)⁻¹ •
        ∑ l ∈ Finset.range (N ω' (a, i)), Measure.dirac (ω'.2 (a, i) l)) (s i) +
        ENNReal.ofReal (β a (fun i ↦ x - s i) * Real.log t) <
      cheapestExplanation (β a) (fun i ↦ sourceCount (a, i) (sourceData N ω'))
        (fun i ↦ LMLExplore.empiricalLaw (Finset.range (sourceCount (a, i) (sourceData N ω')))
          (fun _ ↦ ()) ((sourceData N ω').2 (a, i)) ()) (Real.log t) x + ENNReal.ofReal δ := by
    have h2 := ENNReal.lt_add_right hfin.2 (ENNReal.ofReal_pos.2 hδ).ne'
    conv_lhs at h2 => rw [cheapestExplanation]
    simp only [iInf_lt_iff, sourceCount_mul_dInf] at h2
    obtain ⟨s, hs, h3⟩ := h2
    exact ⟨s, hs, h3⟩
  set E : σ → ℝ≥0∞ := fun i ↦ (N ω' (a, i) : ℝ≥0∞) * dInf unitLaws ((N ω' (a, i) : ℝ≥0∞)⁻¹ •
    ∑ l ∈ Finset.range (N ω' (a, i)), Measure.dirac (ω'.2 (a, i) l)) (s i) with hE
  have hEs := ENNReal.add_ne_top.1 (ne_top_of_lt hsδ)
  have hEi : ∀ i, E i ≠ ∞ := fun i ↦ ENNReal.sum_ne_top.1 hEs.1 i (Finset.mem_univ i)
  have hz := hβ.mem_Icc a _ (sub_mem_Icc_of_mem_Icc (by linarith) hs)
  -- the constraint, in `ℝ`
  have h2 : (n : ℝ) * (dInf unitLaws Q x).toReal + (∑ i, (E i).toReal +
      β a (fun i ↦ x - s i) * Real.log t) ≤ Real.log t + δ := by
    have h3 := (add_le_add_right hsδ.le ((n : ℝ≥0∞) * dInf unitLaws Q x)).trans
      ((add_assoc _ _ _).symm.trans_le (add_le_add_left hle' _))
    rw [← ENNReal.ofReal_add hℓ hδ.le] at h3
    have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rwa [ENNReal.toReal_ofReal (add_nonneg hℓ hδ.le), ENNReal.toReal_add hfin.1 (ne_top_of_lt hsδ),
      ENNReal.toReal_add hEs.1 hEs.2, ENNReal.toReal_sum fun i _ ↦ hEi i, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (mul_nonneg hz.1 hℓ)] at h4
  -- Step 2, for the sources
  have h3 : ∑ i, (N ω' (a, i) : ℝ) * max ((dInf unitLaws (ν' (a, i)) (s i)).toReal - η) 0 ≤
      ∑ i, (E i).toReal + Real.log (1 / (1 - bestMean ν)) *
        ∑ i, ((lastUnderestimate (ν' (a, i)) x η (ω'.2 (a, i)) : ℝ≥0∞)).toReal := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ mul_max_sub_le_evidence (source_mem_unitLaws hνν' a i)
      (by linarith) hμ1 hη.le (hτ' i) _ ⟨hs.1 i, hs.2 i⟩ (hEi i)
  -- Step 3
  have h4 : 1 - β a (fun i ↦ x - s i) - ∑ i, N ω' (a, i) / Real.log T *
      max ((dInf unitLaws (ν' (a, i)) (s i)).toReal - η) 0 ≤
        perturbedRobustConstant β ν ν' a ε η (fun i ↦ N ω' (a, i) / Real.log T) := by
    refine le_csSup ⟨1, ?_⟩ ⟨s, hs, rfl⟩
    rintro _ ⟨s', hs', rfl⟩
    have h5 := (hβ.mem_Icc a _ (sub_mem_Icc_of_mem_Icc (by linarith) hs')).1
    have h6 : 0 ≤ ∑ i, N ω' (a, i) / Real.log T *
        max ((dInf unitLaws (ν' (a, i)) (s' i)).toReal - η) 0 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (le_max_right _ _)
    dsimp only
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 hL.le
  have h6 : (∑ i, N ω' (a, i) / Real.log T *
      max ((dInf unitLaws (ν' (a, i)) (s i)).toReal - η) 0) * Real.log T =
        ∑ i, (N ω' (a, i) : ℝ) * max ((dInf unitLaws (ν' (a, i)) (s i)).toReal - η) 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp
  rw [sub_mul, h6] at h5
  have h7 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
  have h8 := mul_le_mul_of_nonneg_left hℓL (sub_nonneg.2 hz.2)
  linarith

/-- [INC-P021, proof of Lemma `lem:sub`, Setting] If `a` has at most `R` pulls at each round `t ≥ K`
at which it is pulled although `p t` fails, then its pulls number at most `R + 1` plus the number of
the rounds where `p t` holds. -/
lemma onlineCount_le_add_card {α : Type*} [Fintype α] {f : (n : ℕ) → (Fin n → α × ℝ) → α}
    {X : α → ℕ → ℝ} {a : α} {T : ℕ} {p : ℕ → Prop} [DecidablePred p] {R : ℝ≥0∞}
    (h0 : ∀ n < Fintype.card α, onlineCount (f n (stackHist f X n)) (stackHist f X n) = 0)
    (hR : ∀ t, Fintype.card α ≤ t → t < T → ¬ p t → f t (stackHist f X t) = a →
      (onlineCount a (stackHist f X t) : ℝ≥0∞) ≤ R) (hT : Fintype.card α ≤ T) :
    (onlineCount a (stackHist f X T) : ℝ≥0∞) ≤
      R + 1 + ((Finset.Ico (Fintype.card α) T).filter p).card := by
  classical
  have hinit : ∀ n ≤ Fintype.card α, onlineCount a (stackHist f X n) ≤ 1 := fun n ↦ by
    induction n with
    | zero => simp [onlineCount]
    | succ n ih =>
      intro hn
      rw [P018.onlineCount_stackHist_succ]
      split_ifs with h
      · rw [← h, h0 n hn]
      · exact ih (by omega)
  induction T, hT using Nat.le_induction with
  | base =>
    refine le_trans ?_ (le_self_add (a := R + 1))
    exact le_add_left (by exact_mod_cast hinit _ le_rfl)
  | succ t ht ih =>
    have ih := ih fun s hs hst ↦ hR s hs (by omega)
    rw [P018.onlineCount_stackHist_succ, ← Finset.insert_Ico_right_eq_Ico_add_one ht,
      Finset.filter_insert]
    have hnot : t ∉ (Finset.Ico (Fintype.card α) t).filter p := by simp
    by_cases hp : p t
    · rw [ite_eq_left hp, Finset.card_insert_of_notMem hnot, Nat.cast_add,
        Nat.cast_add, ← add_assoc]
      refine add_le_add ih ?_
      split_ifs <;> simp
    · rw [ite_eq_right hp]
      split_ifs with h
      · refine le_trans ?_ (le_self_add (a := R + 1))
        rw [Nat.cast_add, Nat.cast_one]
        exact add_le_add (hR t ht (by omega) hp h) le_rfl
      · simpa using ih

end Run

/-- [INC-P021, Lemma `lem:sub`] **The suboptimal arm**: on each run, the number of pulls of a
suboptimal arm is at most what the source data leave of `log T`, divided by the divergence of the
arm, plus the sample sizes at which the empirical divergences are too small, plus the number of
rounds at which the best arm is underestimated. The hypotheses on the values of the stacks and the
measurability of the choice functions, in the frozen statement, are not used. -/
@[nolint unusedArguments]
theorem suboptimal_arm_pulls {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hK : 2 ≤ Fintype.card α) {M : ℕ} (_hM : 1 ≤ M)
    {β : α → (Fin M → ℝ) → ℝ} (hβ : IsRobustnessProfile β) {ν : Kernel α ℝ}
    {ν' : Kernel (α × Fin M) ℝ} (hνν' : (ν, ν') ∈ unitSourceInstances α (Fin M)) {j : α}
    (_hj : (ν j)[id] = bestMean ν) {a : α} {ε η : ℝ} (hε : 0 < ε)
    (ha : (ν a)[id] < bestMean ν - 2 * ε) (hη : 0 < η)
    (hηa : η < (dInf unitLaws (ν a) (bestMean ν - 2 * ε)).toReal) {𝒱 : Type*} [MeasurableSpace 𝒱]
    {f : (n : ℕ) → Source (α × Fin M) × 𝒱 × (Fin n → α × ℝ) → α} (_hfm : ∀ n, Measurable (f n))
    (hf : IsRobustTransferRule β f) {N : SourceSpace (α × Fin M) → α × Fin M → ℕ}
    (_hN : Measurable N) {ω' : SourceSpace (α × Fin M)} (_hω' : ω' ∈ unitSourceSpace (α × Fin M))
    (v : 𝒱) {X : α → ℕ → ℝ} (_hX : ∀ k l, X k l ∈ Set.Icc (0 : ℝ) 1) {T : ℕ}
    (hT : Fintype.card α < T) :
    let H : (t : ℕ) → Fin t → α × ℝ := fun t ↦ priorStackHist f t (sourceData N ω', v, X)
    (onlineCount a (H T) : ℝ≥0∞) ≤
      (ENNReal.ofReal (perturbedRobustConstant β ν ν' a ε η (fun i ↦ N ω' (a, i) / Real.log T) *
          Real.log T) +
        ENNReal.ofReal (Real.log (1 / (1 - bestMean ν))) *
          ∑ i, (lastUnderestimate (ν' (a, i)) (bestMean ν - 2 * ε) η (ω'.2 (a, i)) : ℝ≥0∞)) /
        ENNReal.ofReal ((dInf unitLaws (ν a) (bestMean ν - 2 * ε)).toReal - η) +
      lastUnderestimate (ν a) (bestMean ν - 2 * ε) η (X a) + 2 +
      ((Finset.Ico (Fintype.card α) T).filter fun t ↦
        robustIndex β t (sourceData N ω', H t) j < bestMean ν - ε).card := by
  intro H
  have hμ0 : 0 < bestMean ν := by linarith [(mean_mem_Icc hνν'.1 a).1]
  have hC : 0 < Real.log (1 / (1 - bestMean ν)) :=
    Real.log_pos (by rw [lt_div_iff₀ (by linarith [hνν'.2.2])]; linarith)
  have hκ := sub_pos.2 hηa
  refine (onlineCount_le_add_card (f := fun n h ↦ f n (sourceData N ω', v, h))
    (p := fun t ↦ robustIndex β t (sourceData N ω', H t) j < bestMean ν - ε)
    (fun n hn ↦ (hf n _ v _).1 hn) (fun t ht htT hp hta ↦ ?_) hT.le).trans
      (add_le_add_left (add_le_add_right one_le_two _) _)
  change (onlineCount a (H t) : ℝ≥0∞) ≤ _
  by_cases hτ : (onlineCount a (H t) : ℕ∞) ≤ lastUnderestimate (ν a) (bestMean ν - 2 * ε) η (X a)
  · refine le_trans ?_ le_add_self
    simpa using ENat.toENNReal_le.2 hτ
  refine le_trans ?_ le_self_add
  by_cases hτ' : ∀ i, lastUnderestimate (ν' (a, i)) (bestMean ν - 2 * ε) η (ω'.2 (a, i)) ≠ ⊤
  swap
  · -- an infinite `τ'_i`
    push Not at hτ'
    obtain ⟨i, hi⟩ := hτ'
    rw [ENNReal.sum_eq_top.2 ⟨i, Finset.mem_univ i, by simp [hi]⟩,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne', add_top,
      ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  have h1 := (hf t (sourceData N ω') v (H t)).2 ht j
  have h2 : f t (sourceData N ω', v, H t) = a := hta
  rw [h2] at h1
  have h3 := pulls_mul_le_of_le_robustIndex hβ hνν' hε ha hη f N ω' v X hτ' (by omega) htT.le
    (not_le.1 hτ) (by linarith [not_lt.1 hp])
  have hc : (0 : Fin M → ℝ) ≤ fun i ↦ N ω' (a, i) / Real.log T := fun i ↦
    div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg T)
  have hΦ := (perturbedRobustConstant_mem_Icc hβ hνν'.2.1 hνν'.2.2.le a hε.le
    (by linarith [(mean_mem_Icc hνν'.1 a).1]) hη.le hc).1
  rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hκ).ne') (.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal h3).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg hΦ (Real.log_natCast_nonneg T)) (mul_nonneg hC.le
    (Finset.sum_nonneg fun i _ ↦ ENNReal.toReal_nonneg)), ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ ENNReal.toReal_nonneg]
  refine le_of_eq ?_
  congr 3
  exact funext fun i ↦ ENNReal.ofReal_toReal (ENat.toENNReal_ne_top.2 (hτ' i))

end Incognita.P021
