/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Counting
public import Incognita.BatchedBandits.HY.Run
public import Incognita.BatchedBandits.NAPSchedule

/-! # P015: the dispersion, the evidence and the noise

Proofs of the frozen statements `Incognita.Statements.P015.dispersion_least` and
`Incognita.Statements.P015.noise_evidence` [INC-P015, Lemmas `lem:dispersion` and `lem:noise`,
(i)-(iii)]. They are inequalities between quadratic forms, true for every history.

* `information_eq`: `D_ℓ(u) = W_ℓ + ½ ∑_c N_c(t_ℓ) (μ̂_c(t_ℓ) - u_c)²`.
* `information_history`: along a run, `D_ℓ(u)` reads the rounds before `t_ℓ` only.
* `information_mono`, `dispersion_mono`: both are non-decreasing in `ℓ`.
* `evidence_le_information`: `I_ℓ(c) ≤ D_ℓ(u)` when `u_c` is the largest coordinate of `u`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Learning Bandits Incognita.BatchedBandits

namespace Incognita.P015

section History

variable {K : ℕ} {α : Type*} [DecidableEq α] {n : ℕ}

/-- The count of the history before `r` is LML's count of the canonical process. -/
lemma count_hist (ω : ℕ → Round Unit α ℝ) (r : ℕ) (c : α) :
    HY.count (IT.hist r ω) r c = pullCount IT.action c r ω :=
  HY.count_history (O := IT.obs) (A := IT.action) (Y := IT.feedback) le_rfl c

/-! ### The batch sums -/

/-- The batch means times the batch counts are the batch sums, also for an empty batch. -/
lemma batchCount_mul_batchMean (g : Grid K) (h : Hist Unit α ℝ n) (j : ℕ) (c : α) :
    NAP.batchCount g h j c * NAP.batchMean g h j c =
      ∑ i, NAP.batchInd g h j c i * (h i).feedback := by
  rw [NAP.batchMean]
  refine mul_div_cancel_of_imp' fun h0 ↦ Finset.sum_eq_zero fun i hi ↦ ?_
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ NAP.batchInd g h j c i := fun i _ ↦ by
    unfold NAP.batchInd; split_ifs <;> norm_num
  rw [(Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 i hi, zero_mul]

/-- The counts of the batches `1, …, ℓ` sum to `N_c(t_ℓ)`. -/
lemma sum_batchCount (g : Grid K) (h : Hist Unit α ℝ n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (c : α) :
    ∑ j ∈ Finset.Icc 1 ℓ, NAP.batchCount g h j c = HY.count h (g.t ℓ) c := by
  simp only [NAP.batchCount_eq_sub]
  rw [sum_Icc_sub_pred (v := fun j ↦ (HY.count h (g.t j) c : ℝ)) hℓ]
  simp [HY.count, g.t_zero]

/-- The sums of the batches `1, …, ℓ` sum to `N_c(t_ℓ) μ̂_c(t_ℓ)`. -/
lemma sum_batchCount_mul_batchMean (g : Grid K) (h : Hist Unit α ℝ n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (c : α) : ∑ j ∈ Finset.Icc 1 ℓ, NAP.batchCount g h j c * NAP.batchMean g h j c =
      HY.count h (g.t ℓ) c * HY.pseudoMean 0 h (g.t ℓ) c := by
  have h1 : (HY.count h (g.t ℓ) c : ℝ) * HY.pseudoMean 0 h (g.t ℓ) c =
      ∑ i, HY.ind h (g.t ℓ) c i * (h i).feedback := by
    rw [HY.pseudoMean, add_zero, HY.count_eq_sum_ind]
    refine mul_div_cancel_of_imp' fun h0 ↦ Finset.sum_eq_zero fun i hi ↦ ?_
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ HY.ind h (g.t ℓ) c i := fun i _ ↦ by
      unfold HY.ind; split_ifs <;> norm_num
    rw [(Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 i hi, zero_mul]
  have h2 : ∀ j, NAP.batchCount g h j c * NAP.batchMean g h j c =
      ∑ i, HY.ind h (g.t j) c i * (h i).feedback -
        ∑ i, HY.ind h (g.t (j - 1)) c i * (h i).feedback := fun j ↦ by
    simp only [batchCount_mul_batchMean, NAP.batchInd_eq_sub, sub_mul, Finset.sum_sub_distrib]
  simp only [h2]
  rw [sum_Icc_sub_pred (v := fun j ↦ ∑ i, HY.ind h (g.t j) c i * (h i).feedback) hℓ, h1]
  simp [HY.ind, g.t_zero]

/-- The sum of squares around `v` is the one around the weighted mean `M` plus a square. -/
lemma sum_mul_sub_sq_eq {ι : Type*} (s : Finset ι) (m X : ι → ℝ) {M : ℝ}
    (hM : ∑ j ∈ s, m j * X j = (∑ j ∈ s, m j) * M) (v : ℝ) :
    ∑ j ∈ s, m j * (X j - v) ^ 2 =
      ∑ j ∈ s, m j * (X j - M) ^ 2 + (∑ j ∈ s, m j) * (M - v) ^ 2 := by
  have h : ∀ j ∈ s, m j * (X j - v) ^ 2 = m j * (X j - M) ^ 2 +
      (2 * (M - v) * (m j * X j) + m j * ((M - v) ^ 2 - 2 * (M - v) * M)) := fun j _ ↦ by ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hM]
  ring

variable [Fintype α]

/-! ### The dispersion is the least information -/

/-- [INC-P015, Lemma `lem:dispersion`, (`eq:pythagoras`)] for every history. -/
lemma information_eq (g : Grid K) (h : Hist Unit α ℝ n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (u : α → ℝ) :
    NAP.information g ℓ h u = NAP.dispersion g ℓ h +
      1 / 2 * ∑ c, HY.count h (g.t ℓ) c * (HY.pseudoMean 0 h (g.t ℓ) c - u c) ^ 2 := by
  rw [NAP.dispersion, NAP.information, NAP.information, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h1 := sum_batchCount g h hℓ c
  rw [sum_mul_sub_sq_eq (Finset.Icc 1 ℓ) (fun j ↦ NAP.batchCount g h j c)
    (fun j ↦ NAP.batchMean g h j c) (M := HY.pseudoMean 0 h (g.t ℓ) c)
    (by rw [h1, sum_batchCount_mul_batchMean g h hℓ]), h1]

lemma dispersion_nonneg (g : Grid K) (ℓ : ℕ) (h : Hist Unit α ℝ n) : 0 ≤ NAP.dispersion g ℓ h :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (NAP.batchCount_nonneg g h j c) (sq_nonneg _))

lemma dispersion_le_information (g : Grid K) (h : Hist Unit α ℝ n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (u : α → ℝ) : NAP.dispersion g ℓ h ≤ NAP.information g ℓ h u := by
  rw [information_eq g h hℓ]
  exact le_add_of_nonneg_right (by positivity)

/-- The information of the batches up to `m` is at least that of the batches up to `ℓ ≤ m`. -/
lemma information_mono_right (g : Grid K) (h : Hist Unit α ℝ n) {ℓ m : ℕ} (hm : ℓ ≤ m)
    (u : α → ℝ) : NAP.information g ℓ h u ≤ NAP.information g m h u := by
  unfold NAP.information
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_) (by norm_num)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm)
    fun j _ _ ↦ mul_nonneg (NAP.batchCount_nonneg g h j c) (sq_nonneg _)

section Run

variable {Ω : Type*} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {Y : ℕ → Ω → ℝ} {ω : Ω}

/-- Along a run, `D_ℓ(u)` reads the rounds before `t_ℓ` only. -/
lemma information_history {g : Grid K} {ℓ : ℕ} (hn : g.t ℓ ≤ n) (u : α → ℝ) :
    NAP.information g ℓ (history O A Y n ω) u =
      NAP.information g ℓ (history O A Y (g.t ℓ) ω) u := by
  unfold NAP.information
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : g.t j ≤ g.t ℓ := g.strictMono.monotone (Finset.mem_Icc.1 hj).2
  have hj2 : g.t (j - 1) ≤ g.t ℓ := (g.strictMono.monotone (Nat.sub_le j 1)).trans hj1
  have h1 : NAP.batchCount g (history O A Y n ω) j c =
      NAP.batchCount g (history O A Y (g.t ℓ) ω) j c := by
    simp only [NAP.batchCount_eq_sub, HY.count_history (hj1.trans hn), HY.count_history hj1,
      HY.count_history (hj2.trans hn), HY.count_history hj2]
  have h2 : NAP.batchMean g (history O A Y n ω) j c =
      NAP.batchMean g (history O A Y (g.t ℓ) ω) j c := by
    simp only [NAP.batchMean, h1, NAP.batchInd_eq_sub, sub_mul, Finset.sum_sub_distrib,
      HY.sum_ind_mul_feedback_history (hj1.trans hn), HY.sum_ind_mul_feedback_history hj1,
      HY.sum_ind_mul_feedback_history (hj2.trans hn), HY.sum_ind_mul_feedback_history hj2]
  rw [h1, h2]

/-- [INC-P015, Lemma `lem:dispersion`] Along a run, `D_ℓ(u)` is non-decreasing in `ℓ`. -/
lemma information_mono {g : Grid K} {ℓ m : ℕ} (hm : ℓ ≤ m) (u : α → ℝ) :
    NAP.information g ℓ (history O A Y (g.t ℓ) ω) u ≤
      NAP.information g m (history O A Y (g.t m) ω) u := by
  rw [← information_history (g.strictMono.monotone hm)]
  exact information_mono_right g _ hm u

/-- [INC-P015, Lemma `lem:dispersion`] Along a run, `W_ℓ` is non-decreasing in `ℓ`. -/
lemma dispersion_mono {g : Grid K} {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : ℓ ≤ m) :
    NAP.dispersion g ℓ (history O A Y (g.t ℓ) ω) ≤
      NAP.dispersion g m (history O A Y (g.t m) ω) :=
  (dispersion_le_information g _ hℓ _).trans (information_mono hm _)

end Run

/-! ### Evidence and noise -/

/-- Two terms of (`eq:pythagoras`), through `n₁ n₂ / (n₁ + n₂) (p - q)² ≤ n₁ p² + n₂ q²`
[INC-P015, Lemma `lem:noise`(i)]. -/
lemma dispersion_add_le_information (g : Grid K) (h : Hist Unit α ℝ n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (u : α → ℝ) {b c : α} (hbc : b ≠ c) :
    NAP.dispersion g ℓ h + 1 / 2 * NAP.effSize g ℓ h b c *
      (HY.pseudoMean 0 h (g.t ℓ) b - HY.pseudoMean 0 h (g.t ℓ) c - (u b - u c)) ^ 2 ≤
        NAP.information g ℓ h u := by
  rw [information_eq g h hℓ, mul_assoc]
  gcongr
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {b, c})
    (f := fun i ↦ (HY.count h (g.t ℓ) i : ℝ) * (HY.pseudoMean 0 h (g.t ℓ) i - u i) ^ 2)
    fun i _ _ ↦ by positivity
  rw [Finset.sum_pair hbc] at hsub
  refine le_trans ?_ hsub
  rw [NAP.effSize]
  have hb : (0 : ℝ) ≤ HY.count h (g.t ℓ) b := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ HY.count h (g.t ℓ) c := Nat.cast_nonneg _
  set B := (HY.count h (g.t ℓ) b : ℝ)
  set C := (HY.count h (g.t ℓ) c : ℝ)
  set p := HY.pseudoMean 0 h (g.t ℓ) b
  set q := HY.pseudoMean 0 h (g.t ℓ) c
  rcases (add_nonneg hb hc).eq_or_lt with h0 | h0
  · rw [← h0, div_zero, zero_mul]
    positivity
  · rw [div_mul_eq_mul_div, div_le_iff₀ h0]
    nlinarith [sq_nonneg (B * (p - u b) + C * (q - u c))]

/-- [INC-P015, Lemma `lem:noise`(ii)] If `u_c` is the largest coordinate of `u`, the evidence
against `c` is at most `D_ℓ(u)`. -/
lemma evidence_le_information (g : Grid K) (h : Hist Unit α ℝ n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {u : α → ℝ} {c : α} (hu : ∀ i, u i ≤ u c) :
    NAP.evidence g ℓ h c ≤ NAP.information g ℓ h u := by
  have : Nonempty α := ⟨c⟩
  rw [NAP.evidence, ← le_sub_iff_add_le']
  refine ciSup_le fun i ↦ ?_
  rw [le_sub_iff_add_le']
  rcases le_total (HY.pseudoMean 0 h (g.t ℓ) i) (HY.pseudoMean 0 h (g.t ℓ) c) with h1 | h1
  · rw [max_eq_right (sub_nonpos.2 h1)]
    simpa using dispersion_le_information g h hℓ u
  rcases eq_or_ne c i with rfl | hne
  · simpa using dispersion_le_information g h hℓ u
  refine le_trans ?_ (dispersion_add_le_information g h hℓ u hne)
  rw [max_eq_left (sub_nonneg.2 h1)]
  have := NAP.effSize_nonneg g ℓ h c i
  gcongr _ + 1 / 2 * _ * ?_
  nlinarith [hu i]

omit [Fintype α] in
/-- The leader has the largest empirical mean. -/
lemma pseudoMean_le_leader [Nonempty α] (e : Fin K ≃ α) (g : Grid K) (ℓ : ℕ)
    (h : Hist Unit α ℝ n) (i : α) :
    HY.pseudoMean 0 h (g.t ℓ) i ≤ HY.pseudoMean 0 h (g.t ℓ) (NAP.leader e g ℓ h) :=
  firstArgmax_spec e _ i

/-- [INC-P015, Lemma `lem:noise`(ii)] Along a run, the evidence at `t_ℓ` against the leader at
`t_m`, `m ≥ ℓ`, is at most the dispersion at `t_m`. -/
lemma evidence_leader_le_dispersion [Nonempty α] {Ω : Type*} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α}
    {Y : ℕ → Ω → ℝ} {ω : Ω} (e : Fin K ≃ α) {g : Grid K} {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : ℓ ≤ m) :
    NAP.evidence g ℓ (history O A Y (g.t ℓ) ω) (NAP.leader e g m (history O A Y (g.t m) ω)) ≤
      NAP.dispersion g m (history O A Y (g.t m) ω) :=
  (evidence_le_information g _ hℓ (pseudoMean_le_leader e g m _)).trans (information_mono hm _)

/-- [INC-P015, Lemma `lem:noise`(iii)] for every history. -/
lemma evidence_le_mul_information_add (g : Grid K) (h : Hist Unit α ℝ n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (μ : α → ℝ) (c : α) {τ : ℝ} (hτ : 0 < τ) :
    NAP.evidence g ℓ h c ≤ (1 + τ) * NAP.information g ℓ h μ +
      1 / 2 * (1 + 1 / τ) * HY.count h (g.t ℓ) c * ((⨆ i, μ i) - μ c) ^ 2 := by
  have hμ : ∀ i, μ i ≤ ⨆ i, μ i := le_ciSup (Set.finite_range μ).bddAbove
  have h1 := evidence_le_information g h hℓ (u := Function.update μ c (⨆ i, μ i)) (c := c)
    fun i ↦ by
      rcases eq_or_ne i c with rfl | hne
      · exact le_rfl
      · simpa [hne] using hμ i
  have hW := dispersion_nonneg g ℓ h
  rw [information_eq g h hℓ, ← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    Function.update_self, Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]] at h1
  rw [information_eq g h hℓ, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  have hE : 0 ≤ ∑ i ∈ Finset.univ.erase c,
      (HY.count h (g.t ℓ) i : ℝ) * (HY.pseudoMean 0 h (g.t ℓ) i - μ i) ^ 2 := by positivity
  set E := ∑ i ∈ Finset.univ.erase c,
      (HY.count h (g.t ℓ) i : ℝ) * (HY.pseudoMean 0 h (g.t ℓ) i - μ i) ^ 2
  set N := (HY.count h (g.t ℓ) c : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set p := HY.pseudoMean 0 h (g.t ℓ) c
  set M := ⨆ i, μ i
  have hy : (p - M) ^ 2 ≤ (1 + τ) * (p - μ c) ^ 2 + (1 + 1 / τ) * (M - μ c) ^ 2 := by
    have h2 : (1 + τ) * (p - μ c) ^ 2 + (1 + 1 / τ) * (M - μ c) ^ 2 - (p - M) ^ 2 =
        (τ * (p - μ c) + (M - μ c)) ^ 2 / τ := by
      field_simp
      ring
    have h3 : 0 ≤ (τ * (p - μ c) + (M - μ c)) ^ 2 / τ := by positivity
    linarith
  have hy' := mul_le_mul_of_nonneg_left hy hN
  nlinarith [mul_nonneg hτ.le hW, mul_nonneg hτ.le hE]

end History

/-! ### The frozen statements -/

/-- [INC-P015, Lemma `lem:dispersion`] The dispersion is the least information, and both are
non-decreasing in `ℓ`. -/
theorem dispersion_least {α : Type*} [Fintype α] [DecidableEq α]
    (_hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α)) (ω' : ℕ → Round Unit α ℝ) :
    (∀ ℓ, 1 ≤ ℓ → ∀ u : α → ℝ, NAP.information g ℓ (IT.hist (g.t ℓ) ω') u =
      NAP.dispersion g ℓ (IT.hist (g.t ℓ) ω') + 1 / 2 * ∑ c, pullCount IT.action c (g.t ℓ) ω' *
        (HY.pseudoMean 0 (IT.hist (g.t ℓ) ω') (g.t ℓ) c - u c) ^ 2) ∧
    (∀ ℓ, 1 ≤ ℓ → IsLeast (Set.range (NAP.information g ℓ (IT.hist (g.t ℓ) ω')))
      (NAP.dispersion g ℓ (IT.hist (g.t ℓ) ω'))) ∧
    ∀ ℓ m, 1 ≤ ℓ → ℓ ≤ m →
      (∀ u : α → ℝ, NAP.information g ℓ (IT.hist (g.t ℓ) ω') u ≤
        NAP.information g m (IT.hist (g.t m) ω') u) ∧
      NAP.dispersion g ℓ (IT.hist (g.t ℓ) ω') ≤ NAP.dispersion g m (IT.hist (g.t m) ω') := by
  refine ⟨fun ℓ hℓ u ↦ ?_, fun ℓ hℓ ↦ ⟨⟨_, rfl⟩, ?_⟩, fun ℓ m hℓ hm ↦
    ⟨information_mono (O := IT.obs) (A := IT.action) (Y := IT.feedback) hm,
      dispersion_mono (O := IT.obs) (A := IT.action) (Y := IT.feedback) hℓ hm⟩⟩
  · rw [information_eq g _ hℓ]
    simp only [count_hist]
  · rintro _ ⟨u, rfl⟩
    exact dispersion_le_information g _ hℓ u

/-- [INC-P015, Lemma `lem:noise`(i)-(iii)] Evidence and noise. -/
theorem noise_evidence {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (_hK : 2 ≤ Fintype.card α) (g : Grid (Fintype.card α))
    (e : Fin (Fintype.card α) ≃ α) (μ : α → ℝ) (ω' : ℕ → Round Unit α ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∀ (u : α → ℝ) (b c : α), b ≠ c →
      NAP.dispersion g ℓ (IT.hist (g.t ℓ) ω') +
        1 / 2 * NAP.effSize g ℓ (IT.hist (g.t ℓ) ω') b c *
          (HY.pseudoMean 0 (IT.hist (g.t ℓ) ω') (g.t ℓ) b -
            HY.pseudoMean 0 (IT.hist (g.t ℓ) ω') (g.t ℓ) c - (u b - u c)) ^ 2 ≤
      NAP.information g ℓ (IT.hist (g.t ℓ) ω') u) ∧
    ((∀ (u : α → ℝ) (c : α), u c = ⨆ i, u i →
        NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c ≤ NAP.information g ℓ (IT.hist (g.t ℓ) ω') u) ∧
      (∀ c, μ c = ⨆ i, μ i →
        NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c ≤ NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ) ∧
      (2 ≤ ℓ → NAP.evidence g (ℓ - 1) (IT.hist (g.t (ℓ - 1)) ω')
          (NAP.leader e g ℓ (IT.hist (g.t ℓ) ω')) ≤ NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ)) ∧
    ∀ (c : α) (τ : ℝ), 0 < τ → NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c ≤
      (1 + τ) * NAP.information g ℓ (IT.hist (g.t ℓ) ω') μ +
        1 / 2 * (1 + 1 / τ) * pullCount IT.action c (g.t ℓ) ω' * ((⨆ i, μ i) - μ c) ^ 2 := by
  have h2 : ∀ (u : α → ℝ) (c : α), u c = ⨆ i, u i →
      NAP.evidence g ℓ (IT.hist (g.t ℓ) ω') c ≤ NAP.information g ℓ (IT.hist (g.t ℓ) ω') u :=
    fun u c hc ↦ evidence_le_information g _ hℓ fun i ↦
      hc ▸ le_ciSup (Set.finite_range u).bddAbove i
  refine ⟨fun u b c hbc ↦ dispersion_add_le_information g _ hℓ u hbc,
    ⟨h2, h2 μ, fun hℓ2 ↦ ?_⟩, fun c τ hτ ↦ ?_⟩
  · exact (evidence_leader_le_dispersion e (O := IT.obs) (A := IT.action) (Y := IT.feedback)
      (by omega) (Nat.sub_le ℓ 1)).trans (dispersion_le_information g _ hℓ μ)
  · have h := evidence_le_mul_information_add g (IT.hist (g.t ℓ) ω') hℓ μ c hτ
    rwa [count_hist] at h

end Incognita.P015
