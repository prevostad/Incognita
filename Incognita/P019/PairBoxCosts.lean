/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.PairBox
public import Incognita.P019.GuardGain
public import Incognita.P019.StackRuns

/-! # P019, `lem:pairbox`: the costs of a phase of the box for one pair

The pulls of the worse arm in one phase of level `j` of the box `ϖ_{P,Q}` [INC-P019, Definition
`def:pairbox`], for an instance `(R₁, R₂)` of two laws of the class with different means.

* `play_cases`: the arm pulled is read for the screening, for the confirmation or for the vote, and
  then its count is smaller than the number of samples read, or it is the leader.
* `integral_sum_duelPulls`, `numDuels_mul_log_le`: the vote costs `O(j)` samples of the worse arm in
  expectation.
* `exists_measureReal_passes_le`, `eventually_measureReal_confirmed_le`,
  `tendsto_measureReal_not_confirmed`: the probabilities of the screening and of the confirmation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Learning Bandits
  Incognita.BatchedBandits Incognita.BatchedBandits.PairBox

open Finset (range)

open scoped ENNReal NNReal Topology

namespace Incognita.P019

/-! ### The decisions -/

section Play

variable {box : Algorithm Unit (Fin 2) ℝ} {LP LQ : SampleSets} {β₀ ζ δ : ℝ} {X X' : Fin 2 → ℕ → ℝ}
  {N : Fin 2 → ℕ}

/-- An arm pulled by `readThen` is one of the two that it reads, or `c`, and then the samples to
read are known. -/
lemma readThen_cases {a b : ℕ} {c d : Fin 2} (h : readThen N a b c = d) :
    N d < ![a, b] d ∨ a ≤ N 0 ∧ b ≤ N 1 ∧ c = d := by
  unfold readThen at h
  split_ifs at h with h0 h1
  · subst h; exact .inl h0
  · subst h; exact .inl h1
  · exact .inr ⟨not_lt.1 h0, not_lt.1 h1, h⟩

/-- The screening and the confirmation read observed samples only. -/
lemma passes_congr (h : ∀ c, ∀ i < N c, X c i = X' c i) {a b : ℕ} (ha : a ≤ N 0) (hb : b ≤ N 1) :
    Passes LP LQ X' a b ↔ Passes LP LQ X a b := by
  have h0 : (fun i : Fin a ↦ X' 0 i) = fun i : Fin a ↦ X 0 i :=
    funext fun i ↦ (h 0 i (i.isLt.trans_le ha)).symm
  have h1 : (fun i : Fin b ↦ X' 1 i) = fun i : Fin b ↦ X 1 i :=
    funext fun i ↦ (h 1 i (i.isLt.trans_le hb)).symm
  rw [Passes, Passes, h0, h1]

/-- An arm pulled in the vote is read by the duels, or it is the leader that they designate. -/
lemma vote_cases (hβ₀ : 1 ≤ β₀) (h : ∀ c, ∀ i < N c, X c i = X' c i) {j : ℕ}
    {u : Lift.Seed (Fin 2)} {a : Fin 2} (ha : vote box β₀ j u X' N = a) :
    N a < ![∑ κ ∈ range (4 * Lift.numDuels β₀ j), Lift.duelPulls box β₀ u X j 0 1 κ,
      4 * Lift.numDuels β₀ j * Lift.duelLength β₀ j -
        ∑ κ ∈ range (4 * Lift.numDuels β₀ j), Lift.duelPulls box β₀ u X j 0 1 κ] a ∨
    a = if 2 * Lift.numDuels β₀ j < Lift.worseVotes box β₀ u X j 0 1 (4 * Lift.numDuels β₀ j)
      then 1 else 0 := by
  have hT : 0 < Lift.duelLength β₀ j := by have := Lift.three_le_duelLength hβ₀ j; omega
  have hf := chainRead_fst box (Lift.duelLength β₀ j) (fun κ ↦ u (j, 0, 1, κ)) (X 0) (X 1)
    (4 * Lift.numDuels β₀ j)
  have hs := chainRead_fst_add_snd box (Lift.duelLength β₀ j) (fun κ ↦ u (j, 0, 1, κ)) (X 0) (X 1)
    (4 * Lift.numDuels β₀ j)
  have hs' := Nat.eq_sub_of_add_eq' hs
  rw [hf] at hs'
  rcases nextRequest_chainArm box (fun κ ↦ u (j, 0, 1, κ)) hT (h 0) (h 1) _ _ ha with h1 | h1
  · left
    rw [hf, hs'] at h1
    exact h1
  · right
    obtain ⟨h1, h2, h3⟩ := h1
    have hv : Lift.worseVotes box β₀ u X' j 0 1 (4 * Lift.numDuels β₀ j) =
        Lift.worseVotes box β₀ u X j 0 1 (4 * Lift.numDuels β₀ j) :=
      Finset.sum_congr rfl fun κ hκ ↦ by
        simp only [chainVerdict, chainCost_congr box _ (fun i hi ↦ h 0 i (hi.trans_le h1))
          (fun i hi ↦ h 1 i (hi.trans_le h2)) (Finset.mem_range.1 hκ)]
    rw [h3, hv]

/-- **The pulls of a phase** [INC-P019, proof of Lemma `lem:pairbox`, Step 1]. The observed stacks
`X'` agree with the true ones `X` on the samples already read. An arm `a` pulled in a phase of level
`j` has a count smaller than the number of its samples that the screening, the confirmation or the
vote read, or it is the leader of the phase. -/
lemma play_cases (hβ₀ : 1 ≤ β₀) (h : ∀ c, ∀ i < N c, X c i = X' c i) {j : ℕ}
    {u : Lift.Seed (Fin 2)} {a : Fin 2} (ha : play box LP LQ β₀ ζ δ j u X' N = a) :
    N a < ⌈√(j : ℝ)⌉₊ ∨
    (Passes LP LQ X ⌈√(j : ℝ)⌉₊ ⌈√(j : ℝ)⌉₊ ∧ N a < ![confirmSize ζ δ j, j ^ 2] a) ∨
    (Passes LP LQ X ⌈√(j : ℝ)⌉₊ ⌈√(j : ℝ)⌉₊ ∧ Passes LP LQ X (confirmSize ζ δ j) (j ^ 2) ∧ a = 1) ∨
    (¬ (Passes LP LQ X ⌈√(j : ℝ)⌉₊ ⌈√(j : ℝ)⌉₊ ∧ Passes LP LQ X (confirmSize ζ δ j) (j ^ 2)) ∧
      N a < ![∑ κ ∈ range (4 * Lift.numDuels β₀ j), Lift.duelPulls box β₀ u X j 0 1 κ,
        4 * Lift.numDuels β₀ j * Lift.duelLength β₀ j -
          ∑ κ ∈ range (4 * Lift.numDuels β₀ j), Lift.duelPulls box β₀ u X j 0 1 κ] a) ∨
    a = if 2 * Lift.numDuels β₀ j < Lift.worseVotes box β₀ u X j 0 1 (4 * Lift.numDuels β₀ j)
      then 1 else 0 := by
  rcases readThen_cases ha with h1 | ⟨h1, h2, h3⟩
  · left
    fin_cases a <;> exact h1
  have e1 := passes_congr (LP := LP) (LQ := LQ) h h1 h2
  by_cases hs : Passes LP LQ X ⌈√(j : ℝ)⌉₊ ⌈√(j : ℝ)⌉₊
  · rw [ite_eq_left (e1.2 hs)] at h3
    rcases readThen_cases h3 with h4 | ⟨h4, h5, h6⟩
    · exact .inr (.inl ⟨hs, h4⟩)
    have e2 := passes_congr (LP := LP) (LQ := LQ) h h4 h5
    by_cases hc : Passes LP LQ X (confirmSize ζ δ j) (j ^ 2)
    · rw [ite_eq_left (e2.2 hc)] at h6
      exact .inr (.inr (.inl ⟨hs, hc, h6.symm⟩))
    · rw [ite_eq_right (e2.not.2 hc)] at h6
      rcases vote_cases hβ₀ h h6 with h7 | h7
      · exact .inr (.inr (.inr (.inl ⟨fun h8 ↦ hc h8.2, h7⟩)))
      · exact .inr (.inr (.inr (.inr h7)))
  · rw [ite_eq_right (e1.not.2 hs)] at h3
    rcases vote_cases hβ₀ h h3 with h7 | h7
    · exact .inr (.inr (.inr (.inl ⟨fun h8 ↦ hs h8.1, h7⟩)))
    · exact .inr (.inr (.inr (.inr h7)))

end Play

/-! ### The cost of a vote -/

/-- [INC-P019, proof of Lemma `lem:pairbox`, Step 3] `4 m_j log T_j = O(j)`. -/
lemma numDuels_mul_log_le {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) {j : ℕ} (hj : 1 ≤ j) :
    4 * Lift.numDuels β₀ j * Real.log (Lift.duelLength β₀ j) ≤ 8 * (4 + β₀) * j := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hb := one_le_beta hβ₀ j
  have hη := eta_mem hβ₀ j
  have hT : (3 : ℝ) ≤ Lift.duelLength β₀ j := by exact_mod_cast Lift.three_le_duelLength hβ₀ j
  have h1 : Real.log (Lift.duelLength β₀ j) ≤ 2 * Lift.beta β₀ j := by
    refine (Real.log_le_log (by linarith) (duelLength_le_two_mul_exp hβ₀ j)).trans ?_
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    linarith [Real.log_two_lt_d9]
  have h2 : (Lift.numDuels β₀ j : ℝ) * Lift.beta β₀ j ≤ 3 * j + Lift.beta β₀ j := by
    have h3 : (Lift.numDuels β₀ j : ℝ) ≤ (1 + 2 * Lift.eta β₀ j) * (j / Lift.beta β₀ j) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hη.1])
        (div_nonneg (by linarith) (by linarith)))).le
    calc (Lift.numDuels β₀ j : ℝ) * Lift.beta β₀ j
      _ ≤ ((1 + 2 * Lift.eta β₀ j) * (j / Lift.beta β₀ j) + 1) * Lift.beta β₀ j := by gcongr
      _ = (1 + 2 * Lift.eta β₀ j) * j + Lift.beta β₀ j := by field_simp
      _ ≤ _ := by nlinarith
  have h3 : Lift.beta β₀ j ≤ β₀ + j := by
    have := Real.log_le_self (Nat.cast_nonneg (α := ℝ) j)
    unfold Lift.beta
    linarith
  calc 4 * Lift.numDuels β₀ j * Real.log (Lift.duelLength β₀ j)
    _ ≤ 4 * Lift.numDuels β₀ j * (2 * Lift.beta β₀ j) := by gcongr
    _ = 8 * (Lift.numDuels β₀ j * Lift.beta β₀ j) := by ring
    _ ≤ 8 * (3 * j + (β₀ + j)) := by linarith
    _ ≤ 8 * (4 + β₀) * j := by nlinarith

section Costs

variable {α : Type*} [MeasurableSpace α] (box : Algorithm Unit (Fin 2) ℝ) (β₀ : ℝ) (ν : Kernel α ℝ)
  [IsMarkovKernel ν]

lemma integrable_duelPulls (c d : α) (j κ : ℕ) :
    Integrable (fun p : Lift.Seed α × (ℕ → α → ℝ) ↦
      (Lift.duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ : ℝ))
      ((Lift.seedLaw α).prod (streamMeasure ν)) := by
  refine Integrable.of_mem_Icc 0 (Lift.duelLength β₀ j) (measurable_from_nat.comp
    (Lift.measurable_duelPulls box β₀ measurable_fst
      (by fun_prop : Measurable fun (p : Lift.Seed α × (ℕ → α → ℝ)) a i ↦ p.2 i a) j c d
        κ)).aemeasurable (ae_of_all _ fun p ↦ ⟨Nat.cast_nonneg _, ?_⟩)
  exact Nat.cast_le.2 (duelCost_le box _ _ _ _ _)

/-- `n` duels of level `j` cost `n ξ_j(c, d)` samples of `c` in expectation. -/
lemma integral_sum_duelPulls {c d : α} (hne : c ≠ d) (j n : ℕ) :
    ∫ p, ∑ κ ∈ range n, (Lift.duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ : ℝ)
      ∂((Lift.seedLaw α).prod (streamMeasure ν)) = n * Lift.expectedCost box β₀ ν j c d := by
  have hX : Measurable fun (p : Lift.Seed α × (ℕ → α → ℝ)) a i ↦ p.2 i a := by fun_prop
  have hmean (κ : ℕ) : ∫ p, (Lift.duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ : ℝ)
      ∂((Lift.seedLaw α).prod (streamMeasure ν)) = Lift.expectedCost box β₀ ν j c d := by
    have h1 := integral_map (μ := trajMeasure box (Environment.bandit (pairBandit (ν c) (ν d))))
      (measurable_pullCount IT.measurable_action 0 (Lift.duelLength β₀ j)).aemeasurable
      (f := fun n : ℕ ↦ (n : ℝ)) measurable_from_nat.aestronglyMeasurable
    rw [← (iIndepFun_duelPulls box ν β₀ hne j).2 κ] at h1
    exact (integral_map (Lift.measurable_duelPulls box β₀ measurable_fst hX j c d κ).aemeasurable
      measurable_from_nat.aestronglyMeasurable).symm.trans h1
  rw [integral_finsetSum _ fun κ _ ↦ integrable_duelPulls box β₀ ν c d j κ]
  simp [hmean]

end Costs

/-! ### The screening and the confirmation -/

section Passes

variable {LP LQ : SampleSets} {R₁ R₂ : Measure ℝ} [IsProbabilityMeasure R₁]
  [IsProbabilityMeasure R₂]

/-- The law of the first `m` samples of an arm, under the joint law of the seeds and the stacks. -/
lemma measureReal_stack_mem (a : Fin 2) {m : ℕ} {S : Set (Fin m → ℝ)} (hS : MeasurableSet S) :
    ((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit R₁ R₂))).real
      {p | (fun i : Fin m ↦ p.2 i a) ∈ S} =
        (Measure.pi fun _ : Fin m ↦ pairBandit R₁ R₂ a).real S := by
  have hm : Measurable fun (x : ℕ → Fin 2 → ℝ) (i : Fin m) ↦ x i a := by fun_prop
  rw [← map_stack_streamMeasure, map_measureReal_apply hm hS]
  exact (measurePreserving_snd (μ := Lift.seedLaw (Fin 2)) (ν := streamMeasure
    (pairBandit R₁ R₂))).measureReal_preimage (hm hS).nullMeasurableSet

lemma measureReal_passes_le (m n : ℕ) :
    ((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit R₁ R₂))).real
        {p | Passes LP LQ (fun a i ↦ p.2 i a) m n} ≤ (Measure.pi fun _ : Fin m ↦ R₁).real (LP m) ∧
      ((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit R₁ R₂))).real
        {p | Passes LP LQ (fun a i ↦ p.2 i a) m n} ≤ (Measure.pi fun _ : Fin n ↦ R₂).real (LQ n) :=
  ⟨(measureReal_mono (by exact fun _ h ↦ h.1)).trans_eq
      (measureReal_stack_mem 0 (LP.measurableSet m)),
    (measureReal_mono (by exact fun _ h ↦ h.2)).trans_eq
      (measureReal_stack_mem 1 (LQ.measurableSet n))⟩

/-- The bound of a typical set, for real probabilities. -/
lemma eventually_measureReal_typical_le {L : SampleSets} {P R : Measure ℝ} (hL : L.IsTypical P)
    [IsProbabilityMeasure R] {c : ℝ} (hc : 0 ≤ c) (h : ENNReal.ofReal c < klDiv P R) :
    ∀ᶠ n : ℕ in atTop, (Measure.pi fun _ : Fin n ↦ R).real (L n) ≤ Real.exp (-(c * n)) := by
  filter_upwards [hL.eventually_le R inferInstance c.toNNReal h] with n hn
  rw [Real.coe_toNNReal c hc] at hn
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hn

lemma exists_ofReal_lt_klDiv {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (h : P ≠ R) : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c < klDiv P R := by
  obtain ⟨c, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (pos_iff_ne_zero.2 (klDiv_eq_zero_iff.not.2 h))
  exact ⟨c, by exact_mod_cast h1, by rwa [ENNReal.ofReal_coe_nnreal]⟩

variable {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- [INC-P019, proof of Lemma `lem:pairbox`, Step 3] If `(R₁, R₂) ≠ (P, Q)`, the screening is passed
with an exponentially small probability. -/
lemma exists_measureReal_passes_le (hLP : LP.IsTypical P) (hLQ : LQ.IsTypical Q)
    (h : P ≠ R₁ ∨ Q ≠ R₂) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit R₁ R₂))).real
        {p | Passes LP LQ (fun a i ↦ p.2 i a) n n} ≤ Real.exp (-(c * n)) := by
  rcases h with h | h
  · obtain ⟨c, hc, hc'⟩ := exists_ofReal_lt_klDiv h
    exact ⟨c, hc, (eventually_measureReal_typical_le hLP hc.le hc').mono fun n hn ↦
      (measureReal_passes_le n n).1.trans hn⟩
  · obtain ⟨c, hc, hc'⟩ := exists_ofReal_lt_klDiv h
    exact ⟨c, hc, (eventually_measureReal_typical_le hLQ hc.le hc').mono fun n hn ↦
      (measureReal_passes_le n n).2.trans hn⟩

lemma tendsto_confirmSize {ζ δ : ℝ} (hζ : 0 < ζ) (hδ : 0 < δ) :
    Tendsto (confirmSize ζ δ) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_natCast_atTop_atTop.const_mul_atTop
    (by positivity : 0 < 1 + δ)).atTop_div_const hζ)

omit [IsProbabilityMeasure P] in
/-- [INC-P019, proof of Lemma `lem:pairbox`, Step 2] If the second arm is the worse one, the pair is
confirmed with probability at most `e^{-(1+δ) j}`. -/
lemma eventually_measureReal_confirmed_le {F : Set (Measure ℝ)} (hLP : LP.IsTypical P)
    (hLQ : LQ.IsTypical Q) {ζ δ : ℝ} (hζ : 0 < ζ) (hδ : 0 < δ)
    (hζK : ENNReal.ofReal ζ < LMLExplore.Bandits.dInf F P Q[id]) (hR₁ : R₁ ∈ F)
    (h : R₂[id] < R₁[id]) : ∀ᶠ j : ℕ in atTop,
      ((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit R₁ R₂))).real
        {p | Passes LP LQ (fun a i ↦ p.2 i a) (confirmSize ζ δ j) (j ^ 2)} ≤
          Real.exp (-((1 + δ) * j)) := by
  by_cases hQ : Q = R₂
  · subst hQ
    have h1 := eventually_measureReal_typical_le (R := R₁) hLP hζ.le
      (hζK.trans_le (LMLExplore.Bandits.dInf_le hR₁ h))
    filter_upwards [(tendsto_confirmSize hζ hδ).eventually h1] with j hj
    refine ((measureReal_passes_le _ _).1.trans hj).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    have h2 : (1 + δ) * j / ζ ≤ confirmSize ζ δ j := Nat.le_ceil _
    rwa [div_le_iff₀' hζ] at h2
  · obtain ⟨c, hc, hc'⟩ := exists_ofReal_lt_klDiv hQ
    filter_upwards [(tendsto_pow_atTop two_ne_zero).eventually
      (eventually_measureReal_typical_le hLQ hc.le hc'),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop ((1 + δ) / c)] with j hj hj2
    refine ((measureReal_passes_le _ _).2.trans hj).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    rw [div_le_iff₀' hc] at hj2
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) j]

/-- [INC-P019, proof of Lemma `lem:pairbox`, Step 4] At `(P, Q)`, the pair is confirmed with
probability tending to `1`. -/
lemma tendsto_measureReal_not_confirmed (hLP : LP.IsTypical P) (hLQ : LQ.IsTypical Q) {ζ δ : ℝ}
    (hζ : 0 < ζ) (hδ : 0 < δ) : Tendsto (fun j : ℕ ↦
      ((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit P Q))).real
        {p | ¬ (Passes LP LQ (fun a i ↦ p.2 i a) ⌈√(j : ℝ)⌉₊ ⌈√(j : ℝ)⌉₊ ∧
          Passes LP LQ (fun a i ↦ p.2 i a) (confirmSize ζ δ j) (j ^ 2))}) atTop (𝓝 0) := by
  have hlim {L : SampleSets} {R : Measure ℝ} [IsProbabilityMeasure R] (hL : L.IsTypical R) :
      Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ R).real (L n)ᶜ) atTop (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hL.tendsto_one
    have h2 := h1.const_sub 1
    rw [ENNReal.toReal_one, sub_self] at h2
    exact h2.congr fun n ↦ (probReal_compl_eq_one_sub (L.measurableSet n)).symm
  have hs : Tendsto (fun j : ℕ ↦ ⌈√(j : ℝ)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h0 := (((hlim hLP).comp hs).add ((hlim hLQ).comp hs)).add
    (((hlim hLP).comp (tendsto_confirmSize hζ hδ)).add
      ((hlim hLQ).comp (tendsto_pow_atTop two_ne_zero)))
  simp only [add_zero] at h0
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun j ↦ ?_) h0
  have hP (m : ℕ) := (measureReal_stack_mem (R₁ := P) (R₂ := Q) 0 (LP.measurableSet m).compl).le
  have hQ (m : ℕ) := (measureReal_stack_mem (R₁ := P) (R₂ := Q) 1 (LQ.measurableSet m).compl).le
  refine (measureReal_mono fun p hp ↦ ?_).trans ((measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add (hP _) (hQ _)))
    ((measureReal_union_le _ _).trans (add_le_add (hP _) (hQ _)))))
  simp only [Passes, Set.mem_ofPred_eq, not_and_or] at hp
  exact hp

end Passes

end Incognita.P019
