/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.ForMathlib.Probability.Moments.Hoeffding
public import Incognita.P019.DuelLaw
public import Incognita.P019.Votes

/-! # P019, `lem:oneduel` and `lem:errors`: the errors of the tests are unlikely

* `one_duel` [INC-P019, Lemma `lem:oneduel`]: the verdict of a duel is wrong with probability at
  most `4 κ₀ β_j e^{-β_j}` (`exists_measureReal_wrongVerdict_le`, by Markov's inequality), so the
  bounds of Lemma `lem:votes` hold for the verdicts of `4 m_j` independent duels.
* `errors` [INC-P019, Lemma `lem:errors`]: the events `ℬ¹_j`, `ℬ²_j` and `ℬ³_j` have probabilities
  at most `K² e^{-3j/2}`, `K² e^{-(1 + η_j/4) j}` and `e^{-j^{1/3}}` for `j` large. The votes on two
  arms are in `eventually_votes_le`, the sums of the costs in `measureReal_sum_duelPulls_le`, and
  the two are combined for the event `ℬ³_j` in `exists_atypical_le`. -/

@[expose] public section

open MeasureTheory Learning Bandits Finset Filter Topology Incognita.BatchedBandits
  Incognita.BatchedBandits.Lift Incognita.StochasticBandits

open ProbabilityTheory hiding beta

namespace Incognita.P019

/-! ### One duel -/

/-- [INC-P019, proof of Lemma `lem:oneduel`] Markov's inequality for the number of pulls of the
worse arm. -/
private lemma measureReal_half_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β₀ : ℝ}
    {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f P) {C κ₀ : ℝ}
    (hβ : 1 ≤ β₀) (hC : C ≤ κ₀) (hκ : 1 ≤ κ₀) {j : ℕ}
    (h : ∫ ω, f ω ∂P ≤ C * Real.log (duelLength β₀ j)) :
    P.real {ω | (duelLength β₀ j : ℝ) / 2 ≤ f ω} ≤
      4 * κ₀ * beta β₀ j * Real.exp (-beta β₀ j) := by
  have hb := one_le_beta hβ j
  have hT3 : (3 : ℝ) ≤ duelLength β₀ j := by exact_mod_cast three_le_duelLength hβ j
  have hlog : Real.log (duelLength β₀ j) ≤ 2 * beta β₀ j := by
    refine (Real.log_le_log (by linarith) (duelLength_le_two_mul_exp hβ j)).trans ?_
    rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    linarith [Real.log_two_lt_d9]
  have hlog0 : 0 ≤ Real.log (duelLength β₀ j) := Real.log_nonneg (by linarith)
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf0) hf (duelLength β₀ j / 2 : ℝ)
  have h2 : ∫ ω, f ω ∂P ≤ 2 * κ₀ * beta β₀ j :=
    h.trans ((mul_le_mul_of_nonneg_right hC hlog0).trans (by nlinarith))
  have h3 : Real.exp (beta β₀ j) ≤ duelLength β₀ j := Nat.le_ceil _
  have h4 : Real.exp (beta β₀ j) * P.real {ω | (duelLength β₀ j : ℝ) / 2 ≤ f ω} ≤
      4 * κ₀ * beta β₀ j := by
    have h5 := mul_le_mul_of_nonneg_right h3
      (measureReal_nonneg (μ := P) (s := {ω | (duelLength β₀ j : ℝ) / 2 ≤ f ω}))
    have h6 : (duelLength β₀ j / 2 : ℝ) * P.real {ω | (duelLength β₀ j : ℝ) / 2 ≤ f ω} ≤
        ∫ ω, f ω ∂P := h1
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h4

/-- [INC-P019, Lemma `lem:oneduel`, first claim] The verdict of a duel on two laws of different
means is wrong with probability at most `4 κ₀ β_j e^{-β_j}`, where `κ₀` does not depend on `β₀`. -/
lemma exists_measureReal_wrongVerdict_le {F : Set (Measure ℝ)} {box : Algorithm Unit (Fin 2) ℝ}
    (hbox : IsLogarithmicBox F box) {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F) (hPQ : P[id] ≠ Q[id]) :
    ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧ ∀ β₀ : ℝ, 1 ≤ β₀ → ∀ j : ℕ,
      (trajMeasure box (Environment.bandit (pairBandit P Q))).real
        {ω | ¬ ((pullCount IT.action 0 (duelLength β₀ j) ω : ℝ) ≤ duelLength β₀ j / 2 ↔
          P[id] < Q[id])} ≤ 4 * κ₀ * beta β₀ j * Real.exp (-beta β₀ j) := by
  rcases lt_or_gt_of_ne hPQ with h | h
  · obtain ⟨⟨C, hC⟩, -⟩ := hbox P hP Q hQ h
    refine ⟨max 1 C, le_max_left _ _, fun β₀ hβ j ↦ (measureReal_mono fun ω hω ↦ ?_).trans
      (measureReal_half_le (fun ω ↦ Nat.cast_nonneg _)
        (integrable_pullCount IT.measurable_action 0 (duelLength β₀ j)) hβ (le_max_right _ _)
        (le_max_left _ _) (hC _ (by have := three_le_duelLength hβ j; omega)))⟩
    simp only [Set.mem_ofPred_eq, h, iff_true, not_le] at hω ⊢
    exact hω.le
  · obtain ⟨-, C, hC⟩ := hbox Q hQ P hP h
    refine ⟨max 1 C, le_max_left _ _, fun β₀ hβ j ↦ (measureReal_mono fun ω hω ↦ ?_).trans
      (measureReal_half_le (fun ω ↦ Nat.cast_nonneg _)
        (integrable_pullCount IT.measurable_action 1 (duelLength β₀ j)) hβ (le_max_right _ _)
        (le_max_left _ _) (hC _ (by have := three_le_duelLength hβ j; omega)))⟩
    have hsum : pullCount IT.action 0 (duelLength β₀ j) ω +
        pullCount IT.action 1 (duelLength β₀ j) ω = duelLength β₀ j := by
      simpa using sum_pullCount (A := IT.action) (t := duelLength β₀ j) (ω := ω)
    have hsum' : (pullCount IT.action 0 (duelLength β₀ j) ω : ℝ) +
        pullCount IT.action 1 (duelLength β₀ j) ω = duelLength β₀ j := by exact_mod_cast hsum
    simp only [Set.mem_ofPred_eq, h.not_gt, iff_false, not_not] at hω ⊢
    linarith

/-- [INC-P019, Lemma `lem:oneduel`, second claim] The bounds of Lemma `lem:votes` with `b = β_j`,
`η = η_j` and `m = m_j`, for `4 m_j` independent variables of law `ρ j`, if a variable of this law
satisfies `r j` ("the verdict is wrong") with probability at most `4 κ₀ β_j e^{-β_j}`. -/
private lemma eventually_votes_le_of_law {β₀ κ₀ : ℝ} (hκ : 1 ≤ κ₀) {ρ : ℕ → Measure ℕ}
    {r : ℕ → ℕ → Prop} [∀ j n, Decidable (r j n)]
    (hr : ∀ j, (ρ j).real {n | r j n} ≤ 4 * κ₀ * beta β₀ j * Real.exp (-beta β₀ j)) :
    ∀ᶠ j : ℕ in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (Y : ℕ → Ω → ℕ),
      (∀ i < 4 * numDuels β₀ j, HasLaw (Y i) (ρ j) μ) →
      iIndepFun (fun i : Fin (4 * numDuels β₀ j) ↦ Y i) μ →
        μ.real {ω | (1 - eta β₀ j) * numDuels β₀ j ≤ #{i ∈ range (numDuels β₀ j) | r j (Y i ω)}} ≤
          Real.exp (-((1 + eta β₀ j / 4) * j)) ∧
        μ.real {ω | 2 * numDuels β₀ j ≤ #{i ∈ range (4 * numDuels β₀ j) | r j (Y i ω)}} ≤
          Real.exp (-(3 * j / 2)) ∧
        μ.real {ω | eta β₀ j * numDuels β₀ j < #{i ∈ range (numDuels β₀ j) | r j (Y i ω)}} ≤
          Real.exp (-(numDuels β₀ j / (2 * beta β₀ j))) := by
  obtain ⟨b₀, hb₀⟩ := exists_votes_le hκ
  filter_upwards [(tendsto_beta β₀).eventually_ge_atTop b₀] with j hj Ω _ μ Y hY hind
  refine hb₀ (beta β₀ j) hj j (numDuels β₀ j) (Nat.le_ceil _) (p := fun i ω ↦ r j (Y i ω))
    (iIndepSet_preimage hind (S := fun _ ↦ {n | r j n}) fun _ ↦ .of_discrete) fun i hi ↦
      le_trans (le_of_eq ?_) (hr j)
  rw [← (hY i hi).map_eq, map_measureReal_apply_of_aemeasurable (hY i hi).aemeasurable .of_discrete]
  rfl

/-- [INC-P019, Lemma `lem:oneduel`] Let `F` be a class, `box` a logarithmic box on `F` and
`P, Q ∈ F` with `m(P) ≠ m(Q)`. There is `κ₀ ≥ 1`, which depends on `box`, `P`, `Q` only, such that
for every `j ≥ 1`, when the box plays the instance `(P, Q)` for `T_j` rounds, the verdict of
Definition `def:duel` is wrong with probability at most `4 κ₀ β_j e^{-β_j}`. Consequently, for `j`
larger than a number that depends on `box`, `β₀`, `P`, `Q`, the bounds (i) to (iii) of Lemma
`lem:votes` hold for the verdicts of `4 m_j` independent such runs, with `b = β_j`, `η = η_j` and
`m = m_j`. The hypothesis that `F` is a class is not used. -/
theorem one_duel {F : Set (Measure ℝ)} (_hF : IsLawClass F)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F)
    (hPQ : P[id] ≠ Q[id]) :
    ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧ ∀ β₀ : ℝ, 1 ≤ β₀ →
      (∀ j : ℕ, 1 ≤ j → (trajMeasure box (Environment.bandit (pairBandit P Q))).real
        {ω | ¬ ((pullCount IT.action 0 (Lift.duelLength β₀ j) ω : ℝ) ≤ Lift.duelLength β₀ j / 2 ↔
          P[id] < Q[id])} ≤ 4 * κ₀ * Lift.beta β₀ j * Real.exp (-Lift.beta β₀ j)) ∧
      ∀ᶠ j : ℕ in atTop, ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Y : ℕ → Ω → ℕ),
        (∀ i < 4 * Lift.numDuels β₀ j, HasLaw (Y i)
          ((trajMeasure box (Environment.bandit (pairBandit P Q))).map
            (pullCount IT.action 0 (Lift.duelLength β₀ j))) μ) →
        iIndepFun (fun i : Fin (4 * Lift.numDuels β₀ j) ↦ Y i) μ →
          μ.real {ω | (1 - Lift.eta β₀ j) * Lift.numDuels β₀ j ≤
              #{i ∈ Finset.range (Lift.numDuels β₀ j) |
                ¬ ((Y i ω : ℝ) ≤ Lift.duelLength β₀ j / 2 ↔ P[id] < Q[id])}} ≤
            Real.exp (-((1 + Lift.eta β₀ j / 4) * j)) ∧
          μ.real {ω | 2 * Lift.numDuels β₀ j ≤
              #{i ∈ Finset.range (4 * Lift.numDuels β₀ j) |
                ¬ ((Y i ω : ℝ) ≤ Lift.duelLength β₀ j / 2 ↔ P[id] < Q[id])}} ≤
            Real.exp (-(3 * j / 2)) ∧
          μ.real {ω | Lift.eta β₀ j * Lift.numDuels β₀ j <
              #{i ∈ Finset.range (Lift.numDuels β₀ j) |
                ¬ ((Y i ω : ℝ) ≤ Lift.duelLength β₀ j / 2 ↔ P[id] < Q[id])}} ≤
            Real.exp (-(Lift.numDuels β₀ j / (2 * Lift.beta β₀ j))) := by
  obtain ⟨κ₀, hκ, hq⟩ := exists_measureReal_wrongVerdict_le hbox hP hQ hPQ
  refine ⟨κ₀, hκ, fun β₀ hβ ↦ ⟨fun j _ ↦ hq β₀ hβ j, ?_⟩⟩
  have h := eventually_votes_le_of_law (β₀ := β₀) hκ
    (ρ := fun j ↦ (trajMeasure box (Environment.bandit (pairBandit P Q))).map
      (pullCount IT.action 0 (duelLength β₀ j)))
    (r := fun j n ↦ ¬ ((n : ℝ) ≤ duelLength β₀ j / 2 ↔ P[id] < Q[id])) fun j ↦ by
      rw [map_measureReal_apply (measurable_pullCount IT.measurable_action 0 _) .of_discrete]
      exact hq β₀ hβ j
  exact h.mono fun j hj Ω _ μ _ Y hY hind ↦ hj Ω μ Y hY hind

/-! ### The votes and the costs of the duels of a pair of arms -/

section Law

variable {F : Set (Measure ℝ)} {α : Type*} [MeasurableSpace α] {box : Algorithm Unit (Fin 2) ℝ}
  {β₀ : ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν]

/-- [INC-P019, Lemmas `lem:votes` and `lem:oneduel`] The wrong votes on two arms, `c` being worse
than `d`, for the chains `(c, d)` and `(d, c)`. -/
lemma eventually_votes_le (hF : IsLawClass F) (hbox : IsLogarithmicBox F box) (hβ : 1 ≤ β₀)
    (hν : ∀ a, ν a ∈ F) {c d : α} (hcd : (ν c)[id] < (ν d)[id]) : ∀ᶠ j : ℕ in atTop,
    ((seedLaw α).prod (streamMeasure ν)).real {p | worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j c d
      (4 * numDuels β₀ j) ≤ 2 * numDuels β₀ j} ≤ Real.exp (-(3 * j / 2)) ∧
    ((seedLaw α).prod (streamMeasure ν)).real {p | 2 * numDuels β₀ j <
      worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j d c (4 * numDuels β₀ j)} ≤
        Real.exp (-(3 * j / 2)) ∧
    ((seedLaw α).prod (streamMeasure ν)).real {p | (1 - eta β₀ j) * numDuels β₀ j ≤
      worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j d c (numDuels β₀ j)} ≤
        Real.exp (-((1 + eta β₀ j / 4) * j)) ∧
    ((seedLaw α).prod (streamMeasure ν)).real {p | (worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j c d
      (numDuels β₀ j) : ℝ) < (1 - eta β₀ j) * numDuels β₀ j} ≤
        Real.exp (-(numDuels β₀ j / (2 * beta β₀ j))) := by
  have hX : Measurable fun (p : Seed α × (ℕ → α → ℝ)) a i ↦ p.2 i a := by fun_prop
  have hne : c ≠ d := fun h ↦ hcd.ne (by rw [h])
  have hlaw (c d : α) (hne : c ≠ d) (j : ℕ) := iIndepFun_duelPulls box ν β₀ hne j
  have hL (c d : α) (hne : c ≠ d) (j κ : ℕ) : HasLaw
      (fun p : Seed α × (ℕ → α → ℝ) ↦ duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ)
      ((trajMeasure box (Environment.bandit (pairBandit (ν c) (ν d)))).map
        (pullCount IT.action 0 (duelLength β₀ j))) ((seedLaw α).prod (streamMeasure ν)) :=
    ⟨(measurable_duelPulls box β₀ measurable_fst hX j c d κ).aemeasurable, (hlaw c d hne j).2 κ⟩
  obtain ⟨_, _, h⟩ := one_duel hF hbox (hν c) (hν d) hcd.ne
  obtain ⟨_, _, h'⟩ := one_duel hF hbox (hν d) (hν c) hcd.ne'
  have hcount (c d : α) (j n : ℕ) (p : Seed α × (ℕ → α → ℝ)) :
      worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j c d n = #{κ ∈ range n |
        (duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ : ℝ) ≤ duelLength β₀ j / 2} := by
    rw [card_filter]
    rfl
  have hcount' (c d : α) (j n : ℕ) (p : Seed α × (ℕ → α → ℝ)) :
      (worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j c d n : ℝ) + #{κ ∈ range n |
        ¬ (duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ : ℝ) ≤ duelLength β₀ j / 2} = n := by
    rw [hcount]
    exact_mod_cast (card_filter_add_card_filter_not _).trans (card_range n)
  filter_upwards [(h β₀ hβ).2, (h' β₀ hβ).2] with j h h'
  obtain ⟨-, h2, h3⟩ := h _ _ _ (fun κ _ ↦ hL c d hne j κ)
    ((hlaw c d hne j).1.precomp Fin.val_injective)
  obtain ⟨h1', h2', -⟩ := h' _ _ _ (fun κ _ ↦ hL d c hne.symm j κ)
    ((hlaw d c hne.symm j).1.precomp Fin.val_injective)
  simp only [hcd, iff_true] at h2 h3
  simp only [hcd.not_gt, iff_false, not_not] at h1' h2'
  refine ⟨(measureReal_mono fun p hp ↦ ?_).trans h2, (measureReal_mono fun p hp ↦ ?_).trans h2',
    (measureReal_mono fun p hp ↦ ?_).trans h1', (measureReal_mono fun p hp ↦ ?_).trans h3⟩
  · have h4 := hcount' c d j (4 * numDuels β₀ j) p
    have h5 : (worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j c d (4 * numDuels β₀ j) : ℝ) ≤
      2 * numDuels β₀ j := by exact_mod_cast hp
    push_cast at h4
    have h6 : (2 * numDuels β₀ j : ℝ) ≤ #{κ ∈ range (4 * numDuels β₀ j) |
      ¬ (duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ : ℝ) ≤ duelLength β₀ j / 2} := by linarith
    exact_mod_cast h6
  · rw [Set.mem_ofPred_eq, hcount] at hp
    exact hp.le
  · rw [Set.mem_ofPred_eq, hcount] at hp
    exact hp
  · have h4 := hcount' c d j (numDuels β₀ j) p
    rw [Set.mem_ofPred_eq] at hp ⊢
    linarith

/-- [INC-P019, proof of Lemma `lem:errors`, Step 2] The sum of the costs of `n` duels differs from
its mean by `n`, in one direction or in the other, with probability at most `exp(-2 n / T_j²)`. -/
lemma measureReal_sum_duelPulls_le {c d : α} (hne : c ≠ d) (j : ℕ) {n : ℕ} (hn : 0 < n) :
    ((seedLaw α).prod (streamMeasure ν)).real {p | n * (expectedCost box β₀ ν j c d + 1) ≤
      ∑ κ ∈ range n, (duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ : ℝ)} ≤
        Real.exp (-2 * n / (duelLength β₀ j : ℝ) ^ 2) ∧
    ((seedLaw α).prod (streamMeasure ν)).real {p |
      ∑ κ ∈ range n, (duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ : ℝ) ≤
        n * (expectedCost box β₀ ν j c d - 1)} ≤
        Real.exp (-2 * n / (duelLength β₀ j : ℝ) ^ 2) := by
  have hX : Measurable fun (p : Seed α × (ℕ → α → ℝ)) a i ↦ p.2 i a := by fun_prop
  obtain ⟨hi, he⟩ := iIndepFun_duelPulls box ν β₀ hne j
  have hI := hi.comp (fun _ (n : ℕ) ↦ (n : ℝ)) fun _ ↦ measurable_from_nat
  have hm0 (κ : ℕ) := measurable_duelPulls box β₀ measurable_fst hX j c d κ
  have hm (κ : ℕ) : AEMeasurable (fun p : Seed α × (ℕ → α → ℝ) ↦
      (duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ : ℝ))
      ((seedLaw α).prod (streamMeasure ν)) :=
    (measurable_from_nat.comp (hm0 κ)).aemeasurable
  have hb (κ : ℕ) : ∀ᵐ p ∂((seedLaw α).prod (streamMeasure ν)),
      (duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ : ℝ) ∈ Set.Icc (0 : ℝ) (duelLength β₀ j) :=
    ae_of_all _ fun p ↦ ⟨Nat.cast_nonneg _, by exact_mod_cast duelCost_le box _ _ _ _ _⟩
  have hmean (κ : ℕ) : ∫ p, (duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j c d κ : ℝ)
      ∂((seedLaw α).prod (streamMeasure ν)) = expectedCost box β₀ ν j c d := by
    have hN : AEStronglyMeasurable (fun n : ℕ ↦ (n : ℝ)) ((trajMeasure box (Environment.bandit
        (pairBandit (ν c) (ν d)))).map (pullCount IT.action 0 (duelLength β₀ j))) :=
      measurable_from_nat.aestronglyMeasurable
    have h1 := integral_map (measurable_pullCount IT.measurable_action 0 _).aemeasurable hN
    rw [← he κ] at hN h1
    exact (integral_map (hm0 κ).aemeasurable hN).symm.trans h1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : -2 * (n : ℝ) ^ 2 / (n * (duelLength β₀ j - 0 : ℝ) ^ 2) =
      -2 * n / (duelLength β₀ j : ℝ) ^ 2 := by
    rw [sub_zero, show -2 * (n : ℝ) ^ 2 = n * (-2 * n) by ring, mul_div_mul_left _ _ hn']
  rw [← he]
  constructor
  · rw [mul_add_one]
    exact measureReal_add_le_sum_range_le_of_mem_Icc hI hm hb hmean n n.cast_nonneg
  · rw [mul_sub_one]
    exact measureReal_sum_range_le_sub_le_of_mem_Icc hI hm hb hmean n n.cast_nonneg

/-- [INC-P019, proof of Lemma `lem:errors`, Step 2] The exponents of the bounds on `ℬ³_j`, for `j`
large: `J_j / T_j²`, `m_j / T_j²` and `m_j / β_j` are at least of the order of `j^{3/8}`. -/
private lemma exists_exponents_atypical (hβ : 1 ≤ β₀) : ∃ a : ℝ, 0 < a ∧ ∀ᶠ j : ℕ in atTop,
    0 < numMeanDuels j ∧ 0 < numDuels β₀ j ∧
    Real.exp (-2 * numMeanDuels j / (duelLength β₀ j : ℝ) ^ 2) ≤
      Real.exp (-a * (j : ℝ) ^ (3 / 8 : ℝ)) ∧
    Real.exp (-2 * numDuels β₀ j / (duelLength β₀ j : ℝ) ^ 2) ≤
      Real.exp (-a * (j : ℝ) ^ (3 / 8 : ℝ)) ∧
    Real.exp (-(numDuels β₀ j / (2 * beta β₀ j))) ≤ Real.exp (-a * (j : ℝ) ^ (3 / 8 : ℝ)) := by
  let a : ℝ := (2 * Real.exp (2 * β₀))⁻¹
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.one_le_exp (show 0 ≤ 2 * β₀ by
    linarith)])
  refine ⟨a, ha, ?_⟩
  filter_upwards [eventually_beta_le_mul_rpow β₀ (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 4 by norm_num), eventually_ge_atTop 1] with j hbj hj
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hpow (r s t : ℝ) (h : r + s = t) : (j : ℝ) ^ r * (j : ℝ) ^ s = (j : ℝ) ^ t := by
    rw [← Real.rpow_add (by linarith), h]
  have hj0 : 0 < (j : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hT3 : (3 : ℝ) ≤ duelLength β₀ j := by exact_mod_cast three_le_duelLength hβ j
  have hb := one_le_beta hβ j
  have hmb : (j : ℝ) ≤ numDuels β₀ j * beta β₀ j :=
    le_trans (by nlinarith [eta_mem hβ j]) (le_numDuels_mul_beta hβ j)
  have hJ : (j : ℝ) ^ (1 / 2 : ℝ) ≤ numMeanDuels j := by
    rw [← Real.sqrt_eq_rpow]
    exact Nat.le_ceil _
  -- `β_j² ≤ √j / 4`
  have hb2 : beta β₀ j * beta β₀ j ≤ (j : ℝ) ^ (1 / 2 : ℝ) / 4 := by
    calc beta β₀ j * beta β₀ j
      _ ≤ 1 / 2 * (j : ℝ) ^ (1 / 4 : ℝ) * (1 / 2 * (j : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
      _ = (j : ℝ) ^ (1 / 4 : ℝ) * (j : ℝ) ^ (1 / 4 : ℝ) / 4 := by ring
      _ = (j : ℝ) ^ (1 / 2 : ℝ) / 4 := by rw [hpow _ _ (1 / 2) (by norm_num)]
  have h11 : (j : ℝ) ^ (1 / 2 : ℝ) * (j : ℝ) ^ (1 / 2 : ℝ) = j := by
    rw [hpow _ _ 1 (by norm_num), Real.rpow_one]
  have hm : (j : ℝ) ^ (1 / 2 : ℝ) ≤ numDuels β₀ j := by
    refine le_of_mul_le_mul_right (le_trans ?_ hmb) (show 0 < beta β₀ j by linarith)
    calc (j : ℝ) ^ (1 / 2 : ℝ) * beta β₀ j
      _ ≤ (j : ℝ) ^ (1 / 2 : ℝ) * (j : ℝ) ^ (1 / 2 : ℝ) := by gcongr; nlinarith
      _ = j := h11
  have hT : (duelLength β₀ j : ℝ) ^ 2 ≤ 2 * a⁻¹ * (j : ℝ) ^ (1 / 8 : ℝ) := by
    calc (duelLength β₀ j : ℝ) ^ 2
      _ ≤ (2 * Real.exp β₀ * (j : ℝ) ^ (1 / 16 : ℝ)) ^ 2 := by
          gcongr
          exact duelLength_le hβ hj
      _ = 2 * a⁻¹ * (j : ℝ) ^ (1 / 8 : ℝ) := by
          rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity), ← Real.exp_natCast_mul,
            inv_inv, show (1 / 16 : ℝ) * (2 : ℕ) = 1 / 8 by norm_num]
          push_cast
          ring
  have hexp {n : ℕ} (hn : (j : ℝ) ^ (1 / 2 : ℝ) ≤ n) :
      Real.exp (-2 * n / (duelLength β₀ j : ℝ) ^ 2) ≤ Real.exp (-a * (j : ℝ) ^ (3 / 8 : ℝ)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_mul, neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    calc a * (j : ℝ) ^ (3 / 8 : ℝ) * (duelLength β₀ j : ℝ) ^ 2
      _ ≤ a * (j : ℝ) ^ (3 / 8 : ℝ) * (2 * a⁻¹ * (j : ℝ) ^ (1 / 8 : ℝ)) := by gcongr
      _ = a * a⁻¹ * 2 * ((j : ℝ) ^ (3 / 8 : ℝ) * (j : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ ≤ 2 * n := by
          rw [hpow _ _ (1 / 2) (by norm_num), mul_inv_cancel₀ ha.ne', one_mul]
          linarith
  refine ⟨by exact_mod_cast hj0.trans_le hJ, by exact_mod_cast hj0.trans_le hm, hexp hJ, hexp hm,
    Real.exp_le_exp.2 ?_⟩
  rw [neg_mul, neg_le_neg_iff, le_div_iff₀ (by linarith)]
  refine le_of_mul_le_mul_right (le_trans ?_ hmb) (show 0 < beta β₀ j by linarith)
  have h38 : (j : ℝ) ^ (3 / 8 : ℝ) ≤ (j : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hj' (by norm_num)
  calc a * (j : ℝ) ^ (3 / 8 : ℝ) * (2 * beta β₀ j) * beta β₀ j
    _ = a * (j : ℝ) ^ (3 / 8 : ℝ) * 2 * (beta β₀ j * beta β₀ j) := by ring
    _ ≤ 1 * (j : ℝ) ^ (1 / 2 : ℝ) * 2 * ((j : ℝ) ^ (1 / 2 : ℝ) / 4) := by
        gcongr
    _ = (j : ℝ) ^ (1 / 2 : ℝ) * (j : ℝ) ^ (1 / 2 : ℝ) / 2 := by ring
    _ ≤ j := by rw [h11]; linarith

/-- [INC-P019, proof of Lemma `lem:errors`, Step 2] The part of `ℬ³_j` that concerns two arms, `c`
being worse than `o`. -/
lemma exists_atypical_le (hF : IsLawClass F) (hbox : IsLogarithmicBox F box) (hβ : 1 ≤ β₀)
    (hν : ∀ a, ν a ∈ F) : ∃ a : ℝ, 0 < a ∧ ∀ c o : α, (ν c)[id] < (ν o)[id] → ∀ᶠ j : ℕ in atTop,
      ((seedLaw α).prod (streamMeasure ν)).real {p |
        1 < |meanCost box β₀ p.1 (fun a i ↦ p.2 i a) j c o - expectedCost box β₀ ν j c o| ∨
        numDuels β₀ j * (expectedCost box β₀ ν j c o + 1) <
          testCost box β₀ p.1 (fun a i ↦ p.2 i a) j c o ∨
        worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j c o (numDuels β₀ j) <
          (1 - eta β₀ j) * numDuels β₀ j} ≤ 4 * Real.exp (-a * (j : ℝ) ^ (3 / 8 : ℝ)) := by
  obtain ⟨a, ha, hexp⟩ := exists_exponents_atypical hβ
  refine ⟨a, ha, fun c o hco ↦ ?_⟩
  have hne : c ≠ o := fun h ↦ hco.ne (by rw [h])
  filter_upwards [eventually_votes_le hF hbox hβ hν hco, hexp] with j ⟨_, _, _, h3⟩
    ⟨hJ, hm, e1, e2, e3⟩
  have h1 := measureReal_sum_duelPulls_le (box := box) (β₀ := β₀) (ν := ν) hne j hJ
  have h2 := (measureReal_sum_duelPulls_le (box := box) (β₀ := β₀) (ν := ν) hne j hm).1
  refine ((measureReal_mono (fun p hp ↦ ?_)).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))).trans
    ((add_le_add (add_le_add h1.1 h1.2) (add_le_add h2 h3)).trans (by linarith))
  have hJ0 : (0 : ℝ) < numMeanDuels j := by exact_mod_cast hJ
  rcases hp with h | h | h
  · left
    rcases lt_abs.1 h with h | h
    · left
      have h4 : expectedCost box β₀ ν j c o + 1 <
        meanCost box β₀ p.1 (fun a i ↦ p.2 i a) j c o := by linarith
      rw [meanCost, lt_div_iff₀ hJ0] at h4
      simp only [Set.mem_ofPred_eq]
      linarith
    · right
      have h4 : meanCost box β₀ p.1 (fun a i ↦ p.2 i a) j c o <
        expectedCost box β₀ ν j c o - 1 := by linarith
      rw [meanCost, div_lt_iff₀ hJ0] at h4
      simp only [Set.mem_ofPred_eq]
      linarith
  · right; left
    simp only [testCost, Nat.cast_sum] at h
    exact h.le
  · right; right
    exact h

end Law

/-! ### The failures -/

/-- [INC-P019, proof of Lemma `lem:errors`] The union bound over the pairs of arms. -/
private lemma measureReal_le_card_sq_mul {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [Fintype α] [Nonempty α] {B : Set Ω} {E : α → α → Set Ω}
    (hB : ∀ ω ∈ B, ∃ c d, ω ∈ E c d) {ε : ℝ} (hε : 0 ≤ ε) (hE : ∀ c d, P.real (E c d) ≤ ε) :
    P.real B ≤ (Fintype.card α : ℝ) ^ 2 * ε := by
  refine (measureReal_mono (s₂ := ⋃ i : α × α, E i.1 i.2) fun ω hω ↦ ?_).trans
    (LMLExplore.measureReal_iUnion_le_of_le_div_card (by positivity) fun i ↦ ?_)
  · obtain ⟨c, d, h⟩ := hB ω hω
    exact Set.mem_iUnion.2 ⟨(c, d), h⟩
  · have hK : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Fintype.card_prod, Nat.cast_mul, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hK)]
    exact hE i.1 i.2

/-- [INC-P019, proof of Lemma `lem:errors`, Step 2] `C e^{-a j^{3/8}} ≤ e^{-j^{1/3}}` for `j`
large. -/
private lemma eventually_mul_exp_le {a C : ℝ} (ha : 0 < a) (hC : 1 ≤ C) : ∀ᶠ j : ℕ in atTop,
    C * Real.exp (-a * (j : ℝ) ^ (3 / 8 : ℝ)) ≤ Real.exp (-(j : ℝ) ^ (1 / 3 : ℝ)) := by
  have h := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 24 by norm_num)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop ((1 + Real.log C) / a)
  filter_upwards [h, eventually_ge_atTop 1] with j h hj
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : 1 ≤ (j : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hj' (by norm_num)
  have h2 : (j : ℝ) ^ (3 / 8 : ℝ) = (j : ℝ) ^ (1 / 3 : ℝ) * (j : ℝ) ^ (1 / 24 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have h3 := Real.log_nonneg hC
  have h4 : 1 + Real.log C ≤ (j : ℝ) ^ (1 / 24 : ℝ) * a := (div_le_iff₀ ha).1 h
  rw [← Real.exp_log (show 0 < C by linarith), ← Real.exp_add, h2]
  refine Real.exp_le_exp.2 ?_
  nlinarith [mul_le_mul_of_nonneg_left h4 (zero_le_one.trans h1)]

/-- [INC-P019, Lemma `lem:errors`] For `j` large, `ℙ(ℬ¹_j) ≤ K² e^{-3j/2}`,
`ℙ(ℬ²_j) ≤ K² e^{-(1 + η_j/4) j}` and `ℙ(ℬ³_j) ≤ e^{-j^{1/3}}`. The measurability of the singletons
is not used. -/
@[nolint unusedArguments]
theorem errors {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (hK : 2 ≤ Fintype.card α) (e : Fin (Fintype.card α) ≃ α) {box : Algorithm Unit (Fin 2) ℝ}
    (hbox : IsLogarithmicBox F box) {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) (ν : Kernel α ℝ) [IsMarkovKernel ν]
    (hν : ν ∈ productClass (fun _ ↦ F)) :
    ∀ᶠ j : ℕ in atTop,
      ((Lift.seedLaw α).prod (streamMeasure ν)).real
          {p | (p.1, fun a i ↦ p.2 i a) ∈ Lift.wrongVote e box β₀ ν j} ≤
        (Fintype.card α : ℝ) ^ 2 * Real.exp (-(3 * j / 2)) ∧
      ((Lift.seedLaw α).prod (streamMeasure ν)).real
          {p | (p.1, fun a i ↦ p.2 i a) ∈ Lift.wrongVerdicts box β₀ ν j} ≤
        (Fintype.card α : ℝ) ^ 2 * Real.exp (-((1 + Lift.eta β₀ j / 4) * j)) ∧
      ((Lift.seedLaw α).prod (streamMeasure ν)).real
          {p | (p.1, fun a i ↦ p.2 i a) ∈ Lift.atypicalCost box β₀ ν j} ≤
        Real.exp (-(j : ℝ) ^ (1 / 3 : ℝ)) := by
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨a, ha, h3⟩ := exists_atypical_le hF hbox hβ₀ hν
  have hC : (1 : ℝ) ≤ (Fintype.card α : ℝ) ^ 2 * 4 := by
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hK
    nlinarith
  have h12 := eventually_all.2 fun c ↦ eventually_all.2 fun d ↦ eventually_imp_distrib_left.2
    fun h : (ν c)[id] < (ν d)[id] ↦ eventually_votes_le hF hbox hβ₀ hν h
  have h3 := eventually_all.2 fun c ↦ eventually_all.2 fun d ↦ eventually_imp_distrib_left.2
    fun h : (ν c)[id] < (ν d)[id] ↦ h3 c d h
  filter_upwards [h12, h3, eventually_mul_exp_le ha hC] with j h12 h3 hj
  refine ⟨measureReal_le_card_sq_mul (E := fun c d ↦ {p | (ν c)[id] < (ν d)[id] ∧
      Beats e box β₀ p.1 (fun a i ↦ p.2 i a) j c d}) (fun p hp ↦ hp) (Real.exp_pos _).le
        fun c d ↦ ?_,
    measureReal_le_card_sq_mul (E := fun o d ↦ {p | (ν d)[id] < (ν o)[id] ∧
      (1 - eta β₀ j) * numDuels β₀ j ≤ worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j o d
        (numDuels β₀ j)}) ?_ (Real.exp_pos _).le
        fun o d ↦ ?_,
    (measureReal_le_card_sq_mul (E := fun c o ↦ {p | (ν c)[id] < (ν o)[id] ∧
      (1 < |meanCost box β₀ p.1 (fun a i ↦ p.2 i a) j c o - expectedCost box β₀ ν j c o| ∨
        numDuels β₀ j * (expectedCost box β₀ ν j c o + 1) <
          testCost box β₀ p.1 (fun a i ↦ p.2 i a) j c o ∨
        worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j c o (numDuels β₀ j) <
          (1 - eta β₀ j) * numDuels β₀ j)}) ?_
        (by positivity) fun c o ↦ ?_).trans ((mul_assoc _ _ _).symm.trans_le hj)⟩
  · by_cases hcd : (ν c)[id] < (ν d)[id]
    · obtain ⟨h1, h2, -, -⟩ := h12 c d hcd
      simp only [hcd, true_and, Beats]
      split_ifs
      exacts [h1, h2]
    · simp only [hcd, false_and, Set.ofPred_false, measureReal_empty]
      positivity
  · rintro p ⟨o, d, ho, hd, h⟩
    refine ⟨o, d, ?_, h⟩
    unfold gap at ho hd
    linarith
  · by_cases hcd : (ν d)[id] < (ν o)[id]
    · simp only [hcd, true_and]
      exact (h12 d o hcd).2.2.1
    · simp only [hcd, false_and, Set.ofPred_false, measureReal_empty]
      positivity
  · rintro p ⟨c, o, hc, ho, h⟩
    refine ⟨c, o, ?_, h⟩
    unfold gap at ho hc
    linarith
  · by_cases hcd : (ν c)[id] < (ν o)[id]
    · simp only [hcd, true_and]
      exact h3 c o hcd
    · simp only [hcd, false_and, Set.ofPred_false, measureReal_empty]
      positivity

end Incognita.P019
