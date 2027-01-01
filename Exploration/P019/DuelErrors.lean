/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Exploration.P019.DuelLaw
public import Exploration.P019.DuelParams
public import Incognita.BatchedBandits.LiftFailures
public import Incognita.ForMathlib.Probability.Independence.CountEvents
public import Incognita.ForMathlib.Probability.Moments.Hoeffding

/-! # P019, `lem:errors`: the failures of the tests are unlikely

The seeds `u` and the stacks `X` are random variables on a probability space, and the only
hypothesis on their law is the conclusion of [INC-P019, Lemma `lem:chain`(i)]: the costs of the
duels of a chain are independent, with mean `expectedCost`. Then
`e^j (P(ℬ¹_j) + P(ℬ²_j)) → 0` and `j^4 P(ℬ³_j) → 0`. These limits are what the proof of
[INC-P019, Theorem `thm:schedule`] uses of [INC-P019, Lemma `lem:errors`].

Draft (not reviewed, namespace `Incognita.Exploration.P019`), without `sorry`: no frozen
statement uses it yet. It moves to `Incognita/P019/` with the proof that uses it.
-/

@[expose] public section

open MeasureTheory Learning Bandits Finset Filter Topology Incognita Incognita.BatchedBandits
  Incognita.BatchedBandits.Lift

open ProbabilityTheory hiding beta
open Incognita.P019

namespace Incognita.Exploration.P019

/-! ### Votes -/

/-- [INC-P019, proof of Lemma `lem:votes`] Among `n` independent verdicts, each wrong with
probability at most `q`, at least `ρ` are wrong with probability at most `2^n q^ρ`. -/
private lemma measureReal_le_card_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} (h : iIndepSet E P) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) (hE : ∀ κ, P.real (E κ) ≤ q) (n : ℕ) (ρ : ℝ) [∀ ω κ, Decidable (ω ∈ E κ)] :
    P.real {ω | ρ ≤ #{κ ∈ range n | ω ∈ E κ}} ≤ Real.exp (n * Real.log 2 + ρ * Real.log q) := by
  classical
  have h1 : P {ω | ⌈ρ⌉₊ ≤ #{κ ∈ range n | ω ∈ E κ}} ≤
      ENNReal.ofReal (2 ^ n * q ^ ⌈ρ⌉₊) := by
    have h0 := measure_le_card_filter_mem_le h (p := ENNReal.ofReal q) (fun κ ↦ ?_) (range n) ⌈ρ⌉₊
    · refine le_trans (le_of_eq ?_) (h0.trans ?_)
      · congr!
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq0.le, card_range,
        ENNReal.ofReal_pow (by norm_num)]
      gcongr
      rw [ENNReal.ofReal_ofNat]
      exact_mod_cast Nat.choose_le_two_pow n ⌈ρ⌉₊
    · rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hE κ)
  have h2 : P.real {ω | ρ ≤ #{κ ∈ range n | ω ∈ E κ}} ≤ 2 ^ n * q ^ ⌈ρ⌉₊ := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono fun ω hω ↦ ?_).trans h1)
    exact Nat.ceil_le.2 hω
  refine h2.trans ?_
  rw [Real.exp_add, mul_comm (n : ℝ), Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
  gcongr
  rw [← Real.exp_log (pow_pos hq0 _), Real.log_pow]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right (Nat.le_ceil ρ) ?_)
  exact Real.log_nonpos hq0.le hq1

/-- [INC-P019, Lemma `lem:votes`] The exponents of the probabilities of the wrong votes, when a
verdict is wrong with probability at most `4 κ₀ β_j e^{-β_j}`. -/
private lemma eventually_exponents {β₀ κ₀ : ℝ} (hβ : 1 ≤ β₀) (hκ : 1 ≤ κ₀) : ∀ᶠ j : ℕ in atTop,
    Real.log (4 * κ₀ * beta β₀ j * Real.exp (-beta β₀ j)) ≤ 0 ∧
    (4 * numDuels β₀ j : ℕ) * Real.log 2 + (2 * numDuels β₀ j : ℝ) *
      Real.log (4 * κ₀ * beta β₀ j * Real.exp (-beta β₀ j)) ≤ -j - eta β₀ j * j / 4 ∧
    numDuels β₀ j * Real.log 2 + (1 - eta β₀ j) * numDuels β₀ j *
      Real.log (4 * κ₀ * beta β₀ j * Real.exp (-beta β₀ j)) ≤ -j - eta β₀ j * j / 4 ∧
    numDuels β₀ j * Real.log 2 + eta β₀ j * numDuels β₀ j *
      Real.log (4 * κ₀ * beta β₀ j * Real.exp (-beta β₀ j)) ≤ -numDuels β₀ j := by
  have h1 : ∀ᶠ b : ℝ in atTop, Real.log (4 * κ₀) + Real.log b + 2 ≤ √b / 4 ∧ 5 ≤ √b := by
    have h2 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).def
      (show (0 : ℝ) < 1 / 8 by norm_num)
    have h3 := Real.tendsto_sqrt_atTop.eventually_ge_atTop (max 5 (8 * (Real.log (4 * κ₀) + 2)))
    filter_upwards [h2, h3, eventually_ge_atTop 1] with b h2 h3 hb
    rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.log_nonneg hb),
      Real.norm_of_nonneg (Real.sqrt_nonneg b)] at h2
    have := (le_max_left _ _).trans h3
    have := (le_max_right _ _).trans h3
    constructor <;> linarith
  filter_upwards [(tendsto_beta β₀).eventually h1] with j ⟨h2, h3⟩
  have hb := one_le_beta hβ j
  have hx := eta_mem hβ j
  have hM := le_numDuels_mul_beta hβ j
  have hm : (0 : ℝ) ≤ numDuels β₀ j := Nat.cast_nonneg _
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hl2 := Real.log_two_lt_d9
  have hL0 : 0 ≤ Real.log (4 * κ₀) + Real.log (beta β₀ j) :=
    add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg hb)
  have hlog : Real.log (4 * κ₀ * beta β₀ j * Real.exp (-beta β₀ j)) =
      Real.log (4 * κ₀) + Real.log (beta β₀ j) - beta β₀ j := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity)
      (by positivity), Real.log_exp]
    ring
  have hxs : eta β₀ j * √(beta β₀ j) = 1 := by
    rw [eta_eq hβ]
    exact inv_mul_cancel₀ (by positivity)
  have hss : √(beta β₀ j) * √(beta β₀ j) = beta β₀ j := Real.mul_self_sqrt (by linarith)
  rw [hlog]
  push_cast
  generalize Real.log (4 * κ₀) + Real.log (beta β₀ j) = L at *
  generalize √(beta β₀ j) = s at *
  generalize (numDuels β₀ j : ℝ) = m at *
  generalize eta β₀ j = x at *
  generalize beta β₀ j = b at *
  have hx5 : 5 * x ≤ 1 := by nlinarith
  have hsb : s = x * b := by rw [← hss, ← mul_assoc, hxs, one_mul]
  have hmL : m * (L + 2) ≤ m * b * x / 4 := by
    calc m * (L + 2) ≤ m * (s / 4) := mul_le_mul_of_nonneg_left h2 hm
      _ = m * b * x / 4 := by rw [hsb]; ring
  have hxj : 0 ≤ x * j := mul_nonneg hx.1.le hj
  have hM0 : 0 ≤ m * b := by positivity
  have hxM : 5 * (m * b * x) ≤ m * b := by nlinarith
  have hl : m * Real.log 2 ≤ m := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have h4 : (1 - x) * m * L ≤ m * L := by nlinarith [mul_nonneg hm hL0]
    have h5 : (1 + 2 * x) * j * (1 - 5 / 4 * x) ≤ m * b * (1 - 5 / 4 * x) :=
      mul_le_mul_of_nonneg_right hM (by linarith)
    nlinarith [mul_nonneg hxj (show 0 ≤ 1 - 5 * x by linarith)]
  · have h4 : x * m * L ≤ m * (1 / 4) := by
      have : x * L ≤ 1 / 4 := by nlinarith
      nlinarith
    have h5 : x * m * b = m * s := by rw [hsb]; ring
    nlinarith

/-! ### One duel -/

section Law

variable {α : Type*} [MeasurableSpace α] {F : Set (Measure ℝ)} {box : Algorithm Unit (Fin 2) ℝ}
  {β₀ : ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {u : Ω → Seed α} {X : Ω → α → ℕ → ℝ}

omit [IsProbabilityMeasure P] in
/-- [INC-P019, proof of Lemma `lem:oneduel`] Markov's inequality for the number of pulls of the
worse arm. -/
private lemma measureReal_half_le {f : Ω → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f P) {C κ₀ : ℝ}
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
  have h3 := exp_beta_le_duelLength β₀ j
  have h4 : Real.exp (beta β₀ j) * P.real {ω | (duelLength β₀ j : ℝ) / 2 ≤ f ω} ≤
      4 * κ₀ * beta β₀ j := by
    have h5 := mul_le_mul_of_nonneg_right h3
      (measureReal_nonneg (μ := P) (s := {ω | (duelLength β₀ j : ℝ) / 2 ≤ f ω}))
    have h6 : (duelLength β₀ j / 2 : ℝ) * P.real {ω | (duelLength β₀ j : ℝ) / 2 ≤ f ω} ≤
        ∫ ω, f ω ∂P := h1
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact h4

variable (hu : Measurable u) (hX : Measurable X)
  (hlaw : ∀ c d, c ≠ d → ∀ j, iIndepFun (fun κ ω ↦ duelPulls box β₀ (u ω) (X ω) j c d κ) P ∧
    ∀ κ, ∫ ω, (duelPulls box β₀ (u ω) (X ω) j c d κ : ℝ) ∂P = expectedCost box β₀ ν j c d)

include hu hX hlaw

omit hlaw [MeasurableSpace α] in
private lemma integrable_duelPulls (j : ℕ) (c d : α) (κ : ℕ) :
    Integrable (fun ω ↦ (duelPulls box β₀ (u ω) (X ω) j c d κ : ℝ)) P :=
  .of_bound
    (measurable_from_nat.comp (measurable_duelPulls box β₀ hu hX j c d κ)).aestronglyMeasurable
    (duelLength β₀ j) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_natCast]
      exact_mod_cast duelCost_le box _ _ _ _ _)

/-- [INC-P019, Lemma `lem:oneduel`] Let the arm `c` be worse than the arm `d`. The verdicts of the
duels of the chains `(c, d)` and `(d, c)` are wrong with probability at most
`4 κ₀ β_j e^{-β_j}`. -/
lemma exists_measureReal_wrongVerdict_le (hbox : IsLogarithmicBox F box) (hβ : 1 ≤ β₀)
    (hν : ∀ a, ν a ∈ F) {c d : α} (hcd : (ν c)[id] < (ν d)[id]) :
    ∃ κ₀ : ℝ, 1 ≤ κ₀ ∧ ∀ j κ,
      P.real {ω | ¬ (duelPulls box β₀ (u ω) (X ω) j c d κ : ℝ) ≤ duelLength β₀ j / 2} ≤
        4 * κ₀ * beta β₀ j * Real.exp (-beta β₀ j) ∧
      P.real {ω | (duelPulls box β₀ (u ω) (X ω) j d c κ : ℝ) ≤ duelLength β₀ j / 2} ≤
        4 * κ₀ * beta β₀ j * Real.exp (-beta β₀ j) := by
  obtain ⟨⟨C₁, h1⟩, C₂, h2⟩ := hbox _ (hν c) _ (hν d) hcd
  have hne : c ≠ d := fun h ↦ hcd.ne (by rw [h])
  refine ⟨max 1 (max C₁ C₂), le_max_left _ _, fun j κ ↦ ⟨?_, ?_⟩⟩
  · refine (measureReal_mono fun ω hω ↦ (not_le.1 hω).le).trans
      (measureReal_half_le (fun ω ↦ Nat.cast_nonneg _)
        (integrable_duelPulls (P := P) hu hX j c d κ) hβ
        ((le_max_left C₁ C₂).trans (le_max_right _ _)) (le_max_left _ _) ?_)
    rw [(hlaw c d hne j).2 κ]
    exact h1 _ (by have := three_le_duelLength hβ j; omega)
  · have hint := integrable_duelPulls (P := P) (box := box) (β₀ := β₀) hu hX j d c κ
    refine (measureReal_mono fun ω hω ↦ ?_).trans
      (measureReal_half_le (f := fun ω ↦ (duelLength β₀ j : ℝ) -
          duelPulls box β₀ (u ω) (X ω) j d c κ) (fun ω ↦ ?_)
        ((integrable_const (μ := P) (duelLength β₀ j : ℝ)).sub hint) hβ
        ((le_max_right C₁ C₂).trans (le_max_right _ _)) (le_max_left _ _) ?_)
    · have : (duelPulls box β₀ (u ω) (X ω) j d c κ : ℝ) ≤ duelLength β₀ j / 2 := hω
      change (duelLength β₀ j : ℝ) / 2 ≤ duelLength β₀ j - _
      linarith
    · exact sub_nonneg.2 (by exact_mod_cast duelCost_le box _ _ _ _ _)
    · rw [integral_sub (integrable_const _) hint, (hlaw d c hne.symm j).2 κ]
      refine le_trans (le_of_eq ?_) (h2 _ (by have := three_le_duelLength hβ j; omega))
      have h3 (ω : ℕ → Round Unit (Fin 2) ℝ) : (pullCount IT.action 1 (duelLength β₀ j) ω : ℝ) =
          duelLength β₀ j - pullCount IT.action 0 (duelLength β₀ j) ω := by
        have : pullCount IT.action 0 (duelLength β₀ j) ω +
            pullCount IT.action 1 (duelLength β₀ j) ω = duelLength β₀ j := by
          simpa using sum_pullCount (A := IT.action) (t := duelLength β₀ j) (ω := ω)
        rw [eq_sub_iff_add_eq']
        exact_mod_cast this
      simp only [h3]
      rw [integral_sub (integrable_const _), expectedCost]
      · simp
      · exact integrable_pullCount IT.measurable_action 0 _

/-- [INC-P019, Lemmas `lem:votes` and `lem:oneduel`] The wrong votes on two arms, `c` being worse
than `d`, for the chains `(c, d)` and `(d, c)`. -/
lemma eventually_votes_le (hbox : IsLogarithmicBox F box) (hβ : 1 ≤ β₀) (hν : ∀ a, ν a ∈ F)
    {c d : α} (hcd : (ν c)[id] < (ν d)[id]) : ∀ᶠ j : ℕ in atTop,
    P.real {ω | worseVotes box β₀ (u ω) (X ω) j c d (4 * numDuels β₀ j) ≤ 2 * numDuels β₀ j} ≤
      Real.exp (-j - eta β₀ j * j / 4) ∧
    P.real {ω | 2 * numDuels β₀ j < worseVotes box β₀ (u ω) (X ω) j d c (4 * numDuels β₀ j)} ≤
      Real.exp (-j - eta β₀ j * j / 4) ∧
    P.real {ω | (1 - eta β₀ j) * numDuels β₀ j ≤
      worseVotes box β₀ (u ω) (X ω) j d c (numDuels β₀ j)} ≤
      Real.exp (-j - eta β₀ j * j / 4) ∧
    P.real {ω | (worseVotes box β₀ (u ω) (X ω) j c d (numDuels β₀ j) : ℝ) <
      (1 - eta β₀ j) * numDuels β₀ j} ≤ Real.exp (-numDuels β₀ j) := by
  classical
  obtain ⟨κ₀, hκ, hq⟩ := exists_measureReal_wrongVerdict_le hu hX hlaw hbox hβ hν hcd
  have hne : c ≠ d := fun h ↦ hcd.ne (by rw [h])
  filter_upwards [eventually_exponents hβ hκ] with j ⟨h0, h1, h2, h3⟩
  have hb := one_le_beta hβ j
  have hq0 : 0 < 4 * κ₀ * beta β₀ j * Real.exp (-beta β₀ j) := by positivity
  have hq1 := (Real.log_nonpos_iff hq0.le).1 h0
  -- the wrong verdicts are independent
  have hI (c d : α) (hne : c ≠ d) (S : Set ℕ) :
      iIndepSet (fun κ ↦ {ω | duelPulls box β₀ (u ω) (X ω) j c d κ ∈ S}) P := by
    refine (iIndepSet_iff_meas_biInter fun κ ↦
      measurable_duelPulls box β₀ hu hX j c d κ (.of_discrete)).2 fun s ↦ ?_
    exact (hlaw c d hne j).1.measure_inter_preimage_eq_mul s fun _ _ ↦ .of_discrete
  have hA := measureReal_le_card_le (hI c d hne {y | ¬ (y : ℝ) ≤ duelLength β₀ j / 2}) hq0 hq1
    fun κ ↦ (hq j κ).1
  have hB := measureReal_le_card_le (hI d c hne.symm {y | (y : ℝ) ≤ duelLength β₀ j / 2}) hq0 hq1
    fun κ ↦ (hq j κ).2
  have hcount (c d : α) (n : ℕ) (ω : Ω) : worseVotes box β₀ (u ω) (X ω) j c d n =
      #{κ ∈ range n | (duelPulls box β₀ (u ω) (X ω) j c d κ : ℝ) ≤ duelLength β₀ j / 2} := by
    rw [card_filter]
    rfl
  have hcount' (c d : α) (n : ℕ) (ω : Ω) : (worseVotes box β₀ (u ω) (X ω) j c d n : ℝ) +
      #{κ ∈ range n | ¬ (duelPulls box β₀ (u ω) (X ω) j c d κ : ℝ) ≤ duelLength β₀ j / 2} = n := by
    rw [hcount]
    exact_mod_cast (card_filter_add_card_filter_not _).trans (card_range n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (measureReal_mono fun ω hω ↦ ?_).trans
      ((hA (4 * numDuels β₀ j) (2 * numDuels β₀ j)).trans (Real.exp_le_exp.2 h1))
    have h4 := hcount' c d (4 * numDuels β₀ j) ω
    have h5 : (worseVotes box β₀ (u ω) (X ω) j c d (4 * numDuels β₀ j) : ℝ) ≤
      2 * numDuels β₀ j := by exact_mod_cast hω
    push_cast at h4
    simp only [Set.mem_ofPred_eq]
    linarith
  · refine (measureReal_mono fun ω hω ↦ ?_).trans
      ((hB (4 * numDuels β₀ j) (2 * numDuels β₀ j)).trans (Real.exp_le_exp.2 h1))
    have h5 : 2 * numDuels β₀ j < worseVotes box β₀ (u ω) (X ω) j d c (4 * numDuels β₀ j) := hω
    rw [hcount] at h5
    simp only [Set.mem_ofPred_eq]
    exact_mod_cast h5.le
  · refine (measureReal_mono fun ω hω ↦ ?_).trans
      ((hB (numDuels β₀ j) ((1 - eta β₀ j) * numDuels β₀ j)).trans (Real.exp_le_exp.2 h2))
    simpa only [Set.mem_ofPred_eq, hcount] using hω
  · refine (measureReal_mono fun ω hω ↦ ?_).trans
      ((hA (numDuels β₀ j) (eta β₀ j * numDuels β₀ j)).trans (Real.exp_le_exp.2 h3))
    have h4 := hcount' c d (numDuels β₀ j) ω
    have h5 : (worseVotes box β₀ (u ω) (X ω) j c d (numDuels β₀ j) : ℝ) <
      (1 - eta β₀ j) * numDuels β₀ j := hω
    simp only [Set.mem_ofPred_eq]
    linarith

/-! ### The failures -/

omit hu hX hlaw in
/-- The union bound, in the form of a limit. -/
private lemma tendsto_mul_measureReal {ι : Type*} [Finite ι] {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j)
    {B : ℕ → Set Ω} {E : ι → ℕ → Set Ω} (hB : ∀ j, B j ⊆ ⋃ i, E i j)
    (hE : ∀ i, Tendsto (fun j ↦ f j * P.real (E i j)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ f j * P.real (B j)) atTop (𝓝 0) := by
  have := Fintype.ofFinite ι
  have h : Tendsto (fun j ↦ ∑ i, f j * P.real (E i j)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ ↦ hE i
  refine squeeze_zero (fun j ↦ mul_nonneg (hf j) measureReal_nonneg) (fun j ↦ ?_) h
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((measureReal_mono (hB j)).trans (measureReal_iUnion_fintype_le _)) (hf j)

omit hu hX hlaw [IsProbabilityMeasure P] in
private lemma tendsto_exp_mul (hβ : 1 ≤ β₀) {E : ℕ → Set Ω}
    (h : ∀ᶠ j in atTop, P.real (E j) ≤ 2 * Real.exp (-j - eta β₀ j * j / 4)) :
    Tendsto (fun j : ℕ ↦ Real.exp j * P.real (E j)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ ↦ 2 * Real.exp (-(eta β₀ j * j / 4))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun j : ℕ ↦ eta β₀ j * j) atTop atTop :=
      tendsto_atTop_mono' _ ((eventually_rpow_le_numDuels hβ).mono fun _ h ↦ h.2)
        ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (h2.atTop_div_const (show (0 : ℝ) < 4 by norm_num))).const_mul 2
  refine squeeze_zero' (.of_forall fun j ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
    (h.mono fun j hj ↦ ?_) h1
  calc Real.exp j * P.real (E j)
    _ ≤ Real.exp j * (2 * Real.exp (-j - eta β₀ j * j / 4)) := by gcongr
    _ = 2 * Real.exp (-(eta β₀ j * j / 4)) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

/-- [INC-P019, Lemma `lem:errors`] The event `ℬ¹_j` has a probability `o(e^{-j})`. -/
lemma tendsto_exp_mul_wrongVote [Finite α] {K : ℕ} (e : Fin K ≃ α)
    (hbox : IsLogarithmicBox F box) (hβ : 1 ≤ β₀) (hν : ∀ a, ν a ∈ F) :
    Tendsto (fun j : ℕ ↦ Real.exp j * P.real {ω | (u ω, X ω) ∈ wrongVote e box β₀ ν j}) atTop
      (𝓝 0) := by
  refine tendsto_mul_measureReal (ι := α × α) (fun _ ↦ (Real.exp_pos _).le)
    (E := fun i j ↦ {ω | (ν i.1)[id] < (ν i.2)[id] ∧ Beats e box β₀ (u ω) (X ω) j i.1 i.2})
    (fun j ω ⟨c, d, h⟩ ↦ Set.mem_iUnion.2 ⟨(c, d), h⟩) fun ⟨c, d⟩ ↦ tendsto_exp_mul hβ ?_
  by_cases hcd : (ν c)[id] < (ν d)[id]
  · filter_upwards [eventually_votes_le hu hX hlaw hbox hβ hν hcd] with j ⟨h1, h2, _, _⟩
    have h0 := Real.exp_pos (-j - eta β₀ j * j / 4)
    simp only [hcd, true_and, Beats]
    split_ifs
    exacts [h1.trans (by linarith), h2.trans (by linarith)]
  · refine .of_forall fun j ↦ ?_
    simp only [hcd, false_and, Set.ofPred_false, measureReal_empty]
    positivity

/-- [INC-P019, Lemma `lem:errors`] The event `ℬ²_j` has a probability `o(e^{-j})`. -/
lemma tendsto_exp_mul_wrongVerdicts [Finite α] (hbox : IsLogarithmicBox F box) (hβ : 1 ≤ β₀)
    (hν : ∀ a, ν a ∈ F) :
    Tendsto (fun j : ℕ ↦ Real.exp j * P.real {ω | (u ω, X ω) ∈ wrongVerdicts box β₀ ν j}) atTop
      (𝓝 0) := by
  refine tendsto_mul_measureReal (ι := α × α) (fun _ ↦ (Real.exp_pos _).le)
    (E := fun i j ↦ {ω | (ν i.2)[id] < (ν i.1)[id] ∧ (1 - eta β₀ j) * numDuels β₀ j ≤
      worseVotes box β₀ (u ω) (X ω) j i.1 i.2 (numDuels β₀ j)})
    (fun j ω ⟨o, d, ho, hd, h⟩ ↦ Set.mem_iUnion.2 ⟨(o, d), ?_, h⟩) fun ⟨o, d⟩ ↦
      tendsto_exp_mul hβ ?_
  · unfold gap at ho hd
    dsimp only
    linarith
  by_cases hcd : (ν d)[id] < (ν o)[id]
  · filter_upwards [eventually_votes_le hu hX hlaw hbox hβ hν hcd] with j ⟨_, _, h1, _⟩
    have h0 := Real.exp_pos (-j - eta β₀ j * j / 4)
    simp only [hcd, true_and]
    exact h1.trans (by linarith)
  · refine .of_forall fun j ↦ ?_
    simp only [hcd, false_and, Set.ofPred_false, measureReal_empty]
    positivity

/-- [INC-P019, Lemma `lem:errors`, Step 2] The sum of the costs of `n` duels differs from its mean
by `n`, in one direction or in the other, with probability at most `exp(-2 n / T_j²)`. -/
private lemma measureReal_sum_duelPulls_le {c d : α} (hne : c ≠ d) (j : ℕ) {n : ℕ} (hn : 0 < n) :
    P.real {ω | n * (expectedCost box β₀ ν j c d + 1) ≤
      ∑ κ ∈ range n, (duelPulls box β₀ (u ω) (X ω) j c d κ : ℝ)} ≤
        Real.exp (-2 * n / (duelLength β₀ j : ℝ) ^ 2) ∧
    P.real {ω | ∑ κ ∈ range n, (duelPulls box β₀ (u ω) (X ω) j c d κ : ℝ) ≤
      n * (expectedCost box β₀ ν j c d - 1)} ≤
        Real.exp (-2 * n / (duelLength β₀ j : ℝ) ^ 2) := by
  have hI : iIndepFun (fun κ ω ↦ (duelPulls box β₀ (u ω) (X ω) j c d κ : ℝ)) P :=
    (hlaw c d hne j).1.comp (fun _ (n : ℕ) ↦ (n : ℝ)) fun _ ↦ measurable_from_nat
  have hm (κ : ℕ) : AEMeasurable (fun ω ↦ (duelPulls box β₀ (u ω) (X ω) j c d κ : ℝ)) P :=
    (measurable_from_nat.comp (measurable_duelPulls box β₀ hu hX j c d κ)).aemeasurable
  have hb (κ : ℕ) : ∀ᵐ ω ∂P, (duelPulls box β₀ (u ω) (X ω) j c d κ : ℝ) ∈
      Set.Icc (0 : ℝ) (duelLength β₀ j) :=
    ae_of_all _ fun ω ↦ ⟨Nat.cast_nonneg _, by exact_mod_cast duelCost_le box _ _ _ _ _⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : -2 * (n : ℝ) ^ 2 / (n * (duelLength β₀ j - 0 : ℝ) ^ 2) =
      -2 * n / (duelLength β₀ j : ℝ) ^ 2 := by
    rw [sub_zero, show -2 * (n : ℝ) ^ 2 = n * (-2 * n) by ring, mul_div_mul_left _ _ hn']
  rw [← he]
  constructor
  · rw [mul_add_one]
    exact measureReal_add_le_sum_range_le_of_mem_Icc hI hm hb (hlaw c d hne j).2 n n.cast_nonneg
  · rw [mul_sub_one]
    exact measureReal_sum_range_le_sub_le_of_mem_Icc hI hm hb (hlaw c d hne j).2 n n.cast_nonneg

/-- [INC-P019, Lemma `lem:errors`] The event `ℬ³_j` has a probability `o(j^{-4})`. -/
lemma tendsto_pow_mul_atypicalCost [Finite α] (hbox : IsLogarithmicBox F box) (hβ : 1 ≤ β₀)
    (hν : ∀ a, ν a ∈ F) :
    Tendsto (fun j : ℕ ↦ (j : ℝ) ^ 4 * P.real {ω | (u ω, X ω) ∈ atypicalCost box β₀ ν j}) atTop
      (𝓝 0) := by
  refine tendsto_mul_measureReal (ι := α × α) (fun _ ↦ by positivity)
    (E := fun i j ↦ {ω | (ν i.1)[id] < (ν i.2)[id] ∧
      (1 < |meanCost box β₀ (u ω) (X ω) j i.1 i.2 - expectedCost box β₀ ν j i.1 i.2| ∨
      numDuels β₀ j * (expectedCost box β₀ ν j i.1 i.2 + 1) <
        testCost box β₀ (u ω) (X ω) j i.1 i.2 ∨
      worseVotes box β₀ (u ω) (X ω) j i.1 i.2 (numDuels β₀ j) <
        (1 - eta β₀ j) * numDuels β₀ j)})
    (fun j ω ⟨c, o, hc, ho, h⟩ ↦ Set.mem_iUnion.2 ⟨(c, o), ?_, h⟩) fun ⟨c, o⟩ ↦ ?_
  · unfold gap at ho hc
    dsimp only
    linarith
  by_cases hco : (ν c)[id] < (ν o)[id]
  swap
  · simp only [hco, false_and, Set.ofPred_false, measureReal_empty, mul_zero]
    exact tendsto_const_nhds
  have hne : c ≠ o := fun h ↦ hco.ne (by rw [h])
  let a : ℝ := (2 * Real.exp (2 * β₀))⁻¹
  have ha : 0 < a := by positivity
  have hlim : Tendsto (fun j : ℕ ↦ 4 * ((j : ℝ) ^ 4 * Real.exp (-a * (j : ℝ) ^ (3 / 8 : ℝ)))) atTop
      (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (32 / 3) a ha).comp
      ((tendsto_rpow_atTop (show (0 : ℝ) < 3 / 8 by norm_num)).comp
        tendsto_natCast_atTop_atTop)).const_mul 4
    rw [mul_zero] at h
    refine h.congr fun j ↦ ?_
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul (Nat.cast_nonneg j), ← Real.rpow_natCast]
    norm_num
  refine squeeze_zero' (.of_forall fun j ↦ by positivity) ?_ hlim
  filter_upwards [eventually_votes_le hu hX hlaw hbox hβ hν hco, eventually_rpow_le_numDuels hβ,
    eventually_ge_atTop 1] with j ⟨_, _, _, h3⟩ ⟨hm, _⟩ hj
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hJ : (j : ℝ) ^ (1 / 2 : ℝ) ≤ numMeanDuels j := by
    rw [← Real.sqrt_eq_rpow]
    exact Nat.le_ceil _
  have hj0 : 0 < (j : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hT3 : (3 : ℝ) ≤ duelLength β₀ j := by exact_mod_cast three_le_duelLength hβ j
  have hexp {n : ℕ} (hn : (j : ℝ) ^ (1 / 2 : ℝ) ≤ n) :
      Real.exp (-2 * n / (duelLength β₀ j : ℝ) ^ 2) ≤ Real.exp (-a * (j : ℝ) ^ (3 / 8 : ℝ)) := by
    have h4 : (duelLength β₀ j : ℝ) ^ 2 ≤ 2 * a⁻¹ * (j : ℝ) ^ (1 / 8 : ℝ) := by
      calc (duelLength β₀ j : ℝ) ^ 2
        _ ≤ (2 * Real.exp β₀ * (j : ℝ) ^ (1 / 16 : ℝ)) ^ 2 := by
            gcongr
            exact duelLength_le hβ hj
        _ = 2 * a⁻¹ * (j : ℝ) ^ (1 / 8 : ℝ) := by
            rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity), ← Real.exp_natCast_mul,
              inv_inv, show (1 / 16 : ℝ) * (2 : ℕ) = 1 / 8 by norm_num]
            push_cast
            ring
    have h5 : (j : ℝ) ^ (3 / 8 : ℝ) * (j : ℝ) ^ (1 / 8 : ℝ) = (j : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      norm_num
    refine Real.exp_le_exp.2 ?_
    rw [neg_mul, neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    calc a * (j : ℝ) ^ (3 / 8 : ℝ) * (duelLength β₀ j : ℝ) ^ 2
      _ ≤ a * (j : ℝ) ^ (3 / 8 : ℝ) * (2 * a⁻¹ * (j : ℝ) ^ (1 / 8 : ℝ)) := by gcongr
      _ = a * a⁻¹ * 2 * ((j : ℝ) ^ (3 / 8 : ℝ) * (j : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ ≤ 2 * n := by rw [h5, mul_inv_cancel₀ ha.ne', one_mul]; linarith
  have h1 := measureReal_sum_duelPulls_le hu hX hlaw hne j
    (show 0 < numMeanDuels j by exact_mod_cast hj0.trans_le hJ)
  have h2 := (measureReal_sum_duelPulls_le hu hX hlaw hne j
    (show 0 < numDuels β₀ j by exact_mod_cast hj0.trans_le hm)).1
  have h3' : Real.exp (-numDuels β₀ j) ≤ Real.exp (-a * (j : ℝ) ^ (3 / 8 : ℝ)) := by
    refine le_trans (Real.exp_le_exp.2 ?_) (hexp hm)
    rw [neg_mul, neg_div, neg_le_neg_iff]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    have h4 : (2 : ℝ) ≤ (duelLength β₀ j : ℝ) ^ 2 := by nlinarith
    rw [mul_comm]
    gcongr
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine ((measureReal_mono (fun ω hω ↦ ?_)).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))).trans
    ((add_le_add (add_le_add h1.1 h1.2) (add_le_add h2 h3)).trans ?_)
  · have hJ0 : (0 : ℝ) < numMeanDuels j := hj0.trans_le hJ
    rcases hω.2 with h | h | h
    · left
      rcases lt_abs.1 h with h | h
      · left
        have h4 : expectedCost box β₀ ν j c o + 1 < meanCost box β₀ (u ω) (X ω) j c o := by linarith
        rw [meanCost, lt_div_iff₀ hJ0] at h4
        simp only [Set.mem_ofPred_eq]
        linarith
      · right
        have h4 : meanCost box β₀ (u ω) (X ω) j c o < expectedCost box β₀ ν j c o - 1 := by linarith
        rw [meanCost, div_lt_iff₀ hJ0] at h4
        simp only [Set.mem_ofPred_eq]
        linarith
    · right; left
      simp only [testCost, Nat.cast_sum] at h
      exact h.le
    · right; right
      exact h
  · linarith [hexp hJ, hexp hm]

end Law

/-- [INC-P019, Lemma `lem:errors`] The three failures of the tests of level `j`, for the law of the
seeds and of the stacks in an instance `ν` of elements of `F`. -/
lemma tendsto_failures {α : Type*} [Finite α] [MeasurableSpace α] {F : Set (Measure ℝ)}
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {β₀ : ℝ} (hβ : 1 ≤ β₀) {K : ℕ}
    (e : Fin K ≃ α) (ν : Kernel α ℝ) [IsMarkovKernel ν] (hν : ∀ a, ν a ∈ F) :
    Tendsto (fun j : ℕ ↦ Real.exp j * ((seedLaw α).prod (streamMeasure ν)).real
      {p | (p.1, fun a i ↦ p.2 i a) ∈ wrongVote e box β₀ ν j}) atTop (𝓝 0) ∧
    Tendsto (fun j : ℕ ↦ Real.exp j * ((seedLaw α).prod (streamMeasure ν)).real
      {p | (p.1, fun a i ↦ p.2 i a) ∈ wrongVerdicts box β₀ ν j}) atTop (𝓝 0) ∧
    Tendsto (fun j : ℕ ↦ (j : ℝ) ^ 4 * ((seedLaw α).prod (streamMeasure ν)).real
      {p | (p.1, fun a i ↦ p.2 i a) ∈ atypicalCost box β₀ ν j}) atTop (𝓝 0) := by
  have hX : Measurable fun (p : Seed α × (ℕ → α → ℝ)) a i ↦ p.2 i a := by fun_prop
  have hlaw (c d : α) (hcd : c ≠ d) (j : ℕ) := iIndepFun_duelPulls box ν β₀ hcd j
  exact ⟨tendsto_exp_mul_wrongVote measurable_fst hX hlaw e hbox hβ hν,
    tendsto_exp_mul_wrongVerdicts measurable_fst hX hlaw hbox hβ hν,
    tendsto_pow_mul_atypicalCost measurable_fst hX hlaw hbox hβ hν⟩

end Incognita.Exploration.P019
