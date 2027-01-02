/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P019.DuelErrors
public import Incognita.P019.PairBoxCosts
public import Incognita.P019.ThreeLaws

/-! # P019, `lem:pairbox`: the rate of the box for one pair

* `integral_pullCount_pairBox_le`: if the phase of level `j` costs `⌈√j⌉ + ⌈(1 + δ) j / ζ⌉` samples
  of an arm, and at most `B j` more in expectation, the expected count of this arm at `t` is at most
  `((1 + δ)² / ζ + ε + 2 (1 + δ)² B / δ) log t + O(1)`, because the levels grow geometrically.
* `exists_phaseCost_zero`, `exists_phaseCost_one`: the cost of a phase for the first and for the
  second arm, when it is the worse one. For the first arm of `(P, Q)`, `B` is arbitrarily small.
* `pair_box` [INC-P019, Lemma `lem:pairbox`].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Learning Bandits
  Incognita.BatchedBandits Incognita.BatchedBandits.PairBox

open Finset (range Ico)

open scoped ENNReal NNReal Topology

namespace Incognita.P019

/-! ### The levels -/

section Levels

variable {δ : ℝ}

lemma level_mono (hδ : 0 < δ) : Monotone (level δ) := fun _ _ h ↦
  Nat.ceil_mono (pow_le_pow_right₀ (by linarith) h)

lemma tendsto_level (hδ : 0 < δ) : Tendsto (level δ) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by linarith))

lemma phaseEnd_mono (hδ : 0 < δ) : Monotone (phaseEnd δ) := fun _ _ h ↦
  Nat.ceil_mono (Real.exp_le_exp.2 (Nat.cast_le.2 (level_mono hδ h)))

lemma tendsto_phaseEnd (hδ : 0 < δ) : Tendsto (phaseEnd δ) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_level hδ)))

lemma level_succ_le (hδ : 0 < δ) (k : ℕ) : (level δ (k + 1) : ℝ) ≤ (1 + δ) * level δ k + 1 := by
  have h1 : (level δ (k + 1) : ℝ) < (1 + δ) ^ (k + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : (1 + δ) ^ k ≤ (level δ k : ℝ) := Nat.le_ceil _
  have h3 : (1 + δ) ^ (k + 1) ≤ (1 + δ) * level δ k := by
    rw [pow_succ']
    gcongr
  linarith

/-- The levels grow geometrically, so that their sum is of the order of the last one. -/
lemma sum_level_le (hδ : 0 < δ) (K : ℕ) :
    ∑ k ∈ range (K + 1), (level δ (k + 1) : ℝ) ≤ 2 * (1 + δ) ^ 2 / δ * level δ K := by
  have hsum (n : ℕ) : ∑ k ∈ range n, (level δ (k + 1) : ℝ) ≤ 2 * (1 + δ) / δ * (1 + δ) ^ n := by
    induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
    | succ n ih =>
      have h1 : (level δ (n + 1) : ℝ) < (1 + δ) ^ (n + 1) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ (1 + δ) ^ (n + 1) := one_le_pow₀ (by linarith)
      have h3 : 2 * (1 + δ) / δ * (1 + δ) ^ (n + 1) =
          2 * (1 + δ) / δ * (1 + δ) ^ n + 2 * (1 + δ) ^ (n + 1) := by
        field_simp
        ring
      rw [Finset.sum_range_succ, h3]
      linarith
  have h2 : (1 + δ) ^ K ≤ (level δ K : ℝ) := Nat.le_ceil _
  calc _ ≤ 2 * (1 + δ) / δ * (1 + δ) ^ (K + 1) := hsum (K + 1)
    _ = 2 * (1 + δ) ^ 2 / δ * (1 + δ) ^ K := by ring
    _ ≤ _ := by gcongr

/-- The level of the last phase that begins before `t` is at most `log t`, up to a constant. -/
lemma level_phaseIndex_le (hδ : 0 < δ) (t : ℕ) :
    (level δ (phaseIndex (phaseEnd δ) t) : ℝ) ≤ Real.log t + 1 := by
  rcases le_or_gt (phaseEnd δ 0) t with h | h
  · have h1 := (phaseIndex_spec (tendsto_phaseEnd hδ) h).2.1
    have h2 : Real.exp (level δ (phaseIndex (phaseEnd δ) t)) ≤ t :=
      (Nat.le_ceil _).trans (by exact_mod_cast h1)
    linarith [(Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h2)).2 h2]
  · have h1 : {k | phaseEnd δ k ≤ t} = ∅ := Set.eq_empty_of_forall_notMem fun k hk ↦
      absurd ((phaseEnd_mono hδ (Nat.zero_le k)).trans hk) (not_le.2 h)
    have h2 : level δ (phaseIndex (phaseEnd δ) t) = 1 := by
      simp [phaseIndex, h1, level]
    rw [h2, Nat.cast_one]
    linarith [Real.log_natCast_nonneg t]

end Levels

/-! ### From the cost of a phase to the count -/

/-- **The count of an arm of `ϖ_{P,Q}`** [INC-P019, proof of Lemma `lem:pairbox`, Steps 1 and 4].
`G j` bounds the samples of the arm `a` that the phase of level `j` uses beyond the `⌈√j⌉` samples
of the screening and the `⌈(1 + δ) j / ζ⌉` ones of the confirmation. -/
lemma integral_pullCount_pairBox_le {box : Algorithm Unit (Fin 2) ℝ} {LP LQ : SampleSets}
    {β₀ ζ δ : ℝ} (hζ : 0 < ζ) (hδ : 0 < δ) (k₀ : ℕ) {ν : Kernel (Fin 2) ℝ} [IsMarkovKernel ν]
    {a : Fin 2} {G : ℕ → Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ) → ℝ} (hG : ∀ j, Measurable (G j))
    (hG0 : ∀ j p, 0 ≤ G j p)
    (hGi : ∀ j, Integrable (G j) ((Lift.seedLaw (Fin 2)).prod (streamMeasure ν)))
    (hcase : ∀ (j : ℕ) p (X' : Fin 2 → ℕ → ℝ) (N : Fin 2 → ℕ),
      (∀ c, ∀ i < N c, p.2 i c = X' c i) → N a ≤ ⌈Real.exp j⌉₊ →
        play box LP LQ β₀ ζ δ j p.1 X' N = a →
          (N a : ℝ) ≤ ⌈√(j : ℝ)⌉₊ + confirmSize ζ δ j + G j p)
    {B : ℝ} (hB : 0 ≤ B) (hGB : ∀ᶠ j : ℕ in atTop,
      ∫ p, G j p ∂((Lift.seedLaw (Fin 2)).prod (streamMeasure ν)) ≤ B * j) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ t : ℕ, ∫ ω, (pullCount IT.action a t ω : ℝ)
      ∂(trajMeasure (pairBox box LP LQ β₀ ζ δ k₀) (Environment.bandit ν)) ≤
        ((1 + δ) ^ 2 / ζ + ε + 2 * (1 + δ) ^ 2 / δ * B) * Real.log t + C := by
  set μ := (Lift.seedLaw (Fin 2)).prod (streamMeasure ν)
  let g : ℕ → ℝ := fun k ↦ ⌈√(level δ (k + 1) : ℝ)⌉₊ + confirmSize ζ δ (level δ (k + 1))
  let b : ℕ → ℝ := fun k ↦ ∫ p, G (level δ (k + 1)) p ∂μ
  have hb0 (k) : 0 ≤ b k := integral_nonneg (hG0 _)
  have hlev := level_mono hδ
  have hg : Monotone g := fun k l h ↦ by
    have h1 : (level δ (k + 1) : ℝ) ≤ level δ (l + 1) := Nat.cast_le.2 (hlev (by omega))
    refine add_le_add (Nat.cast_le.2 (Nat.ceil_mono (Real.sqrt_le_sqrt h1)))
      (Nat.cast_le.2 (Nat.ceil_mono ?_))
    gcongr
  have hmain := integral_pullCount_le_of_phases (Lift.seedLaw (Fin 2))
    (measurable_next box LP LQ β₀ ζ δ k₀) ν a (tendsto_phaseEnd hδ) k₀ hg
    (fun k ↦ by positivity) (fun k ↦ hG (level δ (k + 1))) (fun k ↦ hG0 _) (fun k ↦ hGi _)
    fun k hk n h1 h2 p X' N hX hN hact ↦ by
      have h3 : phaseIndex (phaseEnd δ) n = k := phaseIndex_eq (phaseEnd_mono hδ) h1 h2
      rw [PairBox.next, ite_eq_right (not_lt.2 ((phaseEnd_mono hδ hk).trans h1)), h3] at hact
      exact hcase _ p X' N hX (hN.trans h2.le) hact
  -- the sum of the costs
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1
    (((tendsto_level hδ).comp (tendsto_add_atTop_nat 1)).eventually hGB)
  have hsum (K : ℕ) : ∑ k ∈ Ico k₀ (K + 1), b k ≤
      ∑ k ∈ range k₁, b k + B * (2 * (1 + δ) ^ 2 / δ * level δ K) := by
    calc ∑ k ∈ Ico k₀ (K + 1), b k
      _ ≤ ∑ k ∈ range (K + 1), b k := Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2) fun k _ _ ↦ hb0 k
      _ ≤ ∑ k ∈ range (K + 1), ((if k < k₁ then b k else 0) + B * level δ (k + 1)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          split_ifs with h
          · exact le_add_of_nonneg_right (by positivity)
          · rw [zero_add]
            exact hk₁ k (not_lt.1 h)
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
          refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦
            Finset.mem_range.2 (Finset.mem_filter.1 hk).2) fun k _ _ ↦ hb0 k) ?_
          gcongr
          exact sum_level_le hδ K
  -- the deterministic part
  set η : ℝ := ε / (1 + δ) with hη
  have hη0 : 0 < η := by positivity
  have hsqrt (j : ℕ) : √(j : ℝ) ≤ η * j + 1 / η := by
    have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j)
    have h2 := Real.sqrt_nonneg (j : ℝ)
    rw [← sub_nonneg]
    have h3 : η * j + 1 / η - √(j : ℝ) = ((η * √j - 1) ^ 2 + η * √j) / η := by
      field_simp
      rw [← h1]
      ring_nf
      rw [Real.sqrt_sq h2]
    rw [h3]
    positivity
  have hgj (k : ℕ) : g k ≤ ((1 + δ) / ζ + η) * level δ (k + 1) + (1 / η + 2) := by
    have h1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (level δ (k + 1) : ℝ))).le
    have h2 : (confirmSize ζ δ (level δ (k + 1)) : ℝ) ≤ (1 + δ) * level δ (k + 1) / ζ + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h3 := hsqrt (level δ (k + 1))
    have h4 : (1 + δ) * (level δ (k + 1) : ℝ) / ζ = (1 + δ) / ζ * level δ (k + 1) := by ring
    simp only [g]
    linarith
  refine ⟨phaseEnd δ k₀ + 1 + (((1 + δ) / ζ + η) * (2 + δ) + (1 / η + 2)) +
    (∑ k ∈ range k₁, b k + B * (2 * (1 + δ) ^ 2 / δ)), fun t ↦ (hmain t).trans ?_⟩
  set K := phaseIndex (phaseEnd δ) t
  have hK : (level δ K : ℝ) ≤ Real.log t + 1 := level_phaseIndex_le hδ t
  have h1 : g K ≤ ((1 + δ) / ζ + η) * ((1 + δ) * (Real.log t + 1) + 1) + (1 / η + 2) := by
    refine (hgj K).trans ?_
    gcongr
    exact (level_succ_le hδ K).trans (by gcongr)
  have h2 : ∑ k ∈ Ico k₀ (K + 1), b k ≤
      ∑ k ∈ range k₁, b k + B * (2 * (1 + δ) ^ 2 / δ * (Real.log t + 1)) :=
    (hsum K).trans (by gcongr)
  have h3 : η * (1 + δ) = ε := by rw [hη]; field_simp
  refine (add_le_add (add_le_add_right h1 _) h2).trans_eq ?_
  rw [← h3]
  ring

/-! ### The cost of a phase -/

/-- For `c, r, ε > 0`, `j² e^{-c j^r} ≤ ε` for `j` large. -/
lemma eventually_sq_mul_exp_neg_rpow_le {c r : ℝ} (hc : 0 < c) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, (j : ℝ) ^ 2 * Real.exp (-c * (j : ℝ) ^ r) ≤ ε := by
  have h1 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 / r) c hc).comp
    ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop)).eventually_le_const hε
  filter_upwards [h1] with j hj
  simp only [Function.comp_apply] at hj
  rwa [← Real.rpow_mul (Nat.cast_nonneg j), mul_div_cancel₀ _ hr.ne', Real.rpow_two] at hj

/-- An event of probability at most `e^{-b}`, `b ≥ j`, costs at most `2` rounds during a phase of
level `j`. -/
lemma mul_ceil_exp_le {j : ℕ} {b q : ℝ} (hb : j ≤ b) (hq : q ≤ Real.exp (-b)) :
    q * ⌈Real.exp j⌉₊ ≤ 2 := by
  have h1 : (⌈Real.exp j⌉₊ : ℝ) ≤ 2 * Real.exp j := by
    have h2 := (Nat.ceil_lt_add_one (Real.exp_pos j).le).le
    linarith [Real.one_le_exp (Nat.cast_nonneg (α := ℝ) j)]
  calc q * ⌈Real.exp j⌉₊ ≤ Real.exp (-b) * (2 * Real.exp j) := by gcongr
    _ = 2 * Real.exp (-b + j) := by rw [Real.exp_add]; ring
    _ ≤ 2 * 1 := by gcongr; exact Real.exp_le_one_iff.2 (by linarith)
    _ = 2 := mul_one 2

/-- For `0 ≤ S ≤ V`, `E[S 1_A] ≤ v P(A) + V P(S ≥ v)`. -/
lemma integral_indicator_le_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {S : Ω → ℝ} {A : Set Ω} {v V : ℝ} (hA : MeasurableSet A) (hS : Measurable S) (hv : 0 ≤ v)
    (hS0 : ∀ ω, 0 ≤ S ω) (hSV : ∀ ω, S ω ≤ V) :
    ∫ ω, A.indicator S ω ∂μ ≤ v * μ.real A + V * μ.real {ω | v ≤ S ω} := by
  have hm : MeasurableSet {ω | v ≤ S ω} := measurableSet_le measurable_const hS
  have h1 := (integrable_const (μ := μ) v).indicator hA
  have h2 := (integrable_const (μ := μ) V).indicator hm
  calc ∫ ω, A.indicator S ω ∂μ
    _ ≤ ∫ ω, (A.indicator (fun _ ↦ v) ω + {ω | v ≤ S ω}.indicator (fun _ ↦ V) ω) ∂μ := by
        refine integral_mono ((Integrable.of_mem_Icc 0 V hS.aemeasurable
          (ae_of_all _ fun ω ↦ ⟨hS0 ω, hSV ω⟩)).indicator hA) (h1.add h2) fun ω ↦ ?_
        by_cases hω : ω ∈ A <;> by_cases hω' : v ≤ S ω
        · simp only [Set.indicator, hω, hω', Set.mem_ofPred_eq, ite_true]
          linarith [hSV ω]
        · simp only [Set.indicator, hω, hω', Set.mem_ofPred_eq, ite_true, ite_false]
          linarith
        · simp only [Set.indicator, hω, hω', Set.mem_ofPred_eq, ite_true, ite_false]
          linarith [hSV ω, hS0 ω]
        · simp [Set.indicator, hω, hω']
    _ = _ := by
        rw [integral_add h1 h2, integral_indicator_const _ hA, integral_indicator_const _ hm,
          smul_eq_mul, smul_eq_mul, mul_comm v, mul_comm V]

section PhaseCost

variable {F : Set (Measure ℝ)} {box : Algorithm Unit (Fin 2) ℝ} {P Q : Measure ℝ}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {LP LQ : SampleSets} {β₀ ζ δ : ℝ}
  {R₁ R₂ : Measure ℝ} [IsProbabilityMeasure R₁] [IsProbabilityMeasure R₂]

/-- **The cost of a phase for the first arm**, when it is the worse one [INC-P019, proof of Lemma
`lem:pairbox`, Steps 2 to 4]. The vote costs `O(j)` samples in expectation. At `(P, Q)` there is a
vote with a probability that tends to `0`, and it costs `o(j)`. -/
lemma exists_phaseCost_zero (hF : IsLawClass F) (hbox : IsLogarithmicBox F box) (hβ₀ : 1 ≤ β₀)
    (hζ : 0 < ζ) (hδ : 0 < δ) (hLP : LP.IsTypical P) (hLQ : LQ.IsTypical Q) (hR₁ : R₁ ∈ F)
    (hR₂ : R₂ ∈ F) (h : R₁[id] < R₂[id]) :
    ∃ G : ℕ → Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ) → ℝ, (∀ j, Measurable (G j)) ∧
      (∀ j p, 0 ≤ G j p) ∧ (∀ j, Integrable (G j)
        ((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit R₁ R₂)))) ∧
      (∀ (j : ℕ) p (X' : Fin 2 → ℕ → ℝ) (N : Fin 2 → ℕ), (∀ c, ∀ i < N c, p.2 i c = X' c i) →
        N 0 ≤ ⌈Real.exp j⌉₊ → play box LP LQ β₀ ζ δ j p.1 X' N = 0 →
          (N 0 : ℝ) ≤ ⌈√(j : ℝ)⌉₊ + confirmSize ζ δ j + G j p) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j : ℕ in atTop, ∫ p, G j p
        ∂((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit R₁ R₂))) ≤ B * j) ∧
      (R₁ = P → R₂ = Q → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, ∫ p, G j p
        ∂((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit R₁ R₂))) ≤ ε * j) := by
  set ν := pairBandit R₁ R₂ with hνdef
  set μ := (Lift.seedLaw (Fin 2)).prod (streamMeasure ν) with hμ
  have hν (a : Fin 2) : ν a ∈ F := by fin_cases a <;> assumption
  have hX : Measurable fun (p : Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ)) a i ↦ p.2 i a := by fun_prop
  let S : ℕ → Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ) → ℝ := fun j p ↦
    ∑ κ ∈ range (4 * Lift.numDuels β₀ j),
      (Lift.duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j 0 1 κ : ℝ)
  let A : ℕ → Set (Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ)) := fun j ↦
    {p | ¬ (Passes LP LQ (fun a i ↦ p.2 i a) ⌈√(j : ℝ)⌉₊ ⌈√(j : ℝ)⌉₊ ∧
      Passes LP LQ (fun a i ↦ p.2 i a) (confirmSize ζ δ j) (j ^ 2))}
  let W : ℕ → Set (Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ)) := fun j ↦
    {p | Lift.worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j 0 1 (4 * Lift.numDuels β₀ j) ≤
      2 * Lift.numDuels β₀ j}
  have hSm (j) : Measurable (S j) := Finset.measurable_sum _ fun κ _ ↦
    measurable_from_nat.comp (Lift.measurable_duelPulls box β₀ measurable_fst hX j 0 1 κ)
  have hS0 (j p) : 0 ≤ S j p := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hSi (j) : Integrable (S j) μ :=
    integrable_finsetSum _ fun κ _ ↦ integrable_duelPulls box β₀ ν 0 1 j κ
  have hSV (j p) : S j p ≤ Lift.maxSamples β₀ j := by
    have h1 := Finset.sum_le_card_nsmul (range (4 * Lift.numDuels β₀ j))
      (fun κ ↦ (Lift.duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j 0 1 κ : ℝ)) (Lift.duelLength β₀ j)
      fun κ _ ↦ Nat.cast_le.2 (duelCost_le box _ _ _ _ _)
    simpa [S, Lift.maxSamples] using h1
  have hA (j) : MeasurableSet (A j) :=
    ((measurableSet_passes LP LQ hX _ _).inter (measurableSet_passes LP LQ hX _ _)).compl
  have hW (j) : MeasurableSet (W j) := measurableSet_le
    (Lift.measurable_worseVotes box β₀ measurable_fst hX j 0 1 _) measurable_const
  have hGi1 (j) := (hSi j).indicator (hA j)
  have hGi2 (j) : Integrable ((W j).indicator fun _ ↦ (⌈Real.exp j⌉₊ : ℝ)) μ :=
    (integrable_const _).indicator (hW j)
  have hG0 (j p) : 0 ≤ (A j).indicator (S j) p + (W j).indicator (fun _ ↦ (⌈Real.exp j⌉₊ : ℝ)) p :=
    add_nonneg (Set.indicator_nonneg (fun p _ ↦ hS0 j p) p)
      (Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) p)
  -- the mean cost of the vote
  obtain ⟨C, hC⟩ := (hbox (ν 0) (hν 0) (ν 1) (hν 1) h).1
  have hT (j) : 3 ≤ Lift.duelLength β₀ j := Lift.three_le_duelLength hβ₀ j
  set B₀ : ℝ := max C 0 * (8 * (4 + β₀)) with hB₀
  have hB₀0 : 0 ≤ B₀ := by positivity
  have hmean {j : ℕ} (hj : 1 ≤ j) :
      4 * Lift.numDuels β₀ j * Lift.expectedCost box β₀ ν j 0 1 ≤ B₀ * j := by
    have h1 : Lift.expectedCost box β₀ ν j 0 1 ≤ max C 0 * Real.log (Lift.duelLength β₀ j) :=
      (hC _ (by have := hT j; omega)).trans (by
        have := Real.log_natCast_nonneg (Lift.duelLength β₀ j)
        gcongr
        exact le_max_left _ _)
    calc 4 * Lift.numDuels β₀ j * Lift.expectedCost box β₀ ν j 0 1
      _ ≤ 4 * Lift.numDuels β₀ j * (max C 0 * Real.log (Lift.duelLength β₀ j)) := by gcongr
      _ = max C 0 * (4 * Lift.numDuels β₀ j * Real.log (Lift.duelLength β₀ j)) := by ring
      _ ≤ max C 0 * (8 * (4 + β₀) * j) :=
          mul_le_mul_of_nonneg_left (numDuels_mul_log_le hβ₀ hj) (le_max_right _ _)
      _ = B₀ * j := by ring
  have hint (j) : ∫ p, ((A j).indicator (S j) p + (W j).indicator (fun _ ↦ (⌈Real.exp j⌉₊ : ℝ)) p)
      ∂μ = ∫ p, (A j).indicator (S j) p ∂μ + μ.real (W j) * ⌈Real.exp j⌉₊ := by
    rw [integral_add (hGi1 j) (hGi2 j), integral_indicator_const _ (hW j), smul_eq_mul]
  have hWle : ∀ᶠ j : ℕ in atTop, μ.real (W j) * ⌈Real.exp j⌉₊ ≤ 2 := by
    filter_upwards [eventually_votes_le hF hbox hβ₀ hν (c := 0) (d := 1) h] with j hj
    exact mul_ceil_exp_le (by linarith [Nat.cast_nonneg (α := ℝ) j]) hj.1
  refine ⟨fun j p ↦ (A j).indicator (S j) p + (W j).indicator (fun _ ↦ (⌈Real.exp j⌉₊ : ℝ)) p,
    fun j ↦ ((hSm j).indicator (hA j)).add (measurable_const.indicator (hW j)), hG0,
    fun j ↦ (hGi1 j).add (hGi2 j), fun j p X' N hXN hN hact ↦ ?_, ⟨B₀ + 2, by positivity, ?_⟩, ?_⟩
  · have h0 := hG0 j p
    have hs := Nat.cast_nonneg (α := ℝ) ⌈√(j : ℝ)⌉₊
    have hc := Nat.cast_nonneg (α := ℝ) (confirmSize ζ δ j)
    rcases play_cases (X := fun a i ↦ p.2 i a) hβ₀ hXN hact with h1 | ⟨-, h1⟩ | ⟨-, -, h1⟩ |
      ⟨h1, h2⟩ | h1
    · have h2 : (N 0 : ℝ) ≤ ⌈√(j : ℝ)⌉₊ := by exact_mod_cast h1.le
      linarith
    · have h2 : (N 0 : ℝ) ≤ confirmSize ζ δ j := by exact_mod_cast h1.le
      linarith
    · exact absurd h1 (by decide)
    · have h3 : (N 0 : ℝ) ≤ S j p := by
        have h4 := Nat.cast_le (α := ℝ).2 h2.le
        simpa [S] using h4
      have h4 : (A j).indicator (S j) p = S j p := Set.indicator_of_mem h1 _
      have h5 := Set.indicator_nonneg (s := W j) (f := fun _ ↦ (⌈Real.exp j⌉₊ : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) p
      linarith
    · have h2 : p ∈ W j := by
        by_contra h3
        rw [ite_eq_left (not_le.1 h3)] at h1
        exact absurd h1 (by decide)
      have h3 : (W j).indicator (fun _ ↦ (⌈Real.exp j⌉₊ : ℝ)) p = ⌈Real.exp j⌉₊ :=
        Set.indicator_of_mem h2 _
      have h4 := Set.indicator_nonneg (s := A j) (fun p _ ↦ hS0 j p) p
      have h5 : (N 0 : ℝ) ≤ ⌈Real.exp j⌉₊ := by exact_mod_cast hN
      linarith
  · filter_upwards [hWle, eventually_ge_atTop 1] with j hj hj1
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have h1 : ∫ p, (A j).indicator (S j) p ∂μ ≤ B₀ * j := by
      refine (integral_mono (hGi1 j) (hSi j) fun p ↦
        Set.indicator_le_self' (fun _ _ ↦ hS0 j _) p).trans ?_
      have h2 := integral_sum_duelPulls box β₀ ν (zero_ne_one (α := Fin 2)) j
        (4 * Lift.numDuels β₀ j)
      push_cast at h2
      exact h2.trans_le (hmean hj1)
    rw [hint]
    nlinarith
  · intro hP hQ ε hε
    subst hP hQ
    obtain ⟨c, hc, hexp⟩ := exists_exponents_atypical hβ₀
    have hlim := (tendsto_measureReal_not_confirmed hLP hLQ hζ hδ).eventually_le_const
      (show 0 < ε / (2 * (B₀ + 16)) by positivity)
    filter_upwards [hWle, eventually_ge_atTop 1, hexp, hlim,
      eventually_sq_mul_exp_neg_rpow_le hc (show (0 : ℝ) < 3 / 8 by norm_num)
        (show 0 < 1 / (32 * Real.exp β₀) by positivity),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (6 / ε)] with j h1 hj1 h2 h3 h4 h5
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hm0 := h2.2.1
    have hξ := (Lift.expectedCost_mem_Icc box β₀ ν j 0 1).1
    have hmj : (Lift.numDuels β₀ j : ℝ) ≤ 4 * j := by exact_mod_cast numDuels_le hβ₀ j
    set v : ℝ := 4 * Lift.numDuels β₀ j * (Lift.expectedCost box β₀ ν j 0 1 + 1) with hv
    have hv0 : 0 ≤ v := by positivity
    have hvj : v ≤ (B₀ + 16) * j := by
      have := hmean hj1
      rw [hv, mul_add]
      linarith
    have h6 : μ.real {p | v ≤ S j p} ≤ Real.exp (-c * (j : ℝ) ^ (3 / 8 : ℝ)) := by
      have h7 := (measureReal_sum_duelPulls_le (box := box) (β₀ := β₀) (ν := ν)
        (zero_ne_one (α := Fin 2)) j (n := 4 * Lift.numDuels β₀ j) (by omega)).1
      push_cast at h7
      refine (h7.trans (Real.exp_le_exp.2 ?_)).trans h2.2.2.2.1
      have hT' : (0 : ℝ) < (Lift.duelLength β₀ j : ℝ) ^ 2 := by
        have : (0 : ℝ) < Lift.duelLength β₀ j := by exact_mod_cast (by have := hT j; omega)
        positivity
      gcongr ?_ / _
      linarith [Nat.cast_nonneg (α := ℝ) (Lift.numDuels β₀ j)]
    have h7 := integral_indicator_le_add (μ := μ) (hA j) (hSm j) hv0 (hS0 j) (hSV j)
    have h8 : v * μ.real (A j) ≤ ε / 2 * j := by
      calc v * μ.real (A j) ≤ (B₀ + 16) * j * (ε / (2 * (B₀ + 16))) := by gcongr
        _ = ε / 2 * j := by field_simp
    have h9 : (Lift.maxSamples β₀ j : ℝ) * μ.real {p | v ≤ S j p} ≤ 1 := by
      calc _ ≤ 32 * Real.exp β₀ * (j : ℝ) ^ 2 * Real.exp (-c * (j : ℝ) ^ (3 / 8 : ℝ)) := by
            gcongr
            exact maxSamples_le_sq hβ₀ hj1
        _ = 32 * Real.exp β₀ * ((j : ℝ) ^ 2 * Real.exp (-c * (j : ℝ) ^ (3 / 8 : ℝ))) := by ring
        _ ≤ 32 * Real.exp β₀ * (1 / (32 * Real.exp β₀)) := by gcongr
        _ = 1 := by field_simp
    have h10 : 6 ≤ ε * j := by rwa [div_le_iff₀' hε] at h5
    rw [hint]
    linarith

/-- **The cost of a phase for the second arm**, when it is the worse one [INC-P019, proof of Lemma
`lem:pairbox`, Steps 2 and 3]: the `j²` samples of the confirmation are read with a small
probability, and the pair is confirmed with probability at most `e^{-(1+δ) j}`. -/
lemma exists_phaseCost_one (hF : IsLawClass F) (hbox : IsLogarithmicBox F box) (hPQ : P[id] < Q[id])
    (hβ₀ : 1 ≤ β₀) (hζ : 0 < ζ) (hζK : ENNReal.ofReal ζ < LMLExplore.Bandits.dInf F P Q[id])
    (hδ : 0 < δ) (hLP : LP.IsTypical P) (hLQ : LQ.IsTypical Q) (hR₁ : R₁ ∈ F) (hR₂ : R₂ ∈ F)
    (h : R₂[id] < R₁[id]) :
    ∃ G : ℕ → Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ) → ℝ, (∀ j, Measurable (G j)) ∧
      (∀ j p, 0 ≤ G j p) ∧ (∀ j, Integrable (G j)
        ((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit R₁ R₂)))) ∧
      (∀ (j : ℕ) p (X' : Fin 2 → ℕ → ℝ) (N : Fin 2 → ℕ), (∀ c, ∀ i < N c, p.2 i c = X' c i) →
        N 1 ≤ ⌈Real.exp j⌉₊ → play box LP LQ β₀ ζ δ j p.1 X' N = 1 →
          (N 1 : ℝ) ≤ ⌈√(j : ℝ)⌉₊ + confirmSize ζ δ j + G j p) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ j : ℕ in atTop, ∫ p, G j p
        ∂((Lift.seedLaw (Fin 2)).prod (streamMeasure (pairBandit R₁ R₂))) ≤ B * j := by
  set ν := pairBandit R₁ R₂ with hνdef
  set μ := (Lift.seedLaw (Fin 2)).prod (streamMeasure ν) with hμ
  have hν (a : Fin 2) : ν a ∈ F := by fin_cases a <;> assumption
  have hX : Measurable fun (p : Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ)) a i ↦ p.2 i a := by fun_prop
  let V : ℕ → ℝ := fun j ↦ 4 * Lift.numDuels β₀ j * Lift.duelLength β₀ j
  let S : ℕ → Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ) → ℝ := fun j p ↦
    ∑ κ ∈ range (4 * Lift.numDuels β₀ j),
      (Lift.duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j 0 1 κ : ℝ)
  let A : ℕ → Set (Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ)) := fun j ↦
    {p | Passes LP LQ (fun a i ↦ p.2 i a) ⌈√(j : ℝ)⌉₊ ⌈√(j : ℝ)⌉₊}
  let D : ℕ → Set (Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ)) := fun j ↦
    {p | Passes LP LQ (fun a i ↦ p.2 i a) (confirmSize ζ δ j) (j ^ 2)}
  let W : ℕ → Set (Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ)) := fun j ↦ {p | 2 * Lift.numDuels β₀ j <
    Lift.worseVotes box β₀ p.1 (fun a i ↦ p.2 i a) j 0 1 (4 * Lift.numDuels β₀ j)}
  have hSm (j) : Measurable (S j) := Finset.measurable_sum _ fun κ _ ↦
    measurable_from_nat.comp (Lift.measurable_duelPulls box β₀ measurable_fst hX j 0 1 κ)
  have hSi (j) : Integrable (S j) μ :=
    integrable_finsetSum _ fun κ _ ↦ integrable_duelPulls box β₀ ν 0 1 j κ
  have hSV (j p) : 0 ≤ V j - S j p := by
    have h1 := Finset.sum_le_card_nsmul (range (4 * Lift.numDuels β₀ j))
      (fun κ ↦ (Lift.duelPulls box β₀ p.1 (fun a i ↦ p.2 i a) j 0 1 κ : ℝ)) (Lift.duelLength β₀ j)
      fun κ _ ↦ Nat.cast_le.2 (duelCost_le box _ _ _ _ _)
    rw [sub_nonneg]
    simpa [S, V] using h1
  have hA (j) : MeasurableSet (A j) := measurableSet_passes LP LQ hX _ _
  have hD (j) : MeasurableSet (D j) := measurableSet_passes LP LQ hX _ _
  have hW (j) : MeasurableSet (W j) := measurableSet_lt measurable_const
    (Lift.measurable_worseVotes box β₀ measurable_fst hX j 0 1 _)
  have hi {E : Set (Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ))} (hE : MeasurableSet E) (c : ℝ) :
      Integrable (E.indicator fun _ ↦ c) μ := (integrable_const c).indicator hE
  have h0 (E : Set (Lift.Seed (Fin 2) × (ℕ → Fin 2 → ℝ))) (n : ℕ) (p) :
      0 ≤ E.indicator (fun _ ↦ (n : ℝ)) p := Set.indicator_nonneg (fun _ _ ↦ Nat.cast_nonneg _) p
  obtain ⟨C, hC⟩ := (hbox (ν 1) (hν 1) (ν 0) (hν 0) h).2
  obtain ⟨c, hc, hscreen⟩ := exists_measureReal_passes_le (R₁ := R₁) (R₂ := R₂) hLP hLQ (by
    by_contra! h1
    obtain ⟨rfl, rfl⟩ := h1
    exact lt_asymm h hPQ)
  have hs : Tendsto (fun j : ℕ ↦ ⌈√(j : ℝ)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨fun j p ↦ (A j).indicator (fun _ ↦ ((j ^ 2 : ℕ) : ℝ)) p +
      (D j).indicator (fun _ ↦ (⌈Real.exp j⌉₊ : ℝ)) p +
      (W j).indicator (fun _ ↦ (⌈Real.exp j⌉₊ : ℝ)) p + (V j - S j p),
    fun j ↦ (((measurable_const.indicator (hA j)).add (measurable_const.indicator (hD j))).add
      (measurable_const.indicator (hW j))).add (measurable_const.sub (hSm j)),
    fun j p ↦ add_nonneg (add_nonneg (add_nonneg (h0 _ _ p) (h0 _ _ p)) (h0 _ _ p)) (hSV j p),
    fun j ↦ (((hi (hA j) _).add (hi (hD j) _)).add (hi (hW j) _)).add
      ((integrable_const _).sub (hSi j)), fun j p X' N hXN hN hact ↦ ?_,
    ⟨max C 0 * (8 * (4 + β₀)) + 5, by positivity, ?_⟩⟩
  · have hs := Nat.cast_nonneg (α := ℝ) ⌈√(j : ℝ)⌉₊
    have hc := Nat.cast_nonneg (α := ℝ) (confirmSize ζ δ j)
    have e1 := h0 (A j) (j ^ 2) p
    have e2 := h0 (D j) ⌈Real.exp j⌉₊ p
    have e3 := h0 (W j) ⌈Real.exp j⌉₊ p
    have e4 := hSV j p
    have hN' : (N 1 : ℝ) ≤ ⌈Real.exp j⌉₊ := by exact_mod_cast hN
    rcases play_cases (X := fun a i ↦ p.2 i a) hβ₀ hXN hact with h1 | ⟨h1, h2⟩ | ⟨-, h1, -⟩ |
      ⟨-, h1⟩ | h1
    · have h2 : (N 1 : ℝ) ≤ ⌈√(j : ℝ)⌉₊ := by exact_mod_cast h1.le
      linarith
    · have h3 : (N 1 : ℝ) ≤ (j ^ 2 : ℕ) := Nat.cast_le.2 h2.le
      have h4 : (A j).indicator (fun _ ↦ ((j ^ 2 : ℕ) : ℝ)) p = (j ^ 2 : ℕ) :=
        Set.indicator_of_mem h1 _
      linarith
    · have h4 : (D j).indicator (fun _ ↦ (⌈Real.exp j⌉₊ : ℝ)) p = ⌈Real.exp j⌉₊ :=
        Set.indicator_of_mem h1 _
      linarith
    · have h2 : (N 1 : ℝ) ≤ V j - S j p := by
        have h3 := Nat.cast_le (α := ℝ).2 (Nat.add_le_of_le_sub (by
          have h5 := hSV j p
          rw [sub_nonneg] at h5
          simp only [S, V] at h5
          exact_mod_cast h5) h1.le)
        rw [le_sub_iff_add_le]
        simpa [S, V] using h3
      linarith
    · have h2 : p ∈ W j := by
        by_contra h3
        rw [ite_eq_right (show ¬ 2 * Lift.numDuels β₀ j < Lift.worseVotes box β₀ p.1
          (fun a i ↦ p.2 i a) j 0 1 (4 * Lift.numDuels β₀ j) from h3)] at h1
        exact absurd h1 (by decide)
      have h4 : (W j).indicator (fun _ ↦ (⌈Real.exp j⌉₊ : ℝ)) p = ⌈Real.exp j⌉₊ :=
        Set.indicator_of_mem h2 _
      linarith
  · filter_upwards [eventually_ge_atTop 1, hs.eventually hscreen,
      eventually_sq_mul_exp_neg_rpow_le hc (show (0 : ℝ) < 1 / 2 by norm_num) one_pos,
      eventually_measureReal_confirmed_le (R₂ := R₂) hLP hLQ hζ hδ hζK hR₁ h,
      eventually_votes_le hF hbox hβ₀ hν (c := 1) (d := 0) h] with j hj1 h1 h2 h3 h4
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have e1 : μ.real (A j) * (j ^ 2 : ℕ) ≤ 1 := by
      refine le_trans ?_ h2
      rw [mul_comm, Nat.cast_pow]
      gcongr
      refine h1.trans (Real.exp_le_exp.2 ?_)
      have h5 := mul_le_mul_of_nonneg_left (Nat.le_ceil √(j : ℝ)) hc.le
      rw [← Real.sqrt_eq_rpow]
      linarith
    have e2 : μ.real (D j) * ⌈Real.exp j⌉₊ ≤ 2 := mul_ceil_exp_le (by nlinarith) h3
    have e3 : μ.real (W j) * ⌈Real.exp j⌉₊ ≤ 2 :=
      mul_ceil_exp_le (by linarith) h4.2.1
    have e4 : ∫ p, (V j - S j p) ∂μ ≤ max C 0 * (8 * (4 + β₀)) * j := by
      have h5 := integral_sum_duelPulls box β₀ ν (zero_ne_one (α := Fin 2)) j
        (4 * Lift.numDuels β₀ j)
      have hT := Lift.three_le_duelLength hβ₀ j
      have h6 := hC (Lift.duelLength β₀ j) (by omega)
      have h7 : Lift.duelLength β₀ j - Lift.expectedCost box β₀ ν j 0 1 ≤
          max C 0 * Real.log (Lift.duelLength β₀ j) := by
        refine le_trans (le_of_eq ?_) (h6.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
          (Real.log_natCast_nonneg _)))
        rw [sub_eq_iff_eq_add, Lift.expectedCost, ← integral_add
          (integrable_pullCount IT.measurable_action 1 _)
          (integrable_pullCount IT.measurable_action 0 _)]
        have hsum (ω : ℕ → Round Unit (Fin 2) ℝ) :
            (pullCount IT.action 1 (Lift.duelLength β₀ j) ω : ℝ) +
              pullCount IT.action 0 (Lift.duelLength β₀ j) ω = Lift.duelLength β₀ j := by
          have h1 := sum_pullCount (A := IT.action) (t := Lift.duelLength β₀ j) (ω := ω)
          rw [Fin.sum_univ_two, add_comm] at h1
          exact_mod_cast h1
        simp [hsum]
      rw [integral_sub (integrable_const _) (hSi j), h5]
      have h8 := numDuels_mul_log_le hβ₀ hj1
      have h9 : (0 : ℝ) ≤ 4 * Lift.numDuels β₀ j := by positivity
      have h10 := mul_le_mul_of_nonneg_left h7 h9
      have h11 := mul_le_mul_of_nonneg_left h8 (le_max_right C 0)
      simp only [V, integral_const, probReal_univ, smul_eq_mul, one_mul]
      push_cast
      linarith
    have i1 := integral_add (hi (hA j) ((j ^ 2 : ℕ) : ℝ)) (hi (hD j) (⌈Real.exp j⌉₊ : ℝ))
    have i2 := integral_add ((hi (hA j) ((j ^ 2 : ℕ) : ℝ)).add (hi (hD j) (⌈Real.exp j⌉₊ : ℝ)))
      (hi (hW j) (⌈Real.exp j⌉₊ : ℝ))
    have i3 := integral_add (((hi (hA j) ((j ^ 2 : ℕ) : ℝ)).add (hi (hD j) (⌈Real.exp j⌉₊ : ℝ))).add
      (hi (hW j) (⌈Real.exp j⌉₊ : ℝ))) ((integrable_const (V j)).sub (hSi j))
    simp only [Pi.add_apply, Pi.sub_apply] at i1 i2 i3
    rw [i3, i2, i1, integral_indicator_const _ (hA j), integral_indicator_const _ (hD j),
      integral_indicator_const _ (hW j)]
    simp only [smul_eq_mul]
    nlinarith

end PhaseCost

/-- [INC-P019, Lemma `lem:pairbox`] The rate of the box for one pair. See
`Incognita.Statements.P019.pair_box`. The bounds hold for every `k₀`: in a phase too short for the
points 1 to 3, a count is still at most the end of the phase, so that the proof does not use
`_hk₀` and `_hlong`. -/
@[nolint unusedArguments]
theorem pair_box {F : Set (Measure ℝ)} (hF : IsLawClass F)
    {box : Algorithm Unit (Fin 2) ℝ} (hbox : IsLogarithmicBox F box) {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hP : P ∈ F) (hQ : Q ∈ F)
    (hPQ : P[id] < Q[id]) {LP LQ : SampleSets} (hLP : LP.IsTypical P) (hLQ : LQ.IsTypical Q)
    {β₀ : ℝ} (hβ₀ : 1 ≤ β₀) {ζ : ℝ} (hζ : 0 < ζ)
    (hζK : ENNReal.ofReal ζ < LMLExplore.Bandits.dInf F P Q[id]) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1)
    {k₀ : ℕ} (_hk₀ : 1 ≤ k₀)
    (_hlong : ∀ k, k₀ ≤ k → PairBox.phaseEnd δ k + (2 * ⌈√(PairBox.level δ (k + 1) : ℝ)⌉₊ +
      PairBox.confirmSize ζ δ (PairBox.level δ (k + 1)) + PairBox.level δ (k + 1) ^ 2 +
        Lift.maxSamples β₀ (PairBox.level δ (k + 1))) ≤ PairBox.phaseEnd δ (k + 1)) :
    IsLogarithmicBox F (pairBox box LP LQ β₀ ζ δ k₀) ∧
      boxRate (pairBox box LP LQ β₀ ζ δ k₀) P Q ≤ ENNReal.ofReal ((1 + δ) ^ 2 / ζ) := by
  have hδ0 : 0 < δ := hδ.1
  refine ⟨fun R₁ hR₁ R₂ hR₂ _ _ h ↦ ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨G, hG, hG0, hGi, hcase, ⟨B, hB, hGB⟩, -⟩ :=
      exists_phaseCost_zero hF hbox hβ₀ hζ hδ0 hLP hLQ hR₁ hR₂ h
    obtain ⟨C, hC⟩ := integral_pullCount_pairBox_le hζ hδ0 k₀ hG hG0 hGi hcase hB hGB one_pos
    exact exists_le_mul_log hC
  · obtain ⟨G, hG, hG0, hGi, hcase, B, hB, hGB⟩ :=
      exists_phaseCost_one hF hbox hPQ hβ₀ hζ hζK hδ0 hLP hLQ hR₂ hR₁ h
    obtain ⟨C, hC⟩ := integral_pullCount_pairBox_le hζ hδ0 k₀ hG hG0 hGi hcase hB hGB one_pos
    exact exists_le_mul_log hC
  · obtain ⟨G, hG, hG0, hGi, hcase, -, hGε⟩ :=
      exists_phaseCost_zero hF hbox hβ₀ hζ hδ0 hLP hLQ hP hQ hPQ
    have hrate (ε : ℝ) (hε : 0 < ε) : boxRate (pairBox box LP LQ β₀ ζ δ k₀) P Q ≤
        ENNReal.ofReal ((1 + δ) ^ 2 / ζ + ε + 2 * (1 + δ) ^ 2 / δ * ε) := by
      obtain ⟨C, hC⟩ := integral_pullCount_pairBox_le hζ hδ0 k₀ hG hG0 hGi hcase hε.le
        (hGε rfl rfl ε hε) hε
      exact limsup_ofReal_div_log_le hC tendsto_id
    have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal
        ((1 + δ) ^ 2 / ζ + ε + 2 * (1 + δ) ^ 2 / δ * ε)) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal ((1 + δ) ^ 2 / ζ))) := by
      refine ENNReal.tendsto_ofReal (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
      have h1 : Continuous fun ε : ℝ ↦ (1 + δ) ^ 2 / ζ + ε + 2 * (1 + δ) ^ 2 / δ * ε := by
        fun_prop
      simpa using h1.tendsto 0
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hrate)

end Incognita.P019
