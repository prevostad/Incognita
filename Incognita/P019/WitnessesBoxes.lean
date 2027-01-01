/-
Copyright (c) 2027 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.PairBox
public import Incognita.BatchedBandits.UnliftBox
public import Incognita.P019.ThreeLaws

/-! # Joint satisfiability of the hypotheses of `lem:pairbox` and `lem:unlift` of P019

The witnesses of the frozen statements `Incognita.Statements.P019.pair_box` and
`Incognita.Statements.P019.unlift` (continuation of `Incognita.P019.Witnesses`). Both use the class
`threeLaws`, of the laws `δ_0`, `δ_{1/2}` and `Ber(3/4)` of [INC-P019, Theorem `thm:between`(iii)]:
* for `pair_box`, the box is KL-UCB, the pair is `(δ_0, δ_{1/2})`, whose constant is
  `log 4 > ζ = 1`, `δ = 1/2`, `β₀ = 1`, and the typical sets are those of the Dirac masses;
* for `unlift`, the grid is `dexpTwo`, with limit `2`, and the learner is the one of Theorem
  `thm:between`(iii).

The phases are long enough from some rank on: `exists_pairBox_phase_long` and
`exists_unliftBox_phase_long`, the latter for every grid ("The number `n₀` exists", after Definition
`def:unlift`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Learning Bandits Filter LMLExplore.Bandits
  Incognita.BatchedBandits Incognita.StochasticBandits

open Incognita.P011 (dexpTwo tendsto_ratio_doublyExp)

open scoped ENNReal NNReal Topology unitInterval

namespace Incognita.P019

/-! ### The phases are long -/

/-- For `j` large, `53 j² + 1 ≤ e^j - e^{j-1} - 1`. -/
lemma eventually_sq_le_exp :
    ∀ᶠ j : ℕ in atTop, 53 * (j : ℝ) ^ 2 + 1 ≤ Real.exp j - Real.exp (j - 1) := by
  have h1 := ((Real.isLittleO_pow_exp_atTop (n := 2)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (c := 1 / 200) (by norm_num)
  have h2 := (Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 10
  filter_upwards [h1, h2] with j hj hj2
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, Nat.abs_cast, Real.abs_exp] at hj hj2
  have h3 : Real.exp ((j : ℝ) - 1) ≤ Real.exp j / 2 := by
    have h4 : Real.exp (j : ℝ) = Real.exp (j - 1) * Real.exp 1 := by
      rw [← Real.exp_add]
      ring_nf
    have h5 := Real.add_one_le_exp (1 : ℝ)
    nlinarith [Real.exp_pos ((j : ℝ) - 1)]
  linarith

/-- If `i + 1 ≤ j` and `M ≤ 53 j²`, `j` large, then `⌈e^i⌉ + M ≤ ⌈e^j⌉`. -/
lemma ceil_exp_add_le {i j M : ℕ} (hij : i + 1 ≤ j) (hM : M ≤ 53 * j ^ 2)
    (hj : 53 * (j : ℝ) ^ 2 + 1 ≤ Real.exp j - Real.exp (j - 1)) :
    ⌈Real.exp i⌉₊ + M ≤ ⌈Real.exp j⌉₊ := by
  have h1 : Real.exp (i : ℝ) ≤ Real.exp (j - 1) := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact Real.exp_le_exp.2 (by linarith)
  have h2 := Nat.ceil_lt_add_one (Real.exp_pos (i : ℝ)).le
  have h3 : (M : ℝ) ≤ 53 * (j : ℝ) ^ 2 := by exact_mod_cast hM
  have h4 := Nat.le_ceil (Real.exp (j : ℝ))
  exact_mod_cast (show (⌈Real.exp i⌉₊ : ℝ) + M ≤ ⌈Real.exp j⌉₊ by linarith)

/-- The phases of `pairBox` are long enough from some rank on, for `ζ = 1`, `δ = 1/2` and
`β₀ = 1`. -/
lemma exists_pairBox_phase_long : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k, k₀ ≤ k →
    PairBox.phaseEnd (1 / 2) k + (2 * ⌈√(PairBox.level (1 / 2) (k + 1) : ℝ)⌉₊ +
      PairBox.confirmSize 1 (1 / 2) (PairBox.level (1 / 2) (k + 1)) +
        PairBox.level (1 / 2) (k + 1) ^ 2 + Lift.maxSamples 1 (PairBox.level (1 / 2) (k + 1))) ≤
      PairBox.phaseEnd (1 / 2) (k + 1) := by
  have hpow : Tendsto (fun k : ℕ ↦ (1 + 1 / 2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlev : Tendsto (PairBox.level (1 / 2)) atTop atTop := tendsto_nat_ceil_atTop.comp hpow
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (((hlev.comp (tendsto_add_atTop_nat 1)).eventually
    eventually_sq_le_exp).and (hpow.eventually_ge_atTop 2))
  refine ⟨max 1 k₁, le_max_left _ _, fun k hk ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hk₁ k ((le_max_right _ _).trans hk)
  simp only [Function.comp_apply] at h1
  have hstep : PairBox.level (1 / 2) k + 1 ≤ PairBox.level (1 / 2) (k + 1) := by
    unfold PairBox.level
    rw [← Nat.ceil_add_one (by positivity), pow_succ]
    exact Nat.ceil_le_ceil (by linarith)
  refine ceil_exp_add_le hstep ?_ h1
  set j := PairBox.level (1 / 2) (k + 1)
  have hj : 1 ≤ j := by omega
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h3 : ⌈√(j : ℝ)⌉₊ ≤ j := Nat.ceil_le.2 (Real.sqrt_le_self_iff.2 (.inr hj'))
  have h4 : PairBox.confirmSize 1 (1 / 2) j ≤ 2 * j :=
    Nat.ceil_le.2 (by push_cast; linarith)
  have h5 := maxSamples_one_le hj
  nlinarith

/-- "The number `n₀` exists" [INC-P019, after Definition `def:unlift`]: on every grid, the phases of
`unliftBox` are long enough from some rank on. -/
lemma exists_unliftBox_phase_long (g : Grid 2) (ℓ₀ : ℕ) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n, n₀ ≤ n →
    UnliftBox.phaseEnd n + 4 * UnliftBox.numTrials g ℓ₀ (n + 1) *
      UnliftBox.trialLength g ℓ₀ (n + 1) ≤ UnliftBox.phaseEnd (n + 1) := by
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((tendsto_add_atTop_nat 1).eventually
    (eventually_sq_le_exp.and (eventually_ge_atTop (g.t (ℓ₀ + 1)))))
  refine ⟨max 1 n₁, le_max_left _ _, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hn₁ n ((le_max_right _ _).trans hn)
  refine ceil_exp_add_le le_rfl ?_ h1
  set j := n + 1
  have hj : 1 ≤ j := by omega
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  -- a trial has at most `j` rounds
  have hT : UnliftBox.trialLength g ℓ₀ j ≤ j := by
    unfold UnliftBox.trialLength UnliftBox.rank
    set m := Nat.findGreatest (fun ℓ ↦ (g.t (ℓ + 2) : ℝ) ≤ (j : ℝ) ^ (1 / 16 : ℝ)) j with hm
    rcases le_total m ℓ₀ with h | h
    · rwa [max_eq_left h]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rwa [max_eq_left (by omega)]
    rw [max_eq_right h]
    have h3 : (g.t (m + 2) : ℝ) ≤ (j : ℝ) ^ (1 / 16 : ℝ) :=
      Nat.findGreatest_of_ne_zero hm.symm h0.ne'
    have h4 := h3.trans (Real.rpow_le_self_of_one_le hj' (by norm_num))
    exact (g.strictMono.monotone (Nat.le_succ _)).trans (by exact_mod_cast h4)
  -- a test has at most `3 j` trials
  have hm : UnliftBox.numTrials g ℓ₀ j ≤ 3 * j := by
    have hb : 1 ≤ g.logEnd (UnliftBox.rank g ℓ₀ j + 2) := by
      have h3 : 3 ≤ g.t (UnliftBox.rank g ℓ₀ j + 2) :=
        (Nat.succ_le_of_lt (g.two_le_t_one.trans_lt (g.strictMono one_lt_two))).trans
          (g.strictMono.monotone (by omega))
      rw [Grid.logEnd, Real.le_log_iff_exp_le (by positivity)]
      have h4 : (3 : ℝ) ≤ g.t (UnliftBox.rank g ℓ₀ j + 2) := by exact_mod_cast h3
      linarith [Real.exp_one_lt_d9]
    have hη : UnliftBox.margin g ℓ₀ j ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
    have hη0 : 0 ≤ UnliftBox.margin g ℓ₀ j := Real.rpow_nonneg (by linarith) _
    have h5 : (j : ℝ) / g.logEnd (UnliftBox.rank g ℓ₀ j + 2) ≤ j := div_le_self (by linarith) hb
    refine Nat.ceil_le.2 ?_
    push_cast
    exact mul_le_mul (by linarith) h5 (by positivity) (by norm_num)
  calc 4 * UnliftBox.numTrials g ℓ₀ j * UnliftBox.trialLength g ℓ₀ j
      ≤ 4 * (3 * j) * j := by gcongr
    _ ≤ 53 * j ^ 2 := by nlinarith

/-! ### The class of three laws -/

/-- The class of the laws `δ_0`, `δ_{1/2}` and `Ber(3/4)` [INC-P019, Theorem
`thm:between`(iii)]. -/
noncomputable def threeLaws : Set (Measure ℝ) :=
  {Measure.dirac 0, Measure.dirac (1 / 2), Ber((1 : ℝ), 0, ⟨3 / 4, by norm_num, by norm_num⟩)}

lemma threeLaws_subset_unitLaws : threeLaws ⊆ unitLaws := by
  rintro _ (rfl | rfl | rfl)
  · exact dirac_mem_unitLaws (by simp)
  · exact dirac_mem_unitLaws (by norm_num)
  · exact bernoulliMeasure_mem_unitLaws _

lemma isLawClass_threeLaws : IsLawClass threeLaws where
  nonempty := ⟨_, .inl rfl⟩
  isProbabilityMeasure P hP := (threeLaws_subset_unitLaws hP).1
  integrable P hP := by
    have := (threeLaws_subset_unitLaws hP).1
    exact Integrable.of_mem_Icc 0 1 aemeasurable_id (threeLaws_subset_unitLaws hP).2

/-- In this class, `𝒦(δ_0, 1/2) = KL(δ_0, Ber(3/4)) = log 4`. -/
lemma dInf_threeLaws : dInf threeLaws (Measure.dirac 0) (1 / 2) = ENNReal.ofReal (Real.log 4) := by
  have hkl : klDiv (Measure.dirac 0) Ber((1 : ℝ), 0, ⟨3 / 4, by norm_num, by norm_num⟩) =
      ENNReal.ofReal (Real.log 4) := by
    rw [← bernoulliMeasure_zero (1 : ℝ) 0, LMLExplore.klDiv_bernoulliMeasure one_ne_zero]
    refine (LMLExplore.klBer_zero_left (by norm_num)).trans ?_
    rw [← Real.log_inv]
    norm_num
  have hmem : Ber((1 : ℝ), 0, ⟨3 / 4, by norm_num, by norm_num⟩) ∈ threeLaws := .inr (.inr rfl)
  refine le_antisymm ((dInf_le hmem ?_).trans_eq hkl) (le_dInf_iff.2 ?_)
  · rw [integral_bernoulli]
    norm_num
  · rintro _ (rfl | rfl | rfl) hR
    · norm_num at hR
    · norm_num at hR
    · exact hkl.ge

/-! ### The witnesses -/

/-- `Incognita.Statements.P019.pair_box`: `threeLaws`, KL-UCB, the pair `(δ_0, δ_{1/2})`, the
constant samples as typical sets, `β₀ = ζ = 1` and `δ = 1/2`. -/
lemma pair_box_satisfiable :
    ∃ (F : Set (Measure ℝ)) (box : Algorithm Unit (Fin 2) ℝ) (P Q : Measure ℝ)
      (LP LQ : SampleSets) (β₀ ζ δ : ℝ) (k₀ : ℕ), IsLawClass F ∧ IsLogarithmicBox F box ∧
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ∈ F ∧ Q ∈ F ∧ P[id] < Q[id] ∧
      LP.IsTypical P ∧ LQ.IsTypical Q ∧ 1 ≤ β₀ ∧ 0 < ζ ∧ ENNReal.ofReal ζ < dInf F P Q[id] ∧
      δ ∈ Set.Ioo 0 1 ∧ 1 ≤ k₀ ∧
      ∀ k, k₀ ≤ k → PairBox.phaseEnd δ k + (2 * ⌈√(PairBox.level δ (k + 1) : ℝ)⌉₊ +
        PairBox.confirmSize ζ δ (PairBox.level δ (k + 1)) + PairBox.level δ (k + 1) ^ 2 +
          Lift.maxSamples β₀ (PairBox.level δ (k + 1))) ≤ PairBox.phaseEnd δ (k + 1) := by
  obtain ⟨k₀, hk₀, hlong⟩ := exists_pairBox_phase_long
  refine ⟨threeLaws, klucb, Measure.dirac 0, Measure.dirac (1 / 2), .const 0, .const (1 / 2), 1, 1,
    1 / 2, k₀, isLawClass_threeLaws, isLogarithmicBox_klucb threeLaws_subset_unitLaws,
    inferInstance, inferInstance, .inl rfl, .inr (.inl rfl), by simp,
    SampleSets.isTypical_dirac 0,
    SampleSets.isTypical_dirac (1 / 2), le_rfl, one_pos, ?_, by norm_num, hk₀, hlong⟩
  rw [integral_dirac, id_eq, dInf_threeLaws]
  refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 ?_
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

/-- `Incognita.Statements.P019.unlift`: `threeLaws`, the grid `dexpTwo`, with limit `x = 2`, the
learner of Theorem `thm:between`(iii) and `ℓ₀ = 1`. -/
lemma unlift_satisfiable :
    ∃ (F : Set (Measure ℝ)) (g : Grid 2) (x : ℝ) (π : Algorithm Unit (Fin 2) ℝ) (ℓ₀ n₀ : ℕ),
      IsLawClass F ∧ 1 < x ∧ Tendsto g.ratio atTop (𝓝 x) ∧ IsLogarithmicOnGrid F g π ∧ 1 ≤ ℓ₀ ∧
      (∀ ℓ, ℓ₀ ≤ ℓ → (g.t (ℓ + 2) : ℝ) / 2 ≤ (g.t (ℓ + 2) : ℝ) - g.t (ℓ + 1)) ∧ 1 ≤ n₀ ∧
      ∀ n, n₀ ≤ n → UnliftBox.phaseEnd n + 4 * UnliftBox.numTrials g ℓ₀ (n + 1) *
        UnliftBox.trialLength g ℓ₀ (n + 1) ≤ UnliftBox.phaseEnd (n + 1) := by
  obtain ⟨n₀, hn₀, hlong⟩ := exists_unliftBox_phase_long dexpTwo 1
  have h34 : (1 / 2 : ℝ) < ((⟨3 / 4, by norm_num, by norm_num⟩ : I) : ℝ) := by norm_num
  have h34' : ((⟨3 / 4, by norm_num, by norm_num⟩ : I) : ℝ) < 1 := by norm_num
  obtain ⟨π, hπ, -⟩ := exists_isLogarithmicOnGrid_of_oneSided
    (Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))) (threeLaws_oneSided h34 h34')
    dexpTwo one_le_two (tendsto_ratio_doublyExp _) one_pos
  refine ⟨threeLaws, dexpTwo, 2, π, 1, n₀, isLawClass_threeLaws, one_lt_two,
    tendsto_ratio_doublyExp _, hπ, le_rfl, fun ℓ hℓ ↦ ?_, hn₀, hlong⟩
  have h1 : 2 * dexpTwo.t (ℓ + 1) ≤ dexpTwo.t (ℓ + 2) := by
    rw [Grid.doublyExp_t (by omega), Grid.doublyExp_t (by omega), ← pow_succ']
    exact Nat.pow_le_pow_right two_pos (Nat.pow_lt_pow_right one_lt_two (by omega))
  have h2 : 2 * (dexpTwo.t (ℓ + 1) : ℝ) ≤ dexpTwo.t (ℓ + 2) := by exact_mod_cast h1
  linarith

end Incognita.P019
