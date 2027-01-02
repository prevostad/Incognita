/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.SeveralSourcesAlternative
public import Incognita.TransferBandits.EmpiricalTransfer
public import Incognita.TransferBandits.RobustProfile

/-! # The learner Robust-Transfer

The index and the learner of [INC-P021, def:robust] (paper `P021-price-of-unknown-drift`,
Algorithm `alg:robust`): KL-UCB, with the cheapest explanation of the source data added to the
evidence of the target data.

## Conventions

* Rounds are numbered from `0`: the kernel of round `n` chooses the paper's `A_{n+1}` from the
  history of `n` rounds, and at a round `n ≥ K` it reads the indices `U_a(n)`.
* The empirical laws are LMLExplore's `empiricalLaw`, and the products `N · 𝒦_inf` are in `ℝ≥0∞`, so
  a term with `N = 0` is `0` whatever the empirical law of an empty sample.
* `𝒦_inf` is `dInf unitLaws`, as in `Incognita.TransferBandits.RobustProfile`.
* Ties are broken arbitrarily: `IsRobustTransfer β π` is a property of a learner `π`, which any rule
  for the ties satisfies, and the statements are about every such learner. The learner does not
  depend on the horizon; as a sequence it is `fun _ ↦ π`.

## Main definitions

* `cheapestExplanation f n' P' ℓ μ`: `𝒱_a(μ, t)` for given sizes, laws and level `ℓ = log t`.
* `robustLevelIndex f n P n' P' ℓ`: the index for given sizes, laws and level.
* `robustIndex β t x a`: the index `U_a(t)` read on the source data and the history.
* `IsRobustTransfer β π`: `π` is Robust-Transfer for the profile `β`.
* `robustIndexAt β ℓ x a`, `IsRobustTransferT β π`: the index at a level `ℓ` in place of `log t`,
  and the learner Robust-Transfer-T of [INC-P021, def:robust-T], which uses the level `log T`.

## Main statements

* `cheapestExplanation_zero`, `robustLevelIndex_zero` (known case: without source samples, the index
  is that of KL-UCB at the level `(1 - β_a(0)) log t`).
* `robustLevelIndex_mem_Icc`, `measurable_robustIndex`.
* `exists_isRobustTransfer`, `exists_isRobustTransferT` (witnesses): the learners exist for every
  profile.
* `IsRobustTransfer.policy_eq_zero` (exclusion): no arm is pulled twice in the first `K` rounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory LMLExplore.Bandits LMLExplore.Identification
open Incognita.BatchedBandits (unitLaws)

open scoped ENNReal

namespace Incognita.TransferBandits

/-! ### `𝒦_inf` at a level below `1` -/

/-- A probability law that is not on `[0, 1]` is at an infinite divergence of the laws on
`[0, 1]`. -/
lemma dInf_unitLaws_eq_top_of_notMem {P : Measure ℝ} [IsProbabilityMeasure P] (hP : P ∉ unitLaws)
    (μ : ℝ) : dInf unitLaws P μ = ∞ :=
  top_le_iff.1 <| le_dInf_iff.2 fun Q hQ _ ↦ by
    rw [klDiv_of_not_ac fun hac ↦ hP ⟨inferInstance, hac.ae_le hQ.2⟩]

/-- The modulus of `𝒦_inf` in the level, for any probability law: [INC-P000, Lemma `lem:kinf`(v)]
is the case of a law on `[0, 1]`. -/
lemma dInf_unitLaws_le_add_of_prob (P : Measure ℝ) [IsProbabilityMeasure P] {μ ε : ℝ}
    (hμ : μ < 1) :
    dInf unitLaws P μ ≤ dInf unitLaws P (μ - ε) + ENNReal.ofReal (ε / (1 - μ)) := by
  by_cases hP : P ∈ unitLaws
  · exact BatchedBandits.dInf_unitLaws_le_add hP hμ
  · simp [dInf_unitLaws_eq_top_of_notMem hP]

/-- `𝒦_inf(·, μ)` is a measurable function of the law, for `μ < 1`. -/
lemma measurable_dInf_unitLaws {μ : ℝ} (hμ : μ < 1) :
    Measurable fun P : ProbabilityMeasure ℝ ↦ dInf unitLaws (P : Measure ℝ) μ := by
  have h := ((P013.lowerSemicontinuous_unitProgramme unitTvClass_mem_unitDistanceClasses 1 1).comp
    (g := fun P : ProbabilityMeasure ℝ ↦ (P, P, (0 : ℝ), μ)) (by fun_prop)).measurable
  convert h using 2 with P
  rw [P016.dInf_unitLaws_eq_kInfUpper _ hμ, Function.comp_apply,
    unitProgramme_zero_right unitTvClass zero_le_one one_pos, ENNReal.ofReal_one, one_mul]

/-- `𝒦_inf(P, 0) = 0` for a law on `[0, 1]`. -/
lemma dInf_unitLaws_zero {P : Measure ℝ} (hP : P ∈ unitLaws) : dInf unitLaws P 0 = 0 := by
  rcases (BatchedBandits.integral_id_mem_Icc_of_mem_unitLaws hP).1.eq_or_lt with h | h
  · have h1 := BatchedBandits.dInf_unitLaws_le_ofReal_log hP h.ge one_pos
    rw [← h] at h1
    simpa using h1
  · exact BatchedBandits.dInf_unitLaws_eq_zero_of_lt_integral hP h

/-! ### The cheapest explanation -/

variable {σ : Type*}

/-- The **cheapest explanation** `𝒱_a(μ, t) = inf_{s ∈ [0, μ]^σ} {∑_i N'_i 𝒦_inf(ν̂'_i, s_i) +
β_a(μ - s) log t}` of the source data by a target mean `μ` [INC-P021, eq:V], with `f = β_a`, the
sizes `n'`, the empirical laws `P'` and `ℓ = log t`, in `[0, ∞]`. -/
noncomputable def cheapestExplanation [Fintype σ] (f : (σ → ℝ) → ℝ) (n' : σ → ℕ)
    (P' : σ → Measure ℝ) (ℓ μ : ℝ) : ℝ≥0∞ :=
  ⨅ s ∈ Set.Icc (0 : σ → ℝ) fun _ ↦ μ,
    ∑ i, (n' i : ℝ≥0∞) * dInf unitLaws (P' i) (s i) + ENNReal.ofReal (f (fun i ↦ μ - s i) * ℓ)

variable [Fintype σ] {f : (σ → ℝ) → ℝ} {n' : σ → ℕ} {ℓ μ : ℝ}

/-- Known case: without source samples, the cheapest explanation is the absence of drift, at the
price `β_a(0) log t`. -/
lemma cheapestExplanation_zero (hf : MonotoneOn f (Set.Icc 0 1)) (hℓ : 0 ≤ ℓ)
    (P' : σ → Measure ℝ) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    cheapestExplanation f 0 P' ℓ μ = ENNReal.ofReal (f 0 * ℓ) := by
  refine le_antisymm ((iInf₂_le (fun _ ↦ μ) ⟨fun _ ↦ hμ.1, le_rfl⟩).trans_eq ?_)
    (le_iInf₂ fun s hs ↦ ?_)
  · simp [Pi.zero_def]
  · have hz := sub_mem_Icc_of_mem_Icc hμ.2 hs
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (hf (Set.left_mem_Icc.2 zero_le_one) hz hz.1) hℓ)).trans le_add_self

/-- A larger target mean is harder to explain. -/
lemma cheapestExplanation_mono (hf : MonotoneOn f (Set.Icc 0 1)) (hℓ : 0 ≤ ℓ)
    (P' : σ → Measure ℝ) {μ₁ μ₂ : ℝ} (h1 : 0 ≤ μ₁) (h12 : μ₁ ≤ μ₂) (h2 : μ₂ ≤ 1) :
    cheapestExplanation f n' P' ℓ μ₁ ≤ cheapestExplanation f n' P' ℓ μ₂ := by
  refine le_iInf₂ fun s hs ↦ (iInf₂_le (fun i ↦ min (s i) μ₁)
    ⟨fun i ↦ le_min (hs.1 i) h1, fun i ↦ min_le_right _ _⟩).trans ?_
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ mul_le_mul_right
    (BatchedBandits.dInf_mono _ _ (min_le_left _ _)) _)
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hf ?_ ?_ fun i ↦ ?_) hℓ))
  · exact sub_mem_Icc_of_mem_Icc (h12.trans h2)
      ⟨fun i ↦ le_min (hs.1 i) h1, fun i ↦ min_le_right _ _⟩
  · exact sub_mem_Icc_of_mem_Icc h2 hs
  · have := hs.2 i
    dsimp only at this ⊢
    rcases min_cases (s i) μ₁ with h | h <;> linarith [h.1]

/-- The level `s_i` of an explanation of `q` read on a countable set: `q` itself, or a rational
number put in `[0, q]`. -/
private noncomputable def gridLevel (q : ℝ) : Option ℚ → ℝ
  | none => q
  | some r => max 0 (min r q)

/-- The infimum of the cheapest explanation may be taken over a countable set of explanations:
raising `s` a little does not raise the price of the drift, and raises `𝒦_inf` a little. -/
private lemma cheapestExplanation_eq_iInf (hf : MonotoneOn f (Set.Icc 0 1)) (hℓ : 0 ≤ ℓ)
    (P' : σ → ProbabilityMeasure ℝ) {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    cheapestExplanation f n' (fun i ↦ P' i) ℓ q = ⨅ r : σ → Option ℚ,
      ∑ i, (n' i : ℝ≥0∞) * dInf unitLaws (P' i) (gridLevel q (r i)) +
        ENNReal.ofReal (f (fun i ↦ q - gridLevel q (r i)) * ℓ) := by
  have hmem : ∀ r, gridLevel q r ∈ Set.Icc 0 q := fun r ↦ by
    cases r with
    | none => exact ⟨hq.1, le_rfl⟩
    | some r => exact ⟨le_max_left _ _, max_le hq.1 (min_le_right _ _)⟩
  refine le_antisymm (le_iInf fun r ↦ iInf₂_le (fun i ↦ gridLevel q (r i))
    ⟨fun i ↦ (hmem (r i)).1, fun i ↦ (hmem (r i)).2⟩) (le_iInf₂ fun s hs ↦ ?_)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  set N : ℝ := 1 + ∑ i, (n' i : ℝ) with hN
  have hN0 : 0 < N := by positivity
  set ε : ℝ := δ * (1 - q) / N with hε
  have hε0 : 0 < ε := by have : (0 : ℝ) < δ := hδ; positivity
  have hr : ∀ i, ∃ r, s i ≤ gridLevel q r ∧ gridLevel q r - ε ≤ s i := fun i ↦ by
    rcases (hs.2 i).eq_or_lt with h | h
    · exact ⟨none, h.le, by rw [h]; exact sub_le_self _ hε0.le⟩
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_min h (lt_add_of_pos_right (s i) hε0))
      have h0 : 0 ≤ s i := hs.1 i
      have hg : gridLevel q (some r) = r := by
        rw [gridLevel, min_eq_left (hr2.trans_le (min_le_left _ _)).le, max_eq_right (by linarith)]
      refine ⟨some r, by rw [hg]; exact hr1.le, ?_⟩
      rw [hg]
      linarith [hr2.trans_le (min_le_right _ _)]
  choose r hr1 hr2 using hr
  refine (iInf_le _ r).trans ?_
  have hsum : ∑ i, (n' i : ℝ≥0∞) * dInf unitLaws (P' i) (gridLevel q (r i)) ≤
      ∑ i, (n' i : ℝ≥0∞) * dInf unitLaws (P' i) (s i) + δ := by
    calc _ ≤ ∑ i, ((n' i : ℝ≥0∞) * dInf unitLaws (P' i) (s i) +
          ENNReal.ofReal (n' i * (ε / (1 - q)))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : gridLevel q (r i) < 1 := (hmem _).2.trans_lt hq.2
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← mul_add]
          refine mul_le_mul_right ((dInf_unitLaws_le_add_of_prob _ (ε := ε) h1).trans
            (add_le_add (BatchedBandits.dInf_mono _ _ (hr2 i)) (ENNReal.ofReal_le_ofReal ?_))) _
          exact div_le_div_of_nonneg_left hε0.le h1q (by linarith [(hmem (r i)).2])
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity,
            ← Finset.sum_mul]
          refine add_le_add le_rfl (ENNReal.ofReal_le_of_le_toReal ?_)
          have h2 : ε / (1 - q) = δ / N := by rw [hε]; field_simp
          rw [ENNReal.coe_toReal, h2, ← mul_div_assoc, div_le_iff₀ hN0, mul_comm]
          exact mul_le_mul_of_nonneg_left (by linarith) δ.coe_nonneg
  have hpay : f (fun i ↦ q - gridLevel q (r i)) ≤ f fun i ↦ q - s i :=
    hf (sub_mem_Icc_of_mem_Icc hq.2.le ⟨fun i ↦ (hmem (r i)).1, fun i ↦ (hmem (r i)).2⟩)
      (sub_mem_Icc_of_mem_Icc hq.2.le hs) fun i ↦ sub_le_sub_left (hr1 i) q
  calc _ ≤ ∑ i, (n' i : ℝ≥0∞) * dInf unitLaws (P' i) (s i) + δ +
        ENNReal.ofReal (f (fun i ↦ q - s i) * ℓ) :=
        add_le_add hsum (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpay hℓ))
    _ = _ := by rw [add_right_comm]

/-- The cheapest explanation is a measurable function of the empirical laws. -/
lemma measurable_cheapestExplanation (hf : MonotoneOn f (Set.Icc 0 1)) (hℓ : 0 ≤ ℓ) (n' : σ → ℕ)
    {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) : Measurable fun P' : σ → ProbabilityMeasure ℝ ↦
      cheapestExplanation f n' (fun i ↦ P' i) ℓ q := by
  simp only [cheapestExplanation_eq_iInf hf hℓ _ hq]
  refine .iInf fun r ↦ (Finset.measurable_sum _ fun i _ ↦ ?_).add_const _
  have h1 : gridLevel q (r i) < 1 := by
    cases r i with
    | none => exact hq.2
    | some r => exact max_lt one_pos ((min_le_right _ _).trans_lt hq.2)
  exact ((measurable_dInf_unitLaws h1).comp (measurable_pi_apply i)).const_mul _

/-! ### The index -/

/-- The index of [INC-P021, eq:index] for given data: the supremum of the `μ ∈ [0, 1)` with
`n 𝒦_inf(P, μ) + 𝒱(μ) ≤ ℓ`, where `n = N_a(t)`, `P = ν̂_a(t)`, `ℓ = log t` and `𝒱` is
`cheapestExplanation f n' P' ℓ`. The set contains `0` when the observations are in `[0, 1]`
(`zero_mem_robustLevelIndex`). -/
noncomputable def robustLevelIndex (f : (σ → ℝ) → ℝ) (n : ℕ) (P : Measure ℝ) (n' : σ → ℕ)
    (P' : σ → Measure ℝ) (ℓ : ℝ) : ℝ :=
  sSup {μ ∈ Set.Ico (0 : ℝ) 1 |
    (n : ℝ≥0∞) * dInf unitLaws P μ + cheapestExplanation f n' P' ℓ μ ≤ ENNReal.ofReal ℓ}

/-- The index is in `[0, 1]`. -/
lemma robustLevelIndex_mem_Icc (f : (σ → ℝ) → ℝ) (n : ℕ) (P : Measure ℝ) (n' : σ → ℕ)
    (P' : σ → Measure ℝ) (ℓ : ℝ) : robustLevelIndex f n P n' P' ℓ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.sSup_nonneg fun _ h ↦ h.1.1, Real.sSup_le (fun _ h ↦ h.1.2.le) zero_le_one⟩

/-- The set of the index contains `0` [INC-P021, sec:main], for observations in `[0, 1]`. -/
lemma zero_mem_robustLevelIndex {n : ℕ} {P : Measure ℝ} {P' : σ → Measure ℝ}
    (hP : n ≠ 0 → P ∈ unitLaws) (hP' : ∀ i, n' i ≠ 0 → P' i ∈ unitLaws)
    (hf : ∀ z ∈ Set.Icc (0 : σ → ℝ) 1, f z ≤ 1) (hℓ : 0 ≤ ℓ) :
    (0 : ℝ) ∈ {μ ∈ Set.Ico (0 : ℝ) 1 |
      (n : ℝ≥0∞) * dInf unitLaws P μ + cheapestExplanation f n' P' ℓ μ ≤ ENNReal.ofReal ℓ} := by
  have key : ∀ {m : ℕ} {R : Measure ℝ}, (m ≠ 0 → R ∈ unitLaws) →
      (m : ℝ≥0∞) * dInf unitLaws R 0 = 0 := fun {m R} h ↦ by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [dInf_unitLaws_zero (h hm), mul_zero]
  refine ⟨⟨le_rfl, one_pos⟩, ?_⟩
  rw [key hP, zero_add]
  refine (iInf₂_le (0 : σ → ℝ) ⟨le_rfl, le_rfl⟩).trans ?_
  simp only [Pi.zero_apply, key (hP' _), Finset.sum_const_zero, zero_add, sub_zero]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hℓ
    (hf _ ⟨fun _ ↦ le_rfl, fun _ ↦ zero_le_one⟩))

/-- Known case [INC-P021, rem:index]: without source samples, the index is that of KL-UCB at the
level `(1 - β_a(0)) log t`. -/
lemma robustLevelIndex_zero (hf : MonotoneOn f (Set.Icc 0 1)) (h0 : f 0 ∈ Set.Icc (0 : ℝ) 1)
    (hℓ : 0 ≤ ℓ) (n : ℕ) (P : Measure ℝ) (P' : σ → Measure ℝ) :
    robustLevelIndex f n P 0 P' ℓ = sSup {μ ∈ Set.Ico (0 : ℝ) 1 |
      (n : ℝ≥0∞) * dInf unitLaws P μ ≤ ENNReal.ofReal ((1 - f 0) * ℓ)} := by
  rw [robustLevelIndex]
  congr 1
  ext μ
  refine and_congr_right fun hμ ↦ ?_
  rw [cheapestExplanation_zero hf hℓ P' ⟨hμ.1, hμ.2.le⟩, sub_mul, one_mul,
    ENNReal.ofReal_sub _ (mul_nonneg h0.1 hℓ)]
  exact (ENNReal.le_sub_iff_add_le_right ENNReal.ofReal_ne_top
    (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hℓ h0.2))).symm

/-- The index is above `b ≥ 0` if and only if some rational level above `b` satisfies the
constraint. -/
lemma lt_robustLevelIndex_iff (hf : MonotoneOn f (Set.Icc 0 1)) (hℓ : 0 ≤ ℓ) {n : ℕ}
    {P : Measure ℝ} {P' : σ → Measure ℝ} {b : ℝ} (hb : 0 ≤ b) :
    b < robustLevelIndex f n P n' P' ℓ ↔ ∃ q : ℚ, (b < q ∧ (q : ℝ) < 1) ∧
      (n : ℝ≥0∞) * dInf unitLaws P q + cheapestExplanation f n' P' ℓ q ≤ ENNReal.ofReal ℓ := by
  constructor
  · intro h
    have hne : {μ ∈ Set.Ico (0 : ℝ) 1 | (n : ℝ≥0∞) * dInf unitLaws P μ +
        cheapestExplanation f n' P' ℓ μ ≤ ENNReal.ofReal ℓ}.Nonempty := by
      by_contra hne
      rw [robustLevelIndex, Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty] at h
      exact h.not_ge hb
    obtain ⟨μ, ⟨hμ, hle⟩, hbμ⟩ := exists_lt_of_lt_csSup hne h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hbμ
    refine ⟨q, ⟨hq1, hq2.trans hμ.2⟩, le_trans ?_ hle⟩
    exact add_le_add (mul_le_mul_right (BatchedBandits.dInf_mono _ _ hq2.le) _)
      (cheapestExplanation_mono hf hℓ P' (hb.trans hq1.le) hq2.le hμ.2.le)
  · rintro ⟨q, ⟨hq1, hq2⟩, hle⟩
    exact hq1.trans_le (le_csSup ⟨1, fun _ h ↦ h.1.2.le⟩ ⟨⟨hb.trans hq1.le, hq2⟩, hle⟩)

/-- The index is a measurable function of the empirical laws. -/
lemma measurable_robustLevelIndex (hf : MonotoneOn f (Set.Icc 0 1)) (hℓ : 0 ≤ ℓ) (n : ℕ)
    (n' : σ → ℕ) : Measurable fun z : ProbabilityMeasure ℝ × (σ → ProbabilityMeasure ℝ) ↦
      robustLevelIndex f n z.1 n' (fun i ↦ z.2 i) ℓ := by
  refine measurable_of_Ioi fun b ↦ ?_
  rcases lt_or_ge b 0 with hb | hb
  · convert MeasurableSet.univ
    exact Set.eq_univ_of_forall fun z ↦ hb.trans_le (robustLevelIndex_mem_Icc _ _ _ _ _ _).1
  have h : (fun z : ProbabilityMeasure ℝ × (σ → ProbabilityMeasure ℝ) ↦
      robustLevelIndex f n z.1 n' (fun i ↦ z.2 i) ℓ) ⁻¹' Set.Ioi b =
        ⋃ q : ℚ, ⋃ _ : b < q ∧ (q : ℝ) < 1, {z | (n : ℝ≥0∞) * dInf unitLaws (z.1 : Measure ℝ) q +
          cheapestExplanation f n' (fun i ↦ z.2 i) ℓ q ≤ ENNReal.ofReal ℓ} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioi, lt_robustLevelIndex_iff hf hℓ hb, Set.mem_iUnion,
      Set.mem_ofPred_eq, exists_prop]
  rw [h]
  refine .iUnion fun q ↦ .iUnion fun hq ↦ measurableSet_le (.add ?_ ?_) measurable_const
  · exact ((measurable_dInf_unitLaws hq.2).comp measurable_fst).const_mul _
  · exact (measurable_cheapestExplanation hf hℓ n' ⟨hb.trans hq.1.le, hq.2⟩).comp measurable_snd

/-! ### The learner -/

variable {α : Type*}

open Classical in
/-- The index `U_a(t)` of Robust-Transfer [INC-P021, eq:index], computed from the source data and
the history `x = (s, h)` of `t` rounds: `robustLevelIndex` for `β_a`, the number of pulls `N_a(t)`,
the empirical law of the rewards of `a`, the sizes `N'_{a,i}`, the empirical laws of the source
samples of `(a, i)`, and `log t`. -/
noncomputable def robustIndex (β : α → (σ → ℝ) → ℝ) (t : ℕ)
    (x : Source (α × σ) × (Fin t → α × ℝ)) (a : α) : ℝ :=
  robustLevelIndex (β a) (onlineCount a x.2)
    (LMLExplore.empiricalLaw Finset.univ (fun i ↦ (x.2 i).1) (fun i ↦ (x.2 i).2) a)
    (fun i ↦ sourceCount (a, i) x.1)
    (fun i ↦ LMLExplore.empiricalLaw (Finset.range (sourceCount (a, i) x.1)) (fun _ ↦ ())
      (x.1.2 (a, i)) ())
    (Real.log t)

open Classical in
/-- The index of Robust-Transfer **at the level `ℓ`**: `robustIndex` with `ℓ` in place of `log t`,
in the price of the drift and in the constraint. Robust-Transfer-T [INC-P021, def:robust-T] uses
`ℓ = log T` at every round. -/
noncomputable def robustIndexAt (β : α → (σ → ℝ) → ℝ) (ℓ : ℝ) {t : ℕ}
    (x : Source (α × σ) × (Fin t → α × ℝ)) (a : α) : ℝ :=
  robustLevelIndex (β a) (onlineCount a x.2)
    (LMLExplore.empiricalLaw Finset.univ (fun i ↦ (x.2 i).1) (fun i ↦ (x.2 i).2) a)
    (fun i ↦ sourceCount (a, i) x.1)
    (fun i ↦ LMLExplore.empiricalLaw (Finset.range (sourceCount (a, i) x.1)) (fun _ ↦ ())
      (x.1.2 (a, i)) ())
    ℓ

/-- Known case: at the level `log t`, it is the index `U_a(t)` of Robust-Transfer. -/
lemma robustIndexAt_log (β : α → (σ → ℝ) → ℝ) (t : ℕ) (x : Source (α × σ) × (Fin t → α × ℝ))
    (a : α) : robustIndexAt β (Real.log t) x a = robustIndex β t x a := rfl

variable [MeasurableSpace α] {β : α → (σ → ℝ) → ℝ}

/-- The index at a level `ℓ ≥ 0` is a measurable function of the source data and of the history. -/
lemma measurable_robustIndexAt [MeasurableSingletonClass α] (hβ : IsRobustnessProfile β) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (t : ℕ) (a : α) :
    Measurable fun x : Source (α × σ) × (Fin t → α × ℝ) ↦ robustIndexAt β ℓ x a := by
  classical
  -- a measure as a probability law, with a default value
  let G : Measure ℝ → ProbabilityMeasure ℝ := fun m ↦
    if h : IsProbabilityMeasure m then ⟨m, h⟩ else diracProba 0
  have hG : Measurable G := by
    refine Measurable.dite (s := {m : Measure ℝ | IsProbabilityMeasure m})
      (f := fun m ↦ (⟨m.val, m.property⟩ : ProbabilityMeasure ℝ)) (measurable_subtypeVal.subtype_mk)
      measurable_const ?_
    simp only [isProbabilityMeasure_iff]
    exact Measure.measurable_coe .univ (measurableSet_singleton 1)
  have hGeq : ∀ {m : Measure ℝ}, IsProbabilityMeasure m → (G m : Measure ℝ) = m := fun {m} h ↦ by
    have hm : G m = ⟨m, h⟩ := dite_eq_left h
    rw [hm]
    rfl
  have h1 : Measurable fun x : Source (α × σ) × (Fin t → α × ℝ) ↦ LMLExplore.empiricalLaw
      Finset.univ (fun i ↦ (x.2 i).1) (fun i ↦ (x.2 i).2) a :=
    LMLExplore.measurable_empiricalLaw
      (X := fun i (x : Source (α × σ) × (Fin t → α × ℝ)) ↦ (x.2 i).1) (Y := fun i x ↦ (x.2 i).2)
      (fun _ _ ↦ by fun_prop) (fun _ _ ↦ by fun_prop) a
  have h2 : ∀ i, Measurable fun x : Source (α × σ) × (Fin t → α × ℝ) ↦ LMLExplore.empiricalLaw
      (Finset.range (sourceCount (a, i) x.1)) (fun _ ↦ ()) (x.1.2 (a, i)) () := fun i ↦ by
    have h : Measurable fun q : ℕ × (ℕ → ℝ) ↦
        LMLExplore.empiricalLaw (Finset.range q.1) (fun _ ↦ ()) q.2 () :=
      measurable_from_prod_countable_right fun m ↦
        LMLExplore.measurable_empiricalLaw (u := Finset.range m) (X := fun _ _ ↦ ())
          (Y := fun i (y : ℕ → ℝ) ↦ y i) (fun _ _ ↦ measurable_const) (fun _ _ ↦ by fun_prop) ()
    exact h.comp (f := fun x : Source (α × σ) × (Fin t → α × ℝ) ↦
      (x.1.1 (a, i), x.1.2 (a, i))) (by fun_prop)
  have h3 : Measurable fun q : (ℕ × (σ → ℕ)) × ProbabilityMeasure ℝ × (σ → ProbabilityMeasure ℝ) ↦
      robustLevelIndex (β a) q.1.1 q.2.1 q.1.2 (fun i ↦ q.2.2 i) ℓ :=
    measurable_from_prod_countable_right fun m ↦
      measurable_robustLevelIndex (hβ.monotoneOn a) hℓ m.1 m.2
  have hN : Measurable fun x : Source (α × σ) × (Fin t → α × ℝ) ↦
      (onlineCount a x.2, fun i ↦ sourceCount (a, i) x.1) :=
    ((measurable_onlineCount a).comp measurable_snd).prodMk
      (measurable_pi_iff.2 fun i ↦ ((measurable_pi_apply (a, i)).comp measurable_fst).comp
        measurable_fst)
  have h4 := h3.comp (hN.prodMk
    ((hG.comp h1).prodMk (measurable_pi_iff.2 fun i ↦ hG.comp (h2 i))))
  convert h4 using 2 with x
  -- the empirical law of an empty sample does not matter
  have key : ∀ {m : ℕ} {R : Measure ℝ} (μ : ℝ), (m ≠ 0 → IsProbabilityMeasure R) →
      (m : ℝ≥0∞) * dInf unitLaws R μ = (m : ℝ≥0∞) * dInf unitLaws (G R : Measure ℝ) μ :=
    fun {m R} μ h ↦ by
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · rw [hGeq (h hm)]
  have k1 := fun μ ↦ key (m := onlineCount a x.2) (R := LMLExplore.empiricalLaw Finset.univ
    (fun i ↦ (x.2 i).1) (fun i ↦ (x.2 i).2) a) μ fun h ↦
      LMLExplore.isProbabilityMeasure_empiricalLaw_of_card_ne_zero (by
        simpa only [onlineCount] using h)
  have k2 := fun i μ ↦ key (m := sourceCount (a, i) x.1) (R := LMLExplore.empiricalLaw
    (Finset.range (sourceCount (a, i) x.1)) (fun _ ↦ ()) (x.1.2 (a, i)) ()) μ fun h ↦
      LMLExplore.isProbabilityMeasure_empiricalLaw_of_card_ne_zero (by simpa using h)
  simp only [robustIndexAt, robustLevelIndex, cheapestExplanation, Function.comp_apply, k1, k2]

/-- The index `U_a(t)` is a measurable function of the source data and of the history. -/
lemma measurable_robustIndex [MeasurableSingletonClass α] (hβ : IsRobustnessProfile β) (t : ℕ)
    (a : α) : Measurable fun x : Source (α × σ) × (Fin t → α × ℝ) ↦ robustIndex β t x a :=
  measurable_robustIndexAt hβ (Real.log_natCast_nonneg t) t a

/-- **Robust-Transfer** [INC-P021, def:robust]: the learner `π` pulls each arm once (at a round
`n < K`, an arm not pulled yet), then, at each round `n ≥ K`, an arm of largest index `U_a(n)`. The
rule for the ties, and the order of the first pulls, are free. -/
def IsRobustTransfer [Fintype α] (β : α → (σ → ℝ) → ℝ)
    (π : PriorDataAlgorithm (Source (α × σ)) α) : Prop :=
  ∀ (n : ℕ) (x : Source (α × σ) × (Fin n → α × ℝ)),
    (n < Fintype.card α → π.policy n x {a | onlineCount a x.2 = 0} = 1) ∧
    (Fintype.card α ≤ n → π.policy n x {a | ∀ b, robustIndex β n x b ≤ robustIndex β n x a} = 1)

/-- Exclusion: Robust-Transfer never pulls an arm twice in the first `K` rounds. -/
lemma IsRobustTransfer.policy_eq_zero [Fintype α] [MeasurableSingletonClass α]
    {π : PriorDataAlgorithm (Source (α × σ)) α} (h : IsRobustTransfer β π) {n : ℕ}
    (hn : n < Fintype.card α) {x : Source (α × σ) × (Fin n → α × ℝ)} {a : α}
    (ha : onlineCount a x.2 ≠ 0) : π.policy n x {a} = 0 := by
  have := π.isMarkovKernel_policy n
  have h1 := (prob_compl_eq_zero_iff (Set.toFinite _).measurableSet).2 ((h n x).1 hn)
  exact measure_mono_null (Set.singleton_subset_iff.2 ha) h1

/-- **Robust-Transfer-T** [INC-P021, def:robust-T]: for each horizon `T`, the learner `π T` is
Robust-Transfer with `log t` replaced by `log T` in the index. It knows the horizon, so it is a
sequence. -/
def IsRobustTransferT [Fintype α] (β : α → (σ → ℝ) → ℝ)
    (π : ℕ → PriorDataAlgorithm (Source (α × σ)) α) : Prop :=
  ∀ (T n : ℕ) (x : Source (α × σ) × (Fin n → α × ℝ)),
    (n < Fintype.card α → (π T).policy n x {a | onlineCount a x.2 = 0} = 1) ∧
    (Fintype.card α ≤ n → (π T).policy n x
      {a | ∀ b, robustIndexAt β (Real.log T) x b ≤ robustIndexAt β (Real.log T) x a} = 1)

open Classical in
/-- For measurable indices `V`, there is a learner that pulls each arm once, then an arm of largest
index. Here the first pulls and the ties are uniform. -/
lemma exists_policy_of_index [Fintype α] [Nonempty α] [MeasurableSingletonClass α]
    {𝒵 : Type*} [MeasurableSpace 𝒵] {V : (n : ℕ) → 𝒵 × (Fin n → α × ℝ) → α → ℝ}
    (hV : ∀ n a, Measurable fun x ↦ V n x a) :
    ∃ π : PriorDataAlgorithm 𝒵 α, ∀ (n : ℕ) (x : 𝒵 × (Fin n → α × ℝ)),
      (n < Fintype.card α → π.policy n x {a | onlineCount a x.2 = 0} = 1) ∧
      (Fintype.card α ≤ n → π.policy n x {a | ∀ b, V n x b ≤ V n x a} = 1) := by
  -- the arms not pulled yet, then the indices, as the values to maximise
  let W : (n : ℕ) → 𝒵 × (Fin n → α × ℝ) → α → EReal := fun n x a ↦
    if n < Fintype.card α then if onlineCount a x.2 = 0 then 1 else 0
    else ((V n x a : ℝ) : EReal)
  have hW : ∀ n, Measurable (W n) := fun n ↦ measurable_pi_iff.2 fun a ↦ by
    by_cases hn : n < Fintype.card α
    · simp only [W, ite_eq_left hn]
      exact Measurable.ite (((measurable_onlineCount a).comp measurable_snd)
        (measurableSet_singleton 0)) measurable_const measurable_const
    · simp only [W, ite_eq_right hn]
      exact (hV n a).coe_real_ereal
  have hone : ∀ n x {S : Set α}, {k | ∀ j, W n x j ≤ W n x k} ⊆ S →
      indexPolicyMeasure (Fintype.card α) (W n x) S = 1 := fun n x S hS ↦ by
    rw [indexPolicyMeasure, dite_eq_right (lt_irrefl _)]
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (W n x) Finset.univ_nonempty
    exact uniformOn_eq_one_of (Set.toFinite _) ⟨k, fun j ↦ hk j (Finset.mem_univ j)⟩ hS
  refine ⟨{ policy := fun n ↦ ⟨fun x ↦ indexPolicyMeasure (Fintype.card α) (W n x),
              (measurable_indexPolicyMeasure _).comp (hW n)⟩
            isMarkovKernel_policy := fun n ↦
              ⟨fun _ ↦ isProbabilityMeasure_indexPolicyMeasure _ _⟩ },
    fun n x ↦ ⟨fun hn ↦ hone n x fun k hk ↦ ?_, fun hn ↦ hone n x fun k hk ↦ ?_⟩⟩
  · -- some arm is not pulled yet
    obtain ⟨j, hj⟩ : ∃ j, onlineCount j x.2 = 0 := by
      by_contra! h
      have h1 : Fintype.card α ≤ ∑ j, onlineCount j x.2 := by
        simpa using Finset.card_nsmul_le_sum Finset.univ (fun j ↦ onlineCount j x.2) 1
          fun j _ ↦ Nat.one_le_iff_ne_zero.2 (h j)
      rw [P002.sum_onlineCount] at h1
      omega
    by_contra hk0
    have := hk j
    simp only [W, ite_eq_left hn, ite_eq_left hj,
      ite_eq_right (show ¬ onlineCount k x.2 = 0 from hk0)] at this
    exact absurd this (by norm_num)
  · intro b
    simpa only [W, ite_eq_right hn.not_gt, EReal.coe_le_coe_iff] using hk b

/-- Witness: for every profile, Robust-Transfer exists. -/
lemma exists_isRobustTransfer [Fintype α] [Nonempty α] [MeasurableSingletonClass α]
    (hβ : IsRobustnessProfile β) :
    ∃ π : PriorDataAlgorithm (Source (α × σ)) α, IsRobustTransfer β π :=
  exists_policy_of_index (V := fun n x a ↦ robustIndex β n x a) fun n a ↦
    measurable_robustIndex hβ n a

/-- Witness: for every profile, Robust-Transfer-T exists. -/
lemma exists_isRobustTransferT [Fintype α] [Nonempty α] [MeasurableSingletonClass α]
    (hβ : IsRobustnessProfile β) :
    ∃ π : ℕ → PriorDataAlgorithm (Source (α × σ)) α, IsRobustTransferT β π :=
  Classical.skolem.1 fun T : ℕ ↦ exists_policy_of_index
    (V := fun _ x a ↦ robustIndexAt β (Real.log T) x a) fun n a ↦
      measurable_robustIndexAt hβ (Real.log_natCast_nonneg T) n a

end Incognita.TransferBandits
