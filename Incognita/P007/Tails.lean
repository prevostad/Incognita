/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LearnerClasses
public import Incognita.BatchedBandits.Consistency
public import Incognita.StochasticBandits.GravesLai

/-! # P007, `lem:tails`: upper-tailed counts and pseudo-regret

Proofs of two frozen statements of [INC-P007, Lemma `lem:tails`], each with exactly the type of
`Incognita.Statements.P007.<name>`.

**Item (i)**, `upperTailedRegret_of_pullCount`. Pointwise, `R̂_n = ∑_a Δ_a N_a(n)`
(LML's `regret_eq_sum_pullCount_mul_gap`), and the optimal arm contributes `0`; if every one of the
`K - 1` suboptimal arms has `N_a(n) < C log n / Δ_a²`, then
`Δ_a N_a(n) < C log n / Δ_a ≤ C log n / Δ_min` and `R̂_n < (K - 1) C log n / Δ_min`. A union bound
over the `K - 1` suboptimal arms ends the proof.

The hypothesis `0 < f n` (`_hf`) and `0 < C'` (`_hC'`) are not used; the theorem is marked
`nolint unusedArguments`: its signature is fixed by the frozen statement.

**Item (ii)**, `not_hasUpperTailed_const`. Almost surely `Cons^b` pulls `b` at every round
(`BatchedBandits.ae_forall_action_eq_const`), so `N_b(n) = n` and `R̂_n = n Δ_b`; since
`log n = o(n)`, the events `N_b(n) ≥ C log n / Δ_b²` and `R̂_n ≥ C log n / Δ_min` have probability
`1` for every large `n`, and a bound `1 ≤ C̃ / f(n)` for every large `n` makes `f` bounded on
`{2, 3, …}` (`bddAbove_of_eventually_one_le`). The finite means `_hν1` are not used.

**The example `ℬ^α` of item (ii)**, `not_hasUpperTailed_const_bernoulli`: item (ii) on the
Bernoulli instance whose arm `a ≠ b` has mean `1` and every other arm mean `0`
(`gap_bernoulliBandit_ite`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace Incognita.P007

/-- [INC-P007, Lemma `lem:tails`(i)] If `π` has `f`-upper tailed counts on `E` with the constants
`C, C' > 0`, it has `f`-upper tailed pseudo-regret on `E` with the constants `(K - 1) C` and
`(K - 1) C'`. -/
@[nolint unusedArguments]
theorem upperTailedRegret_of_pullCount {α : Type*} [Fintype α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {f : ℕ → ℝ} (_hf : ∀ n, 2 ≤ n → 0 < f n)
    {π : Learning.Algorithm Unit α ℝ} {C C' : ℝ} (hC : 0 < C) (_hC' : 0 < C')
    (h : ∀ ν ∈ E, ∀ [ProbabilityTheory.IsMarkovKernel ν], (∃! a, Bandits.gap ν a = 0) →
      ∀ a, 0 < Bandits.gap ν a → ∀ n : ℕ, 2 ≤ n →
        Learning.trajMeasure π (Learning.Environment.bandit ν)
            {ω | C * Real.log n / Bandits.gap ν a ^ 2 ≤
              (Learning.pullCount Learning.IT.action a n ω : ℝ)} ≤
          ENNReal.ofReal (C' / f n)) :
    ∀ ν ∈ E, ∀ [ProbabilityTheory.IsMarkovKernel ν], (∃! a, Bandits.gap ν a = 0) →
      ∀ n : ℕ, 2 ≤ n →
        Learning.trajMeasure π (Learning.Environment.bandit ν)
            {ω | ((Fintype.card α : ℝ) - 1) * C * Real.log n /
                (⨅ a : {a : α // 0 < Bandits.gap ν a}, Bandits.gap ν a) ≤
              Bandits.regret ν Learning.IT.action n ω} ≤
          ENNReal.ofReal (((Fintype.card α : ℝ) - 1) * C' / f n) := by
  intro ν hνE _ huniq n hn
  obtain ⟨a₀, ha₀, hu⟩ := huniq
  have hpos : ∀ a, a ≠ a₀ → 0 < Bandits.gap ν a := fun a ha ↦
    lt_of_le_of_ne Bandits.gap_nonneg fun h0 ↦ ha (hu a h0.symm)
  set Δ := ⨅ a : {a : α // 0 < Bandits.gap ν a}, Bandits.gap ν a with hΔ
  obtain ⟨c, hc⟩ := exists_ne a₀
  have : Nonempty {a : α // 0 < Bandits.gap ν a} := ⟨⟨c, hpos c hc⟩⟩
  have hΔle : ∀ a (ha : 0 < Bandits.gap ν a), Δ ≤ Bandits.gap ν a := fun a ha ↦
    ciInf_le (Set.finite_range _).bddBelow (⟨a, ha⟩ : {a : α // 0 < Bandits.gap ν a})
  have hΔpos : 0 < Δ := by
    obtain ⟨⟨a, ha⟩, hae⟩ :=
      exists_eq_ciInf_of_finite (f := fun a : {a : α // 0 < Bandits.gap ν a} ↦ Bandits.gap ν a)
    rw [hΔ, ← hae]
    exact ha
  have hlog : 0 ≤ C * Real.log n := mul_nonneg hC.le (Real.log_nonneg (by exact_mod_cast
    (by omega : 1 ≤ n)))
  have hcard : ((univ.erase a₀).card : ℝ) = (Fintype.card α : ℝ) - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hsub : {ω : ℕ → Learning.Round Unit α ℝ | ((Fintype.card α : ℝ) - 1) * C * Real.log n / Δ ≤
      Bandits.regret ν Learning.IT.action n ω} ⊆ ⋃ a ∈ univ.erase a₀,
        {ω : ℕ → Learning.Round Unit α ℝ | C * Real.log n / Bandits.gap ν a ^ 2 ≤
          (Learning.pullCount Learning.IT.action a n ω : ℝ)} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, not_exists, not_and, not_le,
      mem_erase, mem_univ, and_true] at hcon
    simp only [Set.mem_ofPred_eq] at hω
    rw [Bandits.regret_eq_sum_pullCount_mul_gap,
      ← sum_erase univ (a := a₀) (by rw [ha₀, mul_zero])] at hω
    have hlt : ∑ a ∈ univ.erase a₀,
        (Learning.pullCount Learning.IT.action a n ω : ℝ) * Bandits.gap ν a <
        ∑ _a ∈ univ.erase a₀, C * Real.log n / Δ := by
      refine sum_lt_sum_of_nonempty ⟨c, mem_erase.2 ⟨hc, mem_univ _⟩⟩ fun a ha ↦ ?_
      have hg := hpos a (mem_erase.1 ha).1
      have h1 := hcon a (mem_erase.1 ha).1
      calc (Learning.pullCount Learning.IT.action a n ω : ℝ) * Bandits.gap ν a
          < C * Real.log n / Bandits.gap ν a ^ 2 * Bandits.gap ν a :=
            mul_lt_mul_of_pos_right h1 hg
        _ = C * Real.log n / Bandits.gap ν a := by field_simp
        _ ≤ C * Real.log n / Δ := div_le_div_of_nonneg_left hlog hΔpos (hΔle a hg)
    rw [sum_const, nsmul_eq_mul, hcard, ← mul_div_assoc, ← mul_assoc] at hlt
    exact absurd hω (not_le.2 hlt)
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ∑ a ∈ univ.erase a₀, Learning.trajMeasure π (Learning.Environment.bandit ν)
          {ω | C * Real.log n / Bandits.gap ν a ^ 2 ≤
            (Learning.pullCount Learning.IT.action a n ω : ℝ)} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ univ.erase a₀, ENNReal.ofReal (C' / f n) := sum_le_sum fun a ha ↦
          h ν hνE ⟨a₀, ha₀, hu⟩ a (hpos a (mem_erase.1 ha).1) n hn
    _ = ENNReal.ofReal (((Fintype.card α : ℝ) - 1) * C' / f n) := by
          rw [sum_const, nsmul_eq_mul, mul_div_assoc, ENNReal.ofReal_mul (by
            rw [← hcard]; positivity), ← hcard, ENNReal.ofReal_natCast]

/-- For every real `A` and every `g > 0`, eventually `A log n ≤ g n` on the integers
(`log n = o(n)`, Mathlib's `Real.isLittleO_log_id_atTop`). -/
lemma eventually_mul_log_le (A : ℝ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ n : ℕ in Filter.atTop, A * Real.log n ≤ g * n := by
  have hc : 0 < g / (|A| + 1) := div_pos hg (by positivity)
  filter_upwards [(Real.isLittleO_log_id_atTop.comp_tendsto
    tendsto_natCast_atTop_atTop).bound hc] with n hn
  simp only [Function.comp_apply, id, Real.norm_eq_abs, Nat.abs_cast] at hn
  have hAc : |A| * (g / (|A| + 1)) ≤ g := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg A]
  calc A * Real.log n ≤ |A * Real.log n| := le_abs_self _
    _ = |A| * |Real.log n| := abs_mul _ _
    _ ≤ |A| * (g / (|A| + 1) * n) := mul_le_mul_of_nonneg_left hn (abs_nonneg _)
    _ = (|A| * (g / (|A| + 1))) * n := by ring
    _ ≤ g * n := mul_le_mul_of_nonneg_right hAc (Nat.cast_nonneg _)

/-- If `f > 0` on `{2, 3, …}` and `1 ≤ C' / f(n)` for every large `n`, then `f` is bounded above on
`{2, 3, …}`. -/
lemma bddAbove_of_eventually_one_le {f : ℕ → ℝ} (hf : ∀ n, 2 ≤ n → 0 < f n) {C' : ℝ}
    (h : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n → 1 ≤ ENNReal.ofReal (C' / f n)) :
    BddAbove (f '' Set.Ici 2) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine (((Set.finite_Iio N).image f).bddAbove.union (⟨C', ?_⟩ : BddAbove
    (f '' (Set.Ici N ∩ Set.Ici 2)))).mono ?_
  · rintro _ ⟨n, ⟨hnN, hn2⟩, rfl⟩
    have h1 := ENNReal.one_le_ofReal.1 (hN n hnN hn2)
    rwa [le_div_iff₀ (hf n hn2), one_mul] at h1
  · rintro _ ⟨n, hn, rfl⟩
    by_cases hnN : n < N
    · exact Or.inl ⟨n, hnN, rfl⟩
    · exact Or.inr ⟨n, ⟨not_lt.1 hnN, hn⟩, rfl⟩

/-- [INC-P007, Lemma `lem:tails`(ii)] Let `f` be positive on `{2, 3, …}` and unbounded there, and
`E` a class that contains an instance `ν` with a unique optimal arm in which `b` is suboptimal.
Then the learner `Cons^b` that always pulls `b` has neither `f`-upper tailed counts nor `f`-upper
tailed pseudo-regret on `E`. The finite means `_hν1` are not used. -/
@[nolint unusedArguments]
theorem not_hasUpperTailed_const {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {f : ℕ → ℝ} (hf : ∀ n, 2 ≤ n → 0 < f n) (hfu : ¬ BddAbove (f '' Set.Ici 2))
    {E : Set (ProbabilityTheory.Kernel α ℝ)} {ν : ProbabilityTheory.Kernel α ℝ}
    [ProbabilityTheory.IsMarkovKernel ν] (hνE : ν ∈ E)
    (_hν1 : ∀ a, MeasureTheory.Integrable id (ν a)) (huniq : ∃! a, Bandits.gap ν a = 0) {b : α}
    (hb : 0 < Bandits.gap ν b) :
    ¬ Incognita.StochasticBandits.HasUpperTailedPullCount f
        (Learning.Algorithm.const (MeasureTheory.Measure.dirac b)) E ∧
      ¬ Incognita.StochasticBandits.HasUpperTailedRegret f
        (Learning.Algorithm.const (MeasureTheory.Measure.dirac b)) E := by
  have hae := BatchedBandits.ae_forall_action_eq_const b ν
  constructor
  · rintro ⟨C, -, C', -, H⟩
    refine hfu (bddAbove_of_eventually_one_le hf (C' := C') ?_)
    filter_upwards [eventually_mul_log_le (C / Bandits.gap ν b ^ 2) one_pos] with n hn h2
    refine le_trans ?_ (H ν hνE huniq b hb n h2)
    rw [← measure_univ (μ := Learning.trajMeasure
      (Learning.Algorithm.const (MeasureTheory.Measure.dirac b)) (Learning.Environment.bandit ν))]
    refine measure_mono_ae ?_
    filter_upwards [hae] with ω hω _
    have hN : Learning.pullCount Learning.IT.action b n ω = n := by
      simp [Learning.pullCount, hω]
    change C * Real.log n / Bandits.gap ν b ^ 2 ≤
      (Learning.pullCount Learning.IT.action b n ω : ℝ)
    rw [hN]
    calc C * Real.log n / Bandits.gap ν b ^ 2 = C / Bandits.gap ν b ^ 2 * Real.log n := by ring
      _ ≤ 1 * (n : ℝ) := hn
      _ = (n : ℝ) := one_mul _
  · rintro ⟨C, -, C', -, H⟩
    refine hfu (bddAbove_of_eventually_one_le hf (C' := C') ?_)
    filter_upwards [eventually_mul_log_le
      (C / ⨅ a : {a : α // 0 < Bandits.gap ν a}, Bandits.gap ν a) hb] with n hn h2
    refine le_trans ?_ (H ν hνE huniq n h2)
    rw [← measure_univ (μ := Learning.trajMeasure
      (Learning.Algorithm.const (MeasureTheory.Measure.dirac b)) (Learning.Environment.bandit ν))]
    refine measure_mono_ae ?_
    filter_upwards [hae] with ω hω _
    have hR : Bandits.regret ν Learning.IT.action n ω = Bandits.gap ν b * n := by
      simp [Bandits.regret_eq_sum_gap, hω, mul_comm]
    change C * Real.log n / (⨅ a : {a : α // 0 < Bandits.gap ν a}, Bandits.gap ν a) ≤
      Bandits.regret ν Learning.IT.action n ω
    rw [hR, mul_div_right_comm]
    exact hn

/-- The Bernoulli instance with mean `1` at the arm `a` and `0` elsewhere has gap `0` at `a` and
`1` at every other arm. -/
lemma gap_bernoulliBandit_ite {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (a c : α) :
    Bandits.gap (LMLExplore.Bandits.bernoulliBandit
      fun x : α ↦ if x = a then (1 : unitInterval) else 0) c = if c = a then 0 else 1 := by
  have : Nonempty α := ⟨a⟩
  have hsup : (⨆ i, (LMLExplore.Bandits.bernoulliBandit
      (fun x : α ↦ if x = a then (1 : unitInterval) else 0) i)[id]) = 1 := by
    simp_rw [LMLExplore.Bandits.integral_id_bernoulliBandit]
    apply le_antisymm
    · exact ciSup_le fun i ↦ by split_ifs <;> simp
    · exact le_trans (by simp) (le_ciSup (Set.finite_range _).bddAbove a)
  rw [Bandits.gap, hsup, LMLExplore.Bandits.integral_id_bernoulliBandit]
  split_ifs <;> simp

/-- [INC-P007, Lemma `lem:tails`(ii), the example "for example `ℬ^α`"] For `f` positive and
unbounded on `{2, 3, …}`, the learner `Cons^b` has neither `f`-upper tailed counts nor `f`-upper
tailed pseudo-regret on the class `ℬ^α` of Bernoulli instances: item (ii) on the instance with mean
`1` at an arm `a ≠ b` and `0` elsewhere. -/
theorem not_hasUpperTailed_const_bernoulli {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {f : ℕ → ℝ} (hf : ∀ n, 2 ≤ n → 0 < f n) (hfu : ¬ BddAbove (f '' Set.Ici 2)) (b : α) :
    ¬ Incognita.StochasticBandits.HasUpperTailedPullCount f
        (Learning.Algorithm.const (MeasureTheory.Measure.dirac b))
        (Incognita.StochasticBandits.productClass fun _ : α ↦
          Set.range fun p : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) ∧
      ¬ Incognita.StochasticBandits.HasUpperTailedRegret f
        (Learning.Algorithm.const (MeasureTheory.Measure.dirac b))
        (Incognita.StochasticBandits.productClass fun _ : α ↦
          Set.range fun p : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) := by
  obtain ⟨a, hab⟩ := exists_ne b
  have hg := gap_bernoulliBandit_ite (α := α) a
  refine not_hasUpperTailed_const hf hfu
    (ν := LMLExplore.Bandits.bernoulliBandit fun x : α ↦ if x = a then (1 : unitInterval) else 0)
    (fun c ↦ ⟨_, (LMLExplore.Bandits.bernoulliBandit_apply _ c).symm⟩)
    (fun c ↦ LMLExplore.Bandits.integrable_id_bernoulliBandit _ c)
    ⟨a, by simp [hg], fun c hc ↦ ?_⟩ (by simp [hg, Ne.symm hab])
  have hc' : (if c = a then (0 : ℝ) else 1) = 0 := (hg c).symm.trans hc
  split_ifs at hc' with h
  · exact h
  · exact absurd hc' one_ne_zero

end Incognita.P007
