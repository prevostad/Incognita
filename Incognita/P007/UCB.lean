/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.GravesLai
public import Incognita.StochasticBandits.UCB
public import LeanMachineLearning.Online.Bandit.Concentration
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # P007, `prop:ucb` and `prop:ucb-tails`: the analysis of `UCB` on laws on `[0, 1]`

Proofs of the five frozen statements of [INC-P007, Propositions `prop:ucb` and `prop:ucb-tails`],
each with exactly the type of `Incognita.Statements.P007.<name>`, for the learner `UCB` with a
Hoeffding bonus and any tie rule (`IsHoeffdingUCB`), on the instances whose laws are on `[0, 1]`:

* `ucb_pullCount_le`: `E[N_a(T)] ≤ 8 log T / Δ_a² + 2 / Δ_a² + 5 / 4` for `T ≥ 1`;
* `ucb_isUniformlySuperFastConvergent`: `E[N_a(T)] ≤ 13 log T / Δ_a²` for `T ≥ 2`;
* `ucb_isConsistent`, `ucb_isUniformlyFastConvergent`: on `𝒫[0, 1]^α` and on `ℬ^α`;
* `ucb_tail_pullCount`: `P(N_a(T) ≥ 10 log T / Δ_a²) ≤ 1 / (log T)²` for `T ≥ 2`.

The proofs follow the paper's Appendix (`sec:proof-ucb`, `sec:proof-ucb-tails`), with the
lemmas `lem:ucb-basic` (`ae_hoeffdingIndex_le_action`, `prob_underestimate_le`), `lem:ucb-decomp`
(`pullCount_le_add_sum_indicator`) and `lem:ucb-terms` (`prob_underestimate_le`,
`prob_exists_pullCount_eq_and_le_sumRewards_sub_le`, `sum_Ico_div_pow_four_le`, `sum_Ico_exp_le`).
The paper's enlarged run of `lem:stack` (rewards by count) is not built: Hoeffding's inequality at
a fixed count is LML's `prob_exists_pullCount_eq_and_sumRewards_mem_le` (the probability that at
some round the arm has `s` samples whose sum lies in a set is at most the probability that `s`
i.i.d. rewards do), with LMLExplore's Hoeffding lemma (a law on `[0, 1]` is `1/4`-sub-Gaussian).
The underestimation of an optimal arm at round `t` is LML's union bound over its counts
`prob_exists_empMean_sub_le_neg_sqrt_le`, which gives `t (t + 1)⁻⁴` (the paper's `(t + 1)⁻³`
is the bound `t ≤ t + 1`); the sums are bounded by telescoping:
`∑_{t ≥ s} t / (t + 1)⁴ ≤ 1 / (2 s (s + 1))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Learning Bandits Incognita.StochasticBandits

open scoped ENNReal NNReal

namespace Incognita.P007

section Lemmas

variable {α : Type*} [DecidableEq α] [MeasurableSpace α]

section Run

variable {Ω : Type*} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω} {b : α}

omit [MeasurableSpace α] in
/-- Along a run, the index of an arm already pulled is its empirical mean plus
`√(2 log (n + 1) / N_b(n))`. -/
lemma hoeffdingIndex_history_of_ne_zero (hb : pullCount A b n ω ≠ 0) :
    hoeffdingIndex n (history O A R n ω) b =
      ((empMean A R b n ω + √(2 * Real.log (n + 1) / pullCount A b n ω) : ℝ) : EReal) := by
  rw [pullCount_eq_pullCount' (O := O) (R' := R)] at hb
  simp only [hoeffdingIndex, hb, ↓reduceIte, empMean_eq_empMean' (O := O),
    pullCount_eq_pullCount' (O := O) (R' := R)]

omit [MeasurableSpace α] in
/-- Along a run, an arm never pulled has the index `⊤`. -/
lemma hoeffdingIndex_history_of_eq_zero (hb : pullCount A b n ω = 0) :
    hoeffdingIndex n (history O A R n ω) b = ⊤ := by
  rw [pullCount_eq_pullCount' (O := O) (R' := R)] at hb
  exact hoeffdingIndex_eq_top_iff.mpr hb

end Run

/-- [INC-P007, Lemma `lem:ucb-basic`(a)] Along almost every run of `UCB`, the arm pulled at every
round has maximal index. -/
lemma ae_hoeffdingIndex_le_action [Countable α] [MeasurableSingletonClass α]
    {alg : Algorithm Unit α ℝ} (halg : IsHoeffdingUCB alg) (env : Environment Unit α ℝ) :
    ∀ᵐ ω ∂(trajMeasure alg env), ∀ n b,
      hoeffdingIndex n (history IT.obs IT.action IT.feedback n ω) b ≤
        hoeffdingIndex n (history IT.obs IT.action IT.feedback n ω) (IT.action n ω) := by
  rw [ae_all_iff]
  intro n
  have h := (IT.isAlgEnvSeq_trajMeasure alg env).hasCondDistrib_action n
  let S : Hist Unit α ℝ n × Unit → Set α :=
    fun x ↦ {a | ∀ b, hoeffdingIndex n x.1 b ≤ hoeffdingIndex n x.1 a}
  let G : Set ((Hist Unit α ℝ n × Unit) × α) := ⋃ a, {x | a ∈ S x} ×ˢ {a}
  have hG : MeasurableSet G := by
    refine MeasurableSet.iUnion fun a ↦ MeasurableSet.prod ?_ (measurableSet_singleton a)
    have : {x | a ∈ S x} = ⋂ b, {x : Hist Unit α ℝ n × Unit |
        hoeffdingIndex n x.1 b ≤ hoeffdingIndex n x.1 a} := by
      ext x; simp [S]
    rw [this]
    refine MeasurableSet.iInter fun b ↦
      measurableSet_le (f := fun x : Hist Unit α ℝ n × Unit ↦ hoeffdingIndex n x.1 b)
        (g := fun x : Hist Unit α ℝ n × Unit ↦ hoeffdingIndex n x.1 a) ?_ ?_ <;>
      exact ((measurable_pi_apply _).comp (measurable_hoeffdingIndex n)).comp measurable_fst
  have h_ae : ∀ᵐ q ∂((trajMeasure alg env).map
      (fun ω ↦ (history IT.obs IT.action IT.feedback n ω, IT.obs n ω)) ⊗ₘ alg.policy n),
      q ∈ G := by
    refine Measure.ae_compProd_of_ae_ae hG (.of_forall fun x ↦ ?_)
    have h1 : ∀ᵐ y ∂(alg.policy n x), y ∈ S x := by
      rw [ae_iff_measure_eq (MeasurableSet.of_discrete).nullMeasurableSet, measure_univ]
      exact halg n x
    filter_upwards [h1] with y hy
    exact Set.mem_iUnion.mpr ⟨y, ⟨hy, rfl⟩⟩
  rw [← h.map_eq] at h_ae
  filter_upwards [ae_of_ae_map h.aemeasurable h_ae] with ω hω b
  obtain ⟨a, ha, rfl⟩ : ∃ a, a ∈ S (history IT.obs IT.action IT.feedback n ω, IT.obs n ω) ∧
      a = IT.action n ω := by
    obtain ⟨a, ha1, ha2⟩ := Set.mem_iUnion.mp hω
    exact ⟨a, ha1, (Set.mem_singleton_iff.mp ha2).symm⟩
  exact ha b

/-! ### Concentration -/

section Concentration

variable [Countable α] [MeasurableSingletonClass α] [Nonempty α]
  {alg : Algorithm Unit α ℝ} {ν : Kernel α ℝ} [IsMarkovKernel ν]

/-- Hoeffding's inequality at a fixed count [INC-P007, (`eq:hoeffding`)]: for a law `ν_a` on
`[0, 1]`, the probability that, at some round at which `a` has been pulled `s` times, the sum of
its rewards exceeds `s m_a + y` is at most `e^(-2y²/s)`. -/
lemma prob_exists_pullCount_eq_and_le_sumRewards_sub_le {a : α}
    (hνa : ν a ∈ BatchedBandits.unitLaws) (s : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    trajMeasure alg (Environment.bandit ν) {ω | ∃ n, pullCount IT.action a n ω = s ∧
        y ≤ sumRewards IT.action IT.feedback a n ω - s * (ν a)[id]} ≤
      ENNReal.ofReal (Real.exp (-2 * y ^ 2 / s)) := by
  have hsub : HasSubgaussianMGF (fun x ↦ x - (ν a)[id]) (1 / 4) (ν a) :=
    LMLExplore.hasSubgaussianMGF_of_mem_Icc_zero_one aemeasurable_id hνa.2
  refine (prob_exists_pullCount_eq_and_sumRewards_mem_le (IT.isAlgEnvSeq_trajMeasure alg _) a s
    (B := {x | y ≤ x - s * (ν a)[id]}) (measurableSet_le measurable_const (by fun_prop))).trans ?_
  refine le_of_eq_of_le ?_
    ((StreamMeasure.prob_sum_range_sub_ge_le_of_hasSubgaussianMGF hsub hy s).trans_eq ?_)
  · congr 1
    ext ω
    simp [Finset.sum_sub_distrib]
  · congr 2
    push_cast
    ring

/-- [INC-P007, Lemma `lem:ucb-basic`(b)] For a law `ν_b` on `[0, 1]`, the probability that the arm
`b` has been pulled before the round `t` and that its index at round `t` is at most its mean is at
most `t / (t + 1)⁴`. -/
lemma prob_underestimate_le {b : α} (hνb : ν b ∈ BatchedBandits.unitLaws) (t : ℕ) :
    trajMeasure alg (Environment.bandit ν) {ω | pullCount IT.action b t ω ≠ 0 ∧
        empMean IT.action IT.feedback b t ω +
          √(2 * Real.log (t + 1) / pullCount IT.action b t ω) ≤ (ν b)[id]} ≤
      ENNReal.ofReal (t / (t + 1) ^ 4) := by
  have hsub : HasSubgaussianMGF (fun x ↦ x - (ν b)[id]) (1 / 4) (ν b) :=
    LMLExplore.hasSubgaussianMGF_of_mem_Icc_zero_one aemeasurable_id hνb.2
  have h := prob_exists_empMean_sub_le_neg_sqrt_le (IT.isAlgEnvSeq_trajMeasure alg _) hsub
    (by norm_num) (4 * Real.log (t + 1)) (t + 1)
  refine (measure_mono ?_).trans (h.trans_eq ?_)
  · rintro ω ⟨h0, hle⟩
    refine ⟨t, t.lt_add_one, h0, ?_⟩
    have : 2 * ((1 / 4 : ℝ≥0) : ℝ) * (4 * Real.log (t + 1)) / pullCount IT.action b t ω =
        2 * Real.log (t + 1) / pullCount IT.action b t ω := by
      push_cast
      ring
    rw [this]
    linarith
  · congr 1
    have ht : (0 : ℝ) < t + 1 := by positivity
    rw [show 4 * Real.log (t + 1) = Real.log ((t + 1) ^ 4) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_neg, Real.exp_log (by positivity)]
    push_cast
    field_simp
    ring

end Concentration

/-! ### Sums -/

/-- For `1 ≤ t`, `t / (t + 1)⁴ ≤ 1 / (2 t (t + 1)) - 1 / (2 (t + 1) (t + 2))`. -/
lemma div_pow_four_le_sub {t : ℝ} (ht : 1 ≤ t) :
    t / (t + 1) ^ 4 ≤ 1 / (2 * t * (t + 1)) - 1 / (2 * (t + 1) * (t + 2)) := by
  have h0 : 0 < t := by linarith
  rw [show 1 / (2 * t * (t + 1)) - 1 / (2 * (t + 1) * (t + 2)) = 1 / (t * (t + 1) * (t + 2)) by
    field_simp
    ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg t, mul_pos h0 h0]

/-- The sum `∑_{t ∈ [s, n)} t / (t + 1)⁴ ≤ 1 / (2 s (s + 1))` for `s ≥ 1`. -/
lemma sum_Ico_div_pow_four_le {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    ∑ t ∈ Ico s n, (t : ℝ) / (t + 1) ^ 4 ≤ 1 / (2 * (s : ℝ) * (s + 1)) := by
  have key : ∀ k : ℕ, ∑ t ∈ Ico s (s + k), (t : ℝ) / (t + 1) ^ 4 ≤
      1 / (2 * (s : ℝ) * (s + 1)) - 1 / (2 * ((s + k : ℕ) : ℝ) * ((s + k : ℕ) + 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
      have h := div_pow_four_le_sub (t := ((s + k : ℕ) : ℝ)) (by exact_mod_cast (by omega))
      push_cast at h ih ⊢
      have e : (s : ℝ) + k + 1 + 1 = s + k + 2 := by ring
      rw [e]
      linarith
  rcases le_or_gt n s with h | h
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
    positivity
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le
    refine (key k).trans ?_
    have : 0 ≤ 1 / (2 * ((s + k : ℕ) : ℝ) * ((s + k : ℕ) + 1)) := by positivity
    linarith

/-- The sum `∑_{s ∈ [u, n)} e^(-s Δ²/2) ≤ 2 / Δ²` for `u ≥ 1` and `Δ > 0`. -/
lemma sum_Ico_exp_le {Δ : ℝ} (hΔ : 0 < Δ) {u : ℕ} (hu : 1 ≤ u) (n : ℕ) :
    ∑ s ∈ Ico u n, Real.exp (-2 * (s * Δ / 2) ^ 2 / s) ≤ 2 / Δ ^ 2 := by
  set q := Real.exp (-(Δ ^ 2 / 2)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by have := sq_pos_of_pos hΔ; linarith)
  have hterm : ∀ s ∈ Ico u n, Real.exp (-2 * (s * Δ / 2) ^ 2 / s) = q ^ s := by
    intro s hs
    have hs0 : (s : ℝ) ≠ 0 := by
      have := (Finset.mem_Ico.mp hs).1
      exact_mod_cast (by omega : s ≠ 0)
    rw [hq, ← Real.exp_natCast_mul]
    congr 1
    field_simp
  rw [Finset.sum_congr rfl hterm]
  refine (geom_sum_Ico_le_of_lt_one hq0 hq1).trans ?_
  have hqu : q ^ u ≤ q := pow_le_of_le_one hq0 hq1.le (by omega)
  have hexp : Δ ^ 2 / 2 + 1 ≤ Real.exp (Δ ^ 2 / 2) := Real.add_one_le_exp _
  have hqe : q * Real.exp (Δ ^ 2 / 2) = 1 := by rw [hq, ← Real.exp_add]; simp
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith [sq_nonneg Δ]

/-! ### The pulls of `a` and the underestimation of an optimal arm -/

section Deterministic

variable {Ω : Type*} {O : ℕ → Ω → Unit} {A : ℕ → Ω → α} {R : ℕ → Ω → ℝ} {ω : Ω}

omit [MeasurableSpace α] in
/-- [INC-P007, proof of Lemma `lem:ucb-decomp`, second sum] Along a run in which the pulled arm
always has maximal index, if `a` is pulled at a round `t < T` at which it has `s ≥ 1` samples,
`8 log T ≤ s Δ²` with `Δ = m⋆ - m_a ≥ 0`, and the arm `a⋆` is not underestimated at round `t`, then
the sum of the `s` rewards of `a` exceeds `s m_a` by more than `s Δ / 2`. -/
lemma lt_sumRewards_sub_of_not_underestimate
    (hω : ∀ n b, hoeffdingIndex n (history O A R n ω) b ≤
      hoeffdingIndex n (history O A R n ω) (A n ω))
    {a aStar : α} {mStar m : ℝ} (hm : m ≤ mStar) {T t s : ℕ} (ht : t < T) (hA : A t ω = a)
    (hs : pullCount A a t ω = s) (hs0 : s ≠ 0)
    (hsT : 8 * Real.log T ≤ s * (mStar - m) ^ 2)
    (hE : ¬ (pullCount A aStar t ω ≠ 0 ∧
      empMean A R aStar t ω + √(2 * Real.log (t + 1) / pullCount A aStar t ω) ≤ mStar)) :
    s * (mStar - m) / 2 < sumRewards A R a t ω - s * m := by
  have hle := hω t aStar
  rw [hA, hoeffdingIndex_history_of_ne_zero (b := a) (by omega)] at hle
  have hStar : pullCount A aStar t ω ≠ 0 := by
    intro h0
    rw [hoeffdingIndex_history_of_eq_zero h0] at hle
    exact EReal.coe_ne_top _ (top_le_iff.mp hle)
  rw [hoeffdingIndex_history_of_ne_zero hStar, EReal.coe_le_coe_iff, hs] at hle
  have hlt : mStar < empMean A R aStar t ω +
      √(2 * Real.log (t + 1) / pullCount A aStar t ω) := by
    by_contra h
    exact hE ⟨hStar, not_lt.mp h⟩
  have hs' : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs0
  have hlog : Real.log (t + 1) ≤ Real.log T :=
    Real.log_le_log (by positivity) (by exact_mod_cast ht)
  have hsqrt : √(2 * Real.log (t + 1) / s) ≤ (mStar - m) / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    rw [div_le_iff₀ hs']
    nlinarith
  have hmean : empMean A R a t ω = sumRewards A R a t ω / s := by rw [empMean, hs]
  have h1 : mStar - (mStar - m) / 2 < sumRewards A R a t ω / s := by
    rw [← hmean]; linarith
  rw [lt_div_iff₀ hs'] at h1
  linarith

omit [MeasurableSpace α] in
/-- The non-strict form of `lt_sumRewards_sub_of_not_underestimate`. -/
lemma le_sumRewards_sub_of_not_underestimate
    (hω : ∀ n b, hoeffdingIndex n (history O A R n ω) b ≤
      hoeffdingIndex n (history O A R n ω) (A n ω))
    {a aStar : α} {mStar m : ℝ} (hm : m ≤ mStar) {T t s : ℕ} (ht : t < T) (hA : A t ω = a)
    (hs : pullCount A a t ω = s) (hs0 : s ≠ 0)
    (hsT : 8 * Real.log T ≤ s * (mStar - m) ^ 2)
    (hE : ¬ (pullCount A aStar t ω ≠ 0 ∧
      empMean A R aStar t ω + √(2 * Real.log (t + 1) / pullCount A aStar t ω) ≤ mStar)) :
    s * (mStar - m) / 2 ≤ sumRewards A R a t ω - s * m :=
  (lt_sumRewards_sub_of_not_underestimate hω hm ht hA hs hs0 hsT hE).le

omit [MeasurableSpace α] in
/-- The map `t ↦ N_a(t)` is injective on the rounds at which `a` is pulled. -/
lemma injOn_pullCount (a : α) (T : ℕ) :
    Set.InjOn (fun t ↦ pullCount A a t ω) ((range T).filter fun t ↦ A t ω = a) := by
  have key : ∀ t₁ t₂, A t₁ ω = a → t₁ < t₂ → pullCount A a t₁ ω < pullCount A a t₂ ω := by
    intro t₁ t₂ h₁ h₁₂
    have h := pullCount_action_eq_pullCount_add_one (A := A) t₁ ω
    rw [h₁] at h
    have := pullCount_mono (A := A) a (show t₁ + 1 ≤ t₂ by omega) ω
    omega
  intro t₁ h₁ t₂ h₂ heq
  simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at h₁ h₂
  rcases lt_trichotomy t₁ t₂ with h | h | h
  · exact absurd heq (key t₁ t₂ h₁.2 h).ne
  · exact h
  · exact absurd heq.symm (key t₂ t₁ h₂.2 h).ne

omit [MeasurableSpace α] in
/-- A sum over the rounds at which `a` is pulled of a function of its count is at most the sum of
the function over `[0, T)`. -/
lemma sum_filter_action_le (a : α) (T : ℕ) {f : ℕ → ℝ} (hf : ∀ s, 0 ≤ f s) :
    ∑ t ∈ (range T).filter (fun t ↦ A t ω = a), f (pullCount A a t ω) ≤ ∑ s ∈ range T, f s := by
  rw [← Finset.sum_image (injOn_pullCount a T)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ ↦ hf s
  intro s hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  simp only [mem_filter, mem_range] at ht
  exact mem_range.mpr ((pullCount_le a t ω).trans_lt ht.1)

omit [MeasurableSpace α] in
/-- If `a` has more than `s` pulls before `T`, then it is pulled at some round `t < T` at which it
has exactly `s` pulls. -/
lemma exists_action_eq_and_pullCount_eq {a : α} {s : ℕ} :
    ∀ {T : ℕ}, s < pullCount A a T ω → ∃ t < T, A t ω = a ∧ pullCount A a t ω = s
  | 0, h => by simp at h
  | T + 1, h => by
    by_cases hT : s < pullCount A a T ω
    · obtain ⟨t, ht, h1, h2⟩ := exists_action_eq_and_pullCount_eq hT
      exact ⟨t, by omega, h1, h2⟩
    · rw [pullCount_add_one] at h
      split_ifs at h with hA
      · exact ⟨T, T.lt_add_one, hA, by omega⟩
      · omega

omit [MeasurableSpace α] in
/-- [INC-P007, Lemma `lem:ucb-decomp`] Along a run in which the pulled arm always has maximal
index, with `Δ = m⋆ - m_a ≥ 0`, `u ≥ 1` and `8 log T ≤ u Δ²`,
`N_a(T) ≤ u + ∑_{t < T} 1(E_t) + ∑_{s ∈ [u, T)} 1(B_s)`, where `E_t` is the event that `a⋆` has
been pulled before `t` and has index at most `m⋆` at round `t`, and `B_s` the event that at some
round at which `a` has `s` samples, their sum exceeds `s m_a + s Δ / 2`. -/
lemma pullCount_le_add_sum_indicator
    (hω : ∀ n b, hoeffdingIndex n (history O A R n ω) b ≤
      hoeffdingIndex n (history O A R n ω) (A n ω))
    {a aStar : α} {mStar m : ℝ} (hm : m ≤ mStar) {T u : ℕ} (hu : 1 ≤ u)
    (huT : 8 * Real.log T ≤ u * (mStar - m) ^ 2) :
    (pullCount A a T ω : ℝ) ≤ u +
      ∑ t ∈ range T, {ω | pullCount A aStar t ω ≠ 0 ∧ empMean A R aStar t ω +
          √(2 * Real.log (t + 1) / pullCount A aStar t ω) ≤ mStar}.indicator 1 ω +
      ∑ s ∈ Ico u T, {ω | ∃ n, pullCount A a n ω = s ∧
          s * (mStar - m) / 2 ≤ sumRewards A R a n ω - s * m}.indicator 1 ω := by
  set E : ℕ → Set Ω := fun t ↦ {ω | pullCount A aStar t ω ≠ 0 ∧ empMean A R aStar t ω +
    √(2 * Real.log (t + 1) / pullCount A aStar t ω) ≤ mStar} with hE
  set B : ℕ → Set Ω := fun s ↦ {ω | ∃ n, pullCount A a n ω = s ∧
    s * (mStar - m) / 2 ≤ sumRewards A R a n ω - s * m} with hB
  set F := (range T).filter fun t ↦ A t ω = a with hF
  have hind : ∀ (S : Set Ω), 0 ≤ S.indicator (1 : Ω → ℝ) ω :=
    fun S ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  let f₁ : ℕ → ℝ := fun s ↦ if s < u then 1 else 0
  let g : ℕ → ℝ := fun s ↦ if u ≤ s then (B s).indicator 1 ω else 0
  have hf₁ : ∀ s, 0 ≤ f₁ s := fun s ↦ by simp only [f₁]; split_ifs <;> norm_num
  have hg : ∀ s, 0 ≤ g s := fun s ↦ by simp only [g]; split_ifs; exacts [hind _, le_rfl]
  have hpt : ∀ t ∈ F, (1 : ℝ) ≤
      f₁ (pullCount A a t ω) + (E t).indicator 1 ω + g (pullCount A a t ω) := by
    intro t ht
    simp only [hF, mem_filter, mem_range] at ht
    by_cases h1 : pullCount A a t ω < u
    · have : f₁ (pullCount A a t ω) = 1 := by simp [f₁, h1]
      linarith [hind (E t), hg (pullCount A a t ω)]
    · by_cases h2 : ω ∈ E t
      · rw [Set.indicator_of_mem h2, Pi.one_apply]
        linarith [hf₁ (pullCount A a t ω), hg (pullCount A a t ω)]
      · have hs : u ≤ pullCount A a t ω := not_lt.mp h1
        have hsT : 8 * Real.log T ≤ (pullCount A a t ω : ℝ) * (mStar - m) ^ 2 :=
          huT.trans (by gcongr)
        have hmem : ω ∈ B (pullCount A a t ω) :=
          ⟨t, rfl, le_sumRewards_sub_of_not_underestimate hω hm ht.1 ht.2 rfl (by omega) hsT h2⟩
        have : g (pullCount A a t ω) = 1 := by simp [g, hs, Set.indicator_of_mem hmem]
        linarith [hf₁ (pullCount A a t ω), hind (E t)]
  have hN : (pullCount A a T ω : ℝ) = ∑ t ∈ F, (1 : ℝ) := by simp [pullCount, hF]
  have hsum₁ : ∑ s ∈ range T, f₁ s ≤ u := by
    simp only [f₁]
    rw [Finset.sum_boole]
    have : ((range T).filter (· < u)) ⊆ range u := fun s hs ↦ by simp at hs ⊢; omega
    simpa using (Nat.cast_le (α := ℝ)).mpr ((card_le_card this).trans_eq (card_range u))
  have hsum₂ : ∑ s ∈ range T, g s = ∑ s ∈ Ico u T, (B s).indicator 1 ω := by
    simp only [g]
    rw [← Finset.sum_filter]
    congr 1
    ext s
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  calc (pullCount A a T ω : ℝ) = ∑ t ∈ F, (1 : ℝ) := hN
    _ ≤ ∑ t ∈ F, (f₁ (pullCount A a t ω) + (E t).indicator 1 ω + g (pullCount A a t ω)) :=
        sum_le_sum hpt
    _ = ∑ t ∈ F, f₁ (pullCount A a t ω) + ∑ t ∈ F, (E t).indicator 1 ω +
          ∑ t ∈ F, g (pullCount A a t ω) := by rw [sum_add_distrib, sum_add_distrib]
    _ ≤ ∑ s ∈ range T, f₁ s + ∑ t ∈ range T, (E t).indicator 1 ω + ∑ s ∈ range T, g s := by
        exact add_le_add (add_le_add (sum_filter_action_le a T hf₁)
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ ↦ hind _))
          (sum_filter_action_le a T hg)
    _ ≤ u + ∑ t ∈ range T, (E t).indicator 1 ω + ∑ s ∈ Ico u T, (B s).indicator 1 ω := by
        rw [hsum₂]
        linarith

end Deterministic

omit [DecidableEq α] in
/-- The Bernoulli class `ℬ^α` is contained in `𝒫[0, 1]^α`. -/
lemma productClass_bernoulli_subset :
    productClass (fun _ : α ↦ Set.range fun p : unitInterval ↦ bernoulliMeasure (1 : ℝ) 0 p) ⊆
      productClass fun _ : α ↦ BatchedBandits.unitLaws := by
  intro ν hν a
  obtain ⟨p, hp⟩ := hν a
  rw [← hp]
  exact BatchedBandits.bernoulliMeasure_mem_unitLaws p

end Lemmas

/-! ### Proposition `prop:ucb` -/

/-- [INC-P007, Proposition `prop:ucb`, first display] For every tie rule, every instance
`ν ∈ 𝒫[0, 1]^α`, every suboptimal arm `a` and every `T ≥ 1`, the learner `UCB` satisfies
`E[N_a(T)] ≤ 8 log T / Δ_a² + 2 / Δ_a² + 5 / 4`. The proof follows the paper: the decomposition
`pullCount_le_add_sum_indicator` (Lemma `lem:ucb-decomp`) and the bounds `1 / 4` and `2 / Δ_a²` on
the expectations of its two sums (Lemma `lem:ucb-terms`), from `prob_underestimate_le` and
`prob_exists_pullCount_eq_and_le_sumRewards_sub_le`. `[Nontrivial α]` is not used (an arm of
positive gap already forces a second arm). -/
@[nolint unusedArguments]
theorem ucb_pullCount_le {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsHoeffdingUCB alg)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.BatchedBandits.unitLaws)
    {a : α} (ha : 0 < Bandits.gap ν a) {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (Learning.pullCount Learning.IT.action a T ω : ℝ)
        ∂(Learning.trajMeasure alg (Learning.Environment.bandit ν)) ≤
      8 * Real.log T / Bandits.gap ν a ^ 2 + 2 / Bandits.gap ν a ^ 2 + 5 / 4 := by
  have : Fintype α := Fintype.ofFinite α
  set P := trajMeasure alg (Environment.bandit ν) with hP
  have hA := (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)).measurable_action
  have hR := (IT.isAlgEnvSeq_trajMeasure alg (Environment.bandit ν)).measurable_feedback
  set aStar := bestArm ν
  set Δ := gap ν a with hΔ
  have hΔeq : Δ = (ν aStar)[id] - (ν a)[id] := gap_eq_bestArm_sub
  have hm : (ν a)[id] ≤ (ν aStar)[id] := le_bestArm a
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast hT)
  set u : ℕ := max 1 ⌈8 * Real.log T / Δ ^ 2⌉₊ with hu_def
  have hu : 1 ≤ u := le_max_left _ _
  have hx : 0 ≤ 8 * Real.log T / Δ ^ 2 := by positivity
  have huT : 8 * Real.log T ≤ u * ((ν aStar)[id] - (ν a)[id]) ^ 2 := by
    rw [← hΔeq]
    have : 8 * Real.log T / Δ ^ 2 ≤ u :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rwa [div_le_iff₀ (by positivity)] at this
  have hu_le : (u : ℝ) ≤ 1 + 8 * Real.log T / Δ ^ 2 := by
    rw [hu_def, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) ((Nat.ceil_lt_add_one hx).le.trans_eq (by ring))
  set E : ℕ → Set (ℕ → Round Unit α ℝ) := fun t ↦ {ω | pullCount IT.action aStar t ω ≠ 0 ∧
    empMean IT.action IT.feedback aStar t ω +
      √(2 * Real.log (t + 1) / pullCount IT.action aStar t ω) ≤ (ν aStar)[id]} with hE
  set B : ℕ → Set (ℕ → Round Unit α ℝ) := fun s ↦ {ω | ∃ n, pullCount IT.action a n ω = s ∧
    s * Δ / 2 ≤ sumRewards IT.action IT.feedback a n ω - s * (ν a)[id]} with hB
  have hEm : ∀ t, MeasurableSet (E t) := fun t ↦ by
    simp only [hE, measurableSet_setOfPred]
    fun_prop
  have hBm : ∀ s, MeasurableSet (B s) := fun s ↦ by
    simp only [hB, Set.ofPred_exists]
    refine MeasurableSet.iUnion fun n ↦ ?_
    simp only [measurableSet_setOfPred]
    fun_prop
  have hbound : ∀ᵐ ω ∂P, (pullCount IT.action a T ω : ℝ) ≤ u +
      ∑ t ∈ range T, (E t).indicator 1 ω + ∑ s ∈ Ico u T, (B s).indicator 1 ω := by
    filter_upwards [ae_hoeffdingIndex_le_action halg (Environment.bandit ν)] with ω hω
    have h := pullCount_le_add_sum_indicator hω hm hu huT (a := a) (aStar := aStar) (T := T)
    rwa [← hΔeq] at h
  have hintE : ∀ t, Integrable ((E t).indicator (1 : (ℕ → Round Unit α ℝ) → ℝ)) P :=
    fun t ↦ (integrable_const 1).indicator (hEm t)
  have hintB : ∀ s, Integrable ((B s).indicator (1 : (ℕ → Round Unit α ℝ) → ℝ)) P :=
    fun s ↦ (integrable_const 1).indicator (hBm s)
  have hint : ∫ ω, (pullCount IT.action a T ω : ℝ) ∂P ≤ ∫ ω, ((u : ℝ) +
      ∑ t ∈ range T, (E t).indicator 1 ω + ∑ s ∈ Ico u T, (B s).indicator 1 ω) ∂P :=
    integral_mono_ae (integrable_pullCount hA a T)
      (((integrable_const (u : ℝ)).add (integrable_finsetSum _ fun t _ ↦ hintE t)).add
        (integrable_finsetSum _ fun s _ ↦ hintB s)) hbound
  have heq : ∫ ω, ((u : ℝ) + ∑ t ∈ range T, (E t).indicator 1 ω +
      ∑ s ∈ Ico u T, (B s).indicator 1 ω) ∂P =
      u + ∑ t ∈ range T, P.real (E t) + ∑ s ∈ Ico u T, P.real (B s) := by
    rw [integral_add, integral_add, integral_finsetSum, integral_finsetSum, integral_const]
    · simp only [integral_indicator_one (hEm _), integral_indicator_one (hBm _), probReal_univ,
        smul_eq_mul, one_mul]
    · exact fun s _ ↦ hintB s
    · exact fun t _ ↦ hintE t
    · exact integrable_const _
    · exact integrable_finsetSum _ fun t _ ↦ hintE t
    · exact (integrable_const _).add (integrable_finsetSum _ fun t _ ↦ hintE t)
    · exact integrable_finsetSum _ fun s _ ↦ hintB s
  rw [heq] at hint
  -- the term `A`
  have hA' : ∑ t ∈ range T, P.real (E t) ≤ 1 / 4 := by
    have h1 : ∀ t, P.real (E t) ≤ t / (t + 1) ^ 4 := fun t ↦
      ENNReal.toReal_le_of_le_ofReal (by positivity) (prob_underestimate_le (hν aStar) t)
    calc ∑ t ∈ range T, P.real (E t) ≤ ∑ t ∈ range T, (t : ℝ) / (t + 1) ^ 4 :=
          sum_le_sum fun t _ ↦ h1 t
      _ = ∑ t ∈ Ico 1 T, (t : ℝ) / (t + 1) ^ 4 := by
          rw [range_eq_Ico]
          rcases Nat.eq_zero_or_pos T with h0 | h0
          · simp [h0]
          · rw [sum_eq_sum_Ico_succ_bot h0]
            simp
      _ ≤ 1 / (2 * ((1 : ℕ) : ℝ) * ((1 : ℕ) + 1)) := sum_Ico_div_pow_four_le le_rfl T
      _ = 1 / 4 := by norm_num
  -- the term `B`
  have hB' : ∑ s ∈ Ico u T, P.real (B s) ≤ 2 / Δ ^ 2 := by
    have h1 : ∀ s, P.real (B s) ≤ Real.exp (-2 * (s * Δ / 2) ^ 2 / s) := fun s ↦
      ENNReal.toReal_le_of_le_ofReal (by positivity)
        (prob_exists_pullCount_eq_and_le_sumRewards_sub_le (hν a) s (by positivity))
    exact (sum_le_sum fun s _ ↦ h1 s).trans (sum_Ico_exp_le ha hu T)
  linarith

/-- [INC-P007, Proposition `prop:ucb`, second sentence] For every tie rule, `UCB` satisfies
`E[N_a(T)] ≤ 13 log T / Δ_a²` for every instance of `𝒫[0, 1]^α`, every suboptimal arm `a` and
every `T ≥ 2`: it is uniformly super-fast convergent on `𝒫[0, 1]^α` with the constant `13`. From
`ucb_pullCount_le`, since `Δ_a ≤ 1` and `13 / 4 ≤ 5 log 2`. `[Nontrivial α]` is not used. -/
@[nolint unusedArguments]
theorem ucb_isUniformlySuperFastConvergent {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsHoeffdingUCB alg) :
    Incognita.StochasticBandits.IsUniformlySuperFastConvergent alg
      (Incognita.StochasticBandits.productClass fun _ : α ↦ Incognita.BatchedBandits.unitLaws)
      13 := by
  intro ν hν _ a ha T hT
  have : Fintype α := Fintype.ofFinite α
  have h := ucb_pullCount_le halg hν ha (by omega : 1 ≤ T)
  have hΔ1 : gap ν a ≤ 1 := by
    rw [gap_eq_bestArm_sub]
    have h1 := BatchedBandits.integral_id_mem_Icc_of_mem_unitLaws (hν (bestArm ν))
    have h2 := BatchedBandits.integral_id_mem_Icc_of_mem_unitLaws (hν a)
    linarith [h1.2, h2.1]
  have hlog : (13 : ℝ) / 4 ≤ 5 * Real.log T := by
    have h2 := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by exact_mod_cast hT)
    linarith
  have hΔ2 : 0 < gap ν a ^ 2 := by positivity
  have hsq : gap ν a ^ 2 ≤ 1 := by nlinarith
  refine h.trans ?_
  rw [← add_div, div_add' _ _ _ hΔ2.ne', div_le_div_iff_of_pos_right hΔ2]
  nlinarith

/-- [INC-P007, Proposition `prop:ucb`, "consistent on `𝒫[0, 1]^α` and on `ℬ^α`"] For every tie
rule, `UCB` is consistent on `𝒫[0, 1]^α` and on `ℬ^α`: by Lemma `lem:classes`(iv)
(`IsUniformlySuperFastConvergent.isConsistent`) and (i) (`IsConsistent.mono`). -/
theorem ucb_isConsistent {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsHoeffdingUCB alg) :
    LMLExplore.Bandits.IsConsistent alg
        (Incognita.StochasticBandits.productClass fun _ : α ↦ Incognita.BatchedBandits.unitLaws) ∧
      LMLExplore.Bandits.IsConsistent alg
        (Incognita.StochasticBandits.productClass fun _ : α ↦
          Set.range fun p : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) :=
  have h := (ucb_isUniformlySuperFastConvergent halg).isConsistent
  ⟨h, h.mono productClass_bernoulli_subset⟩

/-- [INC-P007, Proposition `prop:ucb`, "uniformly fast convergent on both"] For every tie rule,
`UCB` is uniformly fast convergent on `𝒫[0, 1]^α` and on `ℬ^α`: by Lemma `lem:classes`(iv)
(`IsUniformlySuperFastConvergent.isUniformlyFastConvergent`) and the inclusion of the classes. -/
theorem ucb_isUniformlyFastConvergent {α : Type*} [Finite α]
    [Nontrivial α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsHoeffdingUCB alg) :
    Incognita.StochasticBandits.IsUniformlyFastConvergent alg
        (Incognita.StochasticBandits.productClass fun _ : α ↦ Incognita.BatchedBandits.unitLaws) ∧
      Incognita.StochasticBandits.IsUniformlyFastConvergent alg
        (Incognita.StochasticBandits.productClass fun _ : α ↦
          Set.range fun p : unitInterval ↦ ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) :=
  have h := (ucb_isUniformlySuperFastConvergent halg).isUniformlyFastConvergent
  ⟨h, fun ν hν ↦ h ν (productClass_bernoulli_subset hν)⟩

/-! ### Proposition `prop:ucb-tails` -/

/-- [INC-P007, Proposition `prop:ucb-tails`, the display] For every tie rule, every instance
`ν ∈ 𝒫[0, 1]^α`, every suboptimal arm `a` and every `T ≥ 2`, the learner `UCB` satisfies
`P(N_a(T) ≥ 10 log T / Δ_a²) ≤ 1 / (log T)²`. The proof follows the paper, at the single count
`s = ⌈10 log T / Δ_a²⌉ - 1`: if `N_a(T) ≥ s + 1`, then `a` is pulled at a round `t ∈ [s, T)` with
`s` samples (`exists_action_eq_and_pullCount_eq`), and there either the mean of these samples is
too large (probability at most `T⁻⁴`) or `a⋆` is underestimated at round `t` (probability at most
`∑_{t ≥ s} t / (t + 1)⁴ ≤ 1 / (2 s (s + 1))`). The last bound is compared with `(log T)⁻²` through
`s ≥ log T` rather than through the paper's `s > 8 log T / Δ_a²`, which gives the same conclusion.
`[Nontrivial α]` is not used. -/
@[nolint unusedArguments]
theorem ucb_tail_pullCount {α : Type*} [Finite α] [Nontrivial α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {alg : Learning.Algorithm Unit α ℝ} (halg : Incognita.StochasticBandits.IsHoeffdingUCB alg)
    {ν : ProbabilityTheory.Kernel α ℝ} [ProbabilityTheory.IsMarkovKernel ν]
    (hν : ν ∈ Incognita.StochasticBandits.productClass fun _ : α ↦
      Incognita.BatchedBandits.unitLaws)
    {a : α} (ha : 0 < Bandits.gap ν a) {T : ℕ} (hT : 2 ≤ T) :
    Learning.trajMeasure alg (Learning.Environment.bandit ν)
        {ω | 10 * Real.log T / Bandits.gap ν a ^ 2 ≤
          (Learning.pullCount Learning.IT.action a T ω : ℝ)} ≤
      ENNReal.ofReal (1 / Real.log T ^ 2) := by
  have : Fintype α := Fintype.ofFinite α
  set P := trajMeasure alg (Environment.bandit ν) with hP
  set aStar := bestArm ν
  set Δ := gap ν a with hΔ
  have hΔeq : Δ = (ν aStar)[id] - (ν a)[id] := gap_eq_bestArm_sub
  have hm : (ν a)[id] ≤ (ν aStar)[id] := le_bestArm a
  have hΔ1 : Δ ≤ 1 := by
    have h1 := BatchedBandits.integral_id_mem_Icc_of_mem_unitLaws (hν aStar)
    have h2 := BatchedBandits.integral_id_mem_Icc_of_mem_unitLaws (hν a)
    linarith [h1.2, h2.1]
  have hΔ2 : 0 < Δ ^ 2 := by positivity
  have hΔ21 : Δ ^ 2 ≤ 1 := by nlinarith
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log T := by
    have h2 := Real.log_two_gt_d9
    have : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT'
    linarith
  set x := 10 * Real.log T / Δ ^ 2 with hx
  have hx0 : 0 < x := by positivity
  set s := ⌈x⌉₊ - 1 with hs_def
  have hceil : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne'
  have hs1 : (s : ℝ) + 1 = ⌈x⌉₊ := by rw [hs_def]; push_cast [Nat.cast_sub hceil]; ring
  have hsx : x - 1 ≤ s := by linarith [Nat.le_ceil x]
  have hsT : 8 * Real.log T ≤ s * ((ν aStar)[id] - (ν a)[id]) ^ 2 := by
    rw [← hΔeq]
    have : (x - 1) * Δ ^ 2 ≤ s * Δ ^ 2 := by gcongr
    have hxΔ : x * Δ ^ 2 = 10 * Real.log T := by rw [hx]; field_simp
    nlinarith
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, zero_mul] at hsT
    linarith
  have hslog : Real.log T ≤ s := by
    have : s * Δ ^ 2 ≤ s := mul_le_of_le_one_right (Nat.cast_nonneg s) hΔ21
    rw [hΔeq] at this
    linarith
  set E : ℕ → Set (ℕ → Round Unit α ℝ) := fun t ↦ {ω | pullCount IT.action aStar t ω ≠ 0 ∧
    empMean IT.action IT.feedback aStar t ω +
      √(2 * Real.log (t + 1) / pullCount IT.action aStar t ω) ≤ (ν aStar)[id]} with hE
  set B : Set (ℕ → Round Unit α ℝ) := {ω | ∃ n, pullCount IT.action a n ω = s ∧
    s * Δ / 2 ≤ sumRewards IT.action IT.feedback a n ω - s * (ν a)[id]} with hB
  -- the event is contained in `B ∪ ⋃_{t ∈ [s, T)} E_t`
  have hsub : {ω | x ≤ (pullCount IT.action a T ω : ℝ)} ≤ᵐ[P] B ∪ ⋃ t ∈ Ico s T, E t := by
    filter_upwards [ae_hoeffdingIndex_le_action halg (Environment.bandit ν)] with ω hω hxN
    have hlt : s < pullCount IT.action a T ω := by
      have : ⌈x⌉₊ ≤ pullCount IT.action a T ω := Nat.ceil_le.mpr hxN
      omega
    obtain ⟨t, htT, hAt, hNt⟩ := exists_action_eq_and_pullCount_eq hlt
    have hst : s ≤ t := hNt ▸ pullCount_le a t ω
    by_cases hEt : ω ∈ E t
    · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hst, htT⟩)) hEt)
    · refine Or.inl ⟨t, hNt, ?_⟩
      have h := le_sumRewards_sub_of_not_underestimate hω hm htT hAt hNt hs0 hsT hEt
      rwa [← hΔeq] at h
  -- the probabilities
  have hBle : P B ≤ ENNReal.ofReal (1 / (2 * Real.log T ^ 2)) := by
    refine (prob_exists_pullCount_eq_and_le_sumRewards_sub_le (hν a) s (by positivity)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hs' : (0 : ℝ) < s := by exact_mod_cast Nat.pos_of_ne_zero hs0
    have hexp : -2 * (s * Δ / 2) ^ 2 / s ≤ -(4 * Real.log T) := by
      rw [show -2 * (s * Δ / 2) ^ 2 / s = -(s * Δ ^ 2 / 2) by field_simp, hΔeq]
      linarith
    have hT4 : Real.exp (-(4 * Real.log T)) = 1 / (T : ℝ) ^ 4 := by
      rw [show 4 * Real.log T = Real.log ((T : ℝ) ^ 4) by rw [Real.log_pow]; push_cast; ring,
        Real.exp_neg, Real.exp_log (by positivity), one_div]
    refine (Real.exp_le_exp.mpr hexp).trans (hT4.le.trans ?_)
    have hlogT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hsq : Real.log T ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
    have h4 : (4 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
    have hT4' : 4 * (T : ℝ) ^ 2 ≤ (T : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left h4 (sq_nonneg (T : ℝ))
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hEle : ∑ t ∈ Ico s T, P (E t) ≤ ENNReal.ofReal (1 / (2 * Real.log T ^ 2)) := by
    calc ∑ t ∈ Ico s T, P (E t) ≤ ∑ t ∈ Ico s T, ENNReal.ofReal ((t : ℝ) / (t + 1) ^ 4) :=
          sum_le_sum fun t _ ↦ prob_underestimate_le (hν aStar) t
      _ = ENNReal.ofReal (∑ t ∈ Ico s T, (t : ℝ) / (t + 1) ^ 4) :=
          (ENNReal.ofReal_sum_of_nonneg fun t _ ↦ by positivity).symm
      _ ≤ ENNReal.ofReal (1 / (2 * Real.log T ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ((sum_Ico_div_pow_four_le (by omega) T).trans ?_)
          have hl : 0 < Real.log T := by linarith
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  calc P {ω | x ≤ (pullCount IT.action a T ω : ℝ)} ≤ P (B ∪ ⋃ t ∈ Ico s T, E t) :=
        measure_mono_ae hsub
    _ ≤ P B + ∑ t ∈ Ico s T, P (E t) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
    _ ≤ ENNReal.ofReal (1 / (2 * Real.log T ^ 2)) + ENNReal.ofReal (1 / (2 * Real.log T ^ 2)) :=
        add_le_add hBle hEle
    _ = ENNReal.ofReal (1 / Real.log T ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp
        ring

end Incognita.P007
